//! The allocator of a profiling build (`alloc-profile` in `Cargo.toml`), and
//! the report it gives when the program ends.
//!
//! Every allocation and free is counted: how many, how many bytes, how many
//! of each size, and how many live at once at most. One allocation in
//! `PARLEY_ALLOC_SAMPLE` has its stack recorded and is followed until it is
//! freed, so the report can say which code allocates most over the run
//! (churn) and which held most when the heap was at its largest. A count from
//! the samples is an estimate: each sample stands for the interval's worth of
//! allocations.
//!
//! Each thread counts on its own and adds its counts to the totals every
//! `FLUSH_EVENTS` events, when its live bytes have moved by `FLUSH_BYTES`,
//! and when it ends. Threads counting into shared atomics, and taking a lock
//! on every free, made `parley check` more than 25 times slower than without
//! the profiler; counted this way it is about 2.5 times slower. The totals
//! are exact; the peak is the largest sum seen, so it may miss up to
//! `FLUSH_BYTES` a thread.
//!
//! The allocator counts each `realloc` as an allocation and a free, since it
//! moves the block. What the profiler allocates for itself is not counted:
//! the allocator does not call it again while it runs.

use std::alloc::System;
use std::cell::Cell;
use std::collections::BTreeMap;
use std::ffi::c_void;
use std::fmt::Write;
use std::path::Path;
use std::sync::atomic::{AtomicI64, AtomicU16, AtomicU64, Ordering};
use std::sync::{LazyLock, Mutex, MutexGuard, PoisonError};
use std::{env, ptr};

use backtrace::{resolve, trace};
use regex::Regex;
use tracking_allocator::{
    AllocationGroupId, AllocationRegistry, AllocationTracker, Allocator,
};

thread_local! {
    static LOCAL: Local = const { Local::new() };
}

#[global_allocator]
static GLOBAL: Allocator<System> = Allocator::system();

/// The sampling interval when `PARLEY_ALLOC_SAMPLE` is unset. A prime, so
/// that a loop making a fixed number of allocations a round is not sampled at
/// the same point of every round.
const DEFAULT_INTERVAL: u64 = 997;

/// The most frames recorded of a sampled stack, innermost first. The
/// allocator and the profiler take about ten of them.
const FRAMES: usize = 48;

/// A thread adds its counts to the totals after this many events.
const FLUSH_EVENTS: u32 = 4096;

/// A thread adds its counts to the totals once its live bytes have moved by
/// this many, so that the peak is not missed by more.
const FLUSH_BYTES: i64 = 1 << 20;

/// Followed blocks are kept in this many maps, by address, so that the frees
/// of different threads seldom wait for one another.
const SHARDS: usize = 64;

/// Slots of `MAYBE_FOLLOWED`, each counting the followed blocks whose
/// address falls in it.
const FILTER_BITS: u32 = 20;

/// How many call sites each table of the report lists.
const LISTED: usize = 30;

/// The heading of the names in a table by call site.
const SITE_HEADING: &str = "type  at  site  <-  caller";

/// The generic types of the standard library and of `indexmap` whose
/// functions allocate, so that the type they are made for is the type
/// allocated (`type_named`).
const ALLOCATING: [&str; 10] = [
    "alloc::boxed::Box<",
    "alloc::sync::Arc<",
    "alloc::rc::Rc<",
    "alloc::vec::Vec<",
    "alloc::raw_vec::RawVec<",
    "alloc::collections::",
    "hashbrown::raw::RawTable<",
    "indexmap::inner::Core<",
    "indexmap::map::IndexMap<",
    "indexmap::set::IndexSet<",
];

/// A module path before a name, `parley::formula::node::` of
/// `parley::formula::node::NodeData`.
static MODULE_PATH: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"\b[a-z_][a-z0-9_]*::").expect("the pattern is fixed")
});

static INTERVAL: AtomicU64 = AtomicU64::new(DEFAULT_INTERVAL);
/// Live bytes past which what each site has live is copied again
/// (`Sites::note_peak`). Read before the lock is taken, so that the heap
/// growing does not make every flush wait for it.
static NEXT_COPY: AtomicI64 = AtomicI64::new(0);
static TOTALS: Totals = Totals::new();
static SITES: Mutex<Sites> = Mutex::new(Sites::new());
static FOLLOWED: [Mutex<BTreeMap<usize, Followed>>; SHARDS] =
    [const { Mutex::new(BTreeMap::new()) }; SHARDS];
/// How many followed blocks have an address in each slot. A free whose slot
/// is 0 was not sampled, and is known so without taking a lock; about one
/// allocation in a thousand is sampled, so nearly every free is.
static MAYBE_FOLLOWED: [AtomicU16; 1 << FILTER_BITS] =
    [const { AtomicU16::new(0) }; 1 << FILTER_BITS];

/// What every thread's counts add up to.
struct Totals {
    allocations: AtomicU64,
    frees: AtomicU64,
    bytes_allocated: AtomicU64,
    live_count: AtomicI64,
    live_bytes: AtomicI64,
    /// The most bytes live at once.
    peak_bytes: AtomicI64,
    /// The most blocks live at once, which need not be when the bytes were.
    peak_count: AtomicI64,
    /// Allocations by size: entry `k` counts sizes from 2^(k-1) + 1 to 2^k,
    /// and entry 0 sizes 0 and 1.
    by_size: [AtomicU64; 65],
}

/// What one thread has counted since it last added to `TOTALS`.
struct Local {
    allocations: Cell<u64>,
    frees: Cell<u64>,
    bytes_allocated: Cell<u64>,
    live_count: Cell<i64>,
    live_bytes: Cell<i64>,
    by_size: [Cell<u64>; 65],
    events: Cell<u32>,
    /// Allocations this thread makes before it samples one.
    until_sample: Cell<u64>,
}

/// The samples taken from one stack.
struct Site {
    /// Return addresses, innermost first, each less one so that it falls in
    /// the call instruction and resolves to the call's line.
    frames: Vec<usize>,
    sampled: u64,
    sampled_bytes: u64,
    live: Live,
}

/// Sampled blocks live at one time.
#[derive(Clone, Copy, Default)]
struct Live {
    count: u64,
    bytes: u64,
}

/// Every stack sampled, and what was live from each when the heap was
/// largest.
struct Sites {
    by_stack: BTreeMap<Vec<usize>, usize>,
    sites: Vec<Site>,
    /// `live` of each site, copied when the heap was `peak_taken` bytes,
    /// the last time it grew a hundredth past the copy before.
    at_peak: Vec<Live>,
    peak_taken: i64,
}

/// A sampled block not yet freed.
struct Followed {
    site: usize,
    size: u64,
}

/// The tracker the allocator calls on every allocation and free.
struct Sampler;

/// One row of a report table: sampled blocks and their bytes.
#[derive(Clone, Copy, Default)]
struct Summed {
    sampled: u64,
    bytes: u64,
}

/// A function on a sampled stack, inlined or not.
struct Resolved {
    /// Demangled, without the hash.
    name: String,
    /// The file and line, where the debug information gives them.
    place: Option<String>,
}

impl Totals {
    const fn new() -> Self {
        Self {
            allocations: AtomicU64::new(0),
            frees: AtomicU64::new(0),
            bytes_allocated: AtomicU64::new(0),
            live_count: AtomicI64::new(0),
            live_bytes: AtomicI64::new(0),
            peak_bytes: AtomicI64::new(0),
            peak_count: AtomicI64::new(0),
            by_size: [const { AtomicU64::new(0) }; 65],
        }
    }

    /// Add an allocation straight to the totals, for a thread whose own
    /// counts are gone because it is ending.
    fn allocated(&self, size: u64) {
        self.allocations.fetch_add(1, Ordering::Relaxed);
        self.bytes_allocated.fetch_add(size, Ordering::Relaxed);
        self.by_size[size_class(size)].fetch_add(1, Ordering::Relaxed);
        self.live_count.fetch_add(1, Ordering::Relaxed);
        self.live_bytes.fetch_add(signed(size), Ordering::Relaxed);
    }

    /// Add a free straight to the totals, as `allocated`.
    fn freed(&self, size: u64) {
        self.frees.fetch_add(1, Ordering::Relaxed);
        self.live_count.fetch_sub(1, Ordering::Relaxed);
        self.live_bytes.fetch_sub(signed(size), Ordering::Relaxed);
    }
}

impl Local {
    const fn new() -> Self {
        Self {
            allocations: Cell::new(0),
            frees: Cell::new(0),
            bytes_allocated: Cell::new(0),
            live_count: Cell::new(0),
            live_bytes: Cell::new(0),
            by_size: [const { Cell::new(0) }; 65],
            events: Cell::new(0),
            until_sample: Cell::new(0),
        }
    }

    /// Count an allocation, and say whether to sample it.
    fn allocated(&self, size: u64) -> bool {
        self.allocations.set(self.allocations.get() + 1);
        self.bytes_allocated.set(self.bytes_allocated.get() + size);
        let class = &self.by_size[size_class(size)];
        class.set(class.get() + 1);
        self.live_count.set(self.live_count.get() + 1);
        self.live_bytes.set(self.live_bytes.get() + signed(size));
        self.counted();
        match self.until_sample.get() {
            0 => {
                self.until_sample.set(INTERVAL.load(Ordering::Relaxed) - 1);
                true
            }
            until => {
                self.until_sample.set(until - 1);
                false
            }
        }
    }

    fn freed(&self, size: u64) {
        self.frees.set(self.frees.get() + 1);
        self.live_count.set(self.live_count.get() - 1);
        self.live_bytes.set(self.live_bytes.get() - signed(size));
        self.counted();
    }

    fn counted(&self) {
        let events = self.events.get() + 1;
        self.events.set(events);
        if events >= FLUSH_EVENTS || self.live_bytes.get().abs() >= FLUSH_BYTES {
            self.flush();
        }
    }

    /// Add this thread's counts to the totals and start again from 0, and
    /// copy what each site has live if the heap is the largest it has been.
    fn flush(&self) {
        TOTALS
            .allocations
            .fetch_add(self.allocations.take(), Ordering::Relaxed);
        TOTALS.frees.fetch_add(self.frees.take(), Ordering::Relaxed);
        TOTALS
            .bytes_allocated
            .fetch_add(self.bytes_allocated.take(), Ordering::Relaxed);
        for (total, local) in TOTALS.by_size.iter().zip(&self.by_size) {
            let count = local.take();
            if count > 0 {
                total.fetch_add(count, Ordering::Relaxed);
            }
        }
        self.events.set(0);
        let count_moved = self.live_count.take();
        let count =
            TOTALS.live_count.fetch_add(count_moved, Ordering::Relaxed) + count_moved;
        TOTALS.peak_count.fetch_max(count, Ordering::Relaxed);
        let bytes_moved = self.live_bytes.take();
        let bytes =
            TOTALS.live_bytes.fetch_add(bytes_moved, Ordering::Relaxed) + bytes_moved;
        TOTALS.peak_bytes.fetch_max(bytes, Ordering::Relaxed);
        if bytes > NEXT_COPY.load(Ordering::Relaxed) {
            locked(&SITES).note_peak(bytes);
        }
    }
}

impl Drop for Local {
    /// A thread that ends adds what it counted. While this runs the thread's
    /// `LOCAL` is already gone, so what the flush allocates goes to the
    /// totals directly (`Sampler::allocated`) and never waits for `SITES`,
    /// which the flush may hold.
    fn drop(&mut self) {
        self.flush();
    }
}

impl Sites {
    const fn new() -> Self {
        Self {
            by_stack: BTreeMap::new(),
            sites: Vec::new(),
            at_peak: Vec::new(),
            peak_taken: 0,
        }
    }

    /// The index of the site of `frames`, made if it is new.
    fn site(&mut self, frames: Vec<usize>) -> usize {
        if let Some(&site) = self.by_stack.get(&frames) {
            return site;
        }
        let site = self.sites.len();
        self.sites.push(Site {
            frames: frames.clone(),
            sampled: 0,
            sampled_bytes: 0,
            live: Live::default(),
        });
        self.by_stack.insert(frames, site);
        site
    }

    /// Copy what each site has live, when `live_bytes` is past `NEXT_COPY`,
    /// which another thread may have moved since it was read.
    fn note_peak(&mut self, live_bytes: i64) {
        if live_bytes <= NEXT_COPY.load(Ordering::Relaxed) {
            return;
        }
        self.peak_taken = live_bytes;
        self.at_peak = self.sites.iter().map(|site| site.live).collect();
        NEXT_COPY.store(live_bytes + live_bytes / 100, Ordering::Relaxed);
    }
}

impl AllocationTracker for Sampler {
    fn allocated(
        &self,
        addr: usize,
        size: usize,
        _wrapped: usize,
        _group: AllocationGroupId,
    ) {
        let size = size as u64;
        // A thread's own counts are gone once it has begun to end, and what
        // it allocates then is counted in the totals directly, unsampled.
        let Ok(sampled) = LOCAL.try_with(|local| local.allocated(size)) else {
            TOTALS.allocated(size);
            return;
        };
        if sampled {
            follow(addr, size);
        }
    }

    fn deallocated(
        &self,
        addr: usize,
        size: usize,
        _wrapped: usize,
        _source: AllocationGroupId,
        _current: AllocationGroupId,
    ) {
        let size = size as u64;
        if LOCAL.try_with(|local| local.freed(size)).is_err() {
            TOTALS.freed(size);
        }
        if filter_slot(addr).load(Ordering::Relaxed) > 0 {
            unfollow(addr);
        }
    }
}

/// Record the stack of a sampled block at `addr`, and follow it until it is
/// freed.
fn follow(addr: usize, size: u64) {
    let frames = stack();
    let mut sites = locked(&SITES);
    let site = sites.site(frames);
    let entry = &mut sites.sites[site];
    entry.sampled += 1;
    entry.sampled_bytes += size;
    entry.live.count += 1;
    entry.live.bytes += size;
    drop(sites);
    let earlier = locked(shard(addr)).insert(addr, Followed { site, size });
    match earlier {
        // A block freed on another thread whose free had not yet been told
        // to the profiler when its address was given out again.
        Some(earlier) => site_freed(&earlier),
        None => {
            filter_slot(addr).fetch_add(1, Ordering::Relaxed);
        }
    }
}

/// Stop following the block at `addr`, if it was followed.
fn unfollow(addr: usize) {
    let Some(followed) = locked(shard(addr)).remove(&addr) else {
        return;
    };
    filter_slot(addr).fetch_sub(1, Ordering::Relaxed);
    site_freed(&followed);
}

fn site_freed(followed: &Followed) {
    let mut sites = locked(&SITES);
    let live = &mut sites.sites[followed.site].live;
    live.count -= 1;
    live.bytes -= followed.size;
}

/// Start counting, with the interval `PARLEY_ALLOC_SAMPLE` gives, or say
/// why the value given is not one.
pub fn start() -> Result<(), String> {
    if let Some(given) = env::var_os("PARLEY_ALLOC_SAMPLE") {
        let interval = given
            .to_str()
            .and_then(|text| text.parse::<u64>().ok())
            .filter(|&interval| interval > 0)
            .ok_or_else(|| {
                format!("PARLEY_ALLOC_SAMPLE={given:?} is not a whole number above 0")
            })?;
        INTERVAL.store(interval, Ordering::Relaxed);
    }
    AllocationRegistry::set_global_tracker(Sampler)
        .map_err(|_| "the allocation tracker was set twice".to_string())?;
    AllocationRegistry::enable_tracking();
    Ok(())
}

/// Stop counting and say what was counted, on stderr. Every other thread
/// has ended, so this thread's counts are the last to add. The flush is not
/// tracked: what it allocates while it holds `SITES` would otherwise be
/// counted on this thread, whose flush could then wait for `SITES` itself.
pub fn report() {
    AllocationRegistry::untracked(|| LOCAL.with(Local::flush));
    AllocationRegistry::disable_tracking();
    let sites = locked(&SITES);
    let interval = INTERVAL.load(Ordering::Relaxed);
    let stacks: Vec<Vec<Resolved>> = sites
        .sites
        .iter()
        .map(|site| resolved(&site.frames))
        .collect();
    let types: Vec<String> = stacks.iter().map(|stack| type_label(stack)).collect();
    let names: Vec<String> = stacks
        .iter()
        .zip(&types)
        .map(|(stack, allocated)| format!("{allocated}  at  {}", site_name(stack)))
        .collect();
    let mut out = String::new();
    let _ = writeln!(
        out,
        "\n== allocation profile: 1 allocation in {interval} sampled =="
    );
    let _ = writeln!(out, "allocations      {:>18}", total(&TOTALS.allocations));
    let _ = writeln!(
        out,
        "bytes allocated  {:>18}",
        total(&TOTALS.bytes_allocated)
    );
    let _ = writeln!(out, "frees            {:>18}", total(&TOTALS.frees));
    let _ = writeln!(
        out,
        "peak live bytes  {:>18}",
        signed_total(&TOTALS.peak_bytes)
    );
    let _ = writeln!(
        out,
        "peak live blocks {:>18}",
        signed_total(&TOTALS.peak_count)
    );
    let _ = writeln!(
        out,
        "live at the end  {:>18} bytes in {} blocks",
        signed_total(&TOTALS.live_bytes),
        signed_total(&TOTALS.live_count)
    );
    let _ = writeln!(out, "\nallocations by size");
    for (class, counter) in TOTALS.by_size.iter().enumerate() {
        let count = counter.load(Ordering::Relaxed);
        if count > 0 {
            let _ = writeln!(
                out,
                "  {:>24} bytes {:>16}",
                size_range(class),
                grouped(count)
            );
        }
    }
    let churn: Vec<Summed> = sites
        .sites
        .iter()
        .map(|site| Summed {
            sampled: site.sampled,
            bytes: site.sampled_bytes,
        })
        .collect();
    let _ = writeln!(
        out,
        "\nallocated over the run, by type (estimated from samples)"
    );
    table(&mut out, "type", &types, &churn, interval);
    let _ = writeln!(
        out,
        "\nallocated over the run, by call site (estimated from samples)"
    );
    table(&mut out, SITE_HEADING, &names, &churn, interval);
    let peak: Vec<Summed> = sites
        .at_peak
        .iter()
        .map(|live| Summed {
            sampled: live.count,
            bytes: live.bytes,
        })
        .collect();
    let largest = grouped(sites.peak_taken.unsigned_abs());
    let _ = writeln!(
        out,
        "\nlive when the heap was largest ({largest} bytes), by type (estimated from samples)"
    );
    table(&mut out, "type", &types, &peak, interval);
    let _ = writeln!(
        out,
        "\nlive when the heap was largest ({largest} bytes), by call site (estimated from samples)"
    );
    table(&mut out, SITE_HEADING, &names, &peak, interval);
    eprint!("{out}");
}

/// The rows of `summed`, added up by name, largest by bytes first, each
/// sampled count scaled by `interval`, under `heading` for the names.
fn table(
    out: &mut String,
    heading: &str,
    names: &[String],
    summed: &[Summed],
    interval: u64,
) {
    let mut by_name: BTreeMap<&str, Summed> = BTreeMap::new();
    for (name, row) in names.iter().zip(summed) {
        let entry = by_name.entry(name).or_default();
        entry.sampled += row.sampled;
        entry.bytes += row.bytes;
    }
    let mut rows: Vec<(&str, Summed)> = by_name
        .into_iter()
        .filter(|(_, row)| row.sampled > 0)
        .collect();
    rows.sort_by(|a, b| b.1.bytes.cmp(&a.1.bytes).then(a.0.cmp(b.0)));
    let _ = writeln!(
        out,
        "  {:>14} {:>16} {:>8}  {heading}",
        "blocks", "bytes", "average"
    );
    for (name, row) in rows.iter().take(LISTED) {
        let _ = writeln!(
            out,
            "  {:>14} {:>16} {:>8}  {name}",
            grouped(row.sampled * interval),
            grouped(row.bytes * interval),
            row.bytes / row.sampled,
        );
    }
}

/// The functions of a sampled stack from the innermost out, inlined ones
/// included, as far as the second function of parley: all that the site's
/// name and the type it allocates are read from.
fn resolved(frames: &[usize]) -> Vec<Resolved> {
    let mut out: Vec<Resolved> = Vec::new();
    let mut ours = 0;
    for &frame in frames {
        resolve(ptr::without_provenance_mut::<c_void>(frame), |symbol| {
            let Some(name) = symbol.name() else {
                return;
            };
            let name = format!("{name:#}");
            if is_ours(&name) {
                ours += 1;
            }
            let file = symbol.filename().and_then(Path::file_name);
            let place = match (file, symbol.lineno()) {
                (Some(file), Some(line)) => Some(format!("{}:{line}", file.display())),
                _ => None,
            };
            out.push(Resolved { name, place });
        });
        if ours >= 2 {
            break;
        }
    }
    out
}

/// The type a stack allocates, as the generic function of the standard
/// library that allocates it names it: `Arc<NodeData>` from
/// `Arc<parley::formula::node::NodeData>::new`. The innermost such function
/// below the first of parley; None where there is none, as for a hash
/// table, whose storage is allocated by code that does not know its type.
fn allocated_type(stack: &[Resolved]) -> Option<String> {
    stack
        .iter()
        .take_while(|frame| !is_ours(&frame.name))
        .find_map(|frame| type_named(&frame.name))
}

/// What a stack allocates, for the tables: its type where a function on it
/// names one (`allocated_type`), and otherwise the function of parley that
/// asked, since a block allocated where nothing generic was inlined with a
/// record of it says nothing more.
fn type_label(stack: &[Resolved]) -> String {
    if let Some(allocated) = allocated_type(stack) {
        return allocated;
    }
    match stack.iter().find(|frame| is_ours(&frame.name)) {
        Some(frame) => format!("(type unknown) in {}", frame.name),
        None => "(type unknown)".to_string(),
    }
}

/// The type a function of the standard library or of `indexmap` allocates,
/// where its name says: the element of a copied slice, `<Step as <[_]>::
/// to_vec_in::ConvertVec>::to_vec`, or the type of an allocating generic,
/// `<alloc::sync::Arc<NodeData>>::new`, named as a reader knows it
/// (`familiar`).
fn type_named(name: &str) -> Option<String> {
    let path = name.strip_prefix('<').unwrap_or(name);
    if let Some((element, _)) = path.split_once(" as <[_]>::to_vec_in::ConvertVec>") {
        return Some(familiar(&format!("Vec<{}>", short_type(element))));
    }
    if path.starts_with("alloc::string::String") {
        return Some("String".to_string());
    }
    if !ALLOCATING.iter().any(|generic| path.starts_with(generic)) {
        return None;
    }
    let open = path.find('<')?;
    let close = generic_end(path, open)?;
    Some(familiar(&short_type(&path[..=close])))
}

/// A type the allocator sees as one of the standard library's or
/// `indexmap`'s insides, named as the type a program writes: the block
/// `Arc::new` allocates is a `Box<ArcInner<T>>`, a `Vec`'s buffer is a
/// `RawVec`, an `IndexMap`'s entries are a `Vec<Bucket<K, V>>` and its index a
/// `RawTable<usize>`. A `RawVec` may be the buffer of another collection
/// built on one, as a `String`'s is a `RawVec<u8>`.
fn familiar(named: &str) -> String {
    let named = match inside(named, "RawVec<", ">") {
        Some(element) => format!("Vec<{element}>"),
        None => named.to_string(),
    };
    let named = named.as_str();
    if named == "RawTable<usize>" {
        return "IndexMap or IndexSet index".to_string();
    }
    if let Some(held) = inside(named, "Box<ArcInner<", ">>") {
        return format!("Arc<{held}>");
    }
    if let Some(held) = inside(named, "Box<RcInner<", ">>") {
        return format!("Rc<{held}>");
    }
    if let Some(entry) = inside(named, "Vec<Bucket<", ">>") {
        return match entry.strip_suffix(", ()") {
            Some(key) => format!("IndexSet<{key}> entries"),
            None => format!("IndexMap<{entry}> entries"),
        };
    }
    if let Some(entry) = inside(named, "Core<", ">") {
        return format!("IndexMap<{entry}> storage");
    }
    named.to_string()
}

/// What `named` holds between `outer` and `suffix`: `NodeData` of
/// `Box<ArcInner<NodeData>>`.
fn inside<'a>(named: &'a str, outer: &str, suffix: &str) -> Option<&'a str> {
    named.strip_prefix(outer)?.strip_suffix(suffix)
}

/// The index of the `>` that closes the `<` at `open`.
fn generic_end(path: &str, open: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (i, c) in path.char_indices().skip_while(|&(i, _)| i < open) {
        match c {
            '<' => depth += 1,
            '>' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

/// A type with its paths cut to their last part and the default allocator
/// left out: `Arc<NodeData>` for `alloc::sync::Arc<parley::formula::node::
/// NodeData, alloc::alloc::Global>`.
fn short_type(full: &str) -> String {
    MODULE_PATH.replace_all(full, "").replace(", Global>", ">")
}

/// The innermost function of parley on a stack, with its file and line, and
/// the parley function that called it.
fn site_name(stack: &[Resolved]) -> String {
    let mut ours = stack.iter().filter(|frame| is_ours(&frame.name));
    let Some(inner) = ours.next() else {
        return "(no frame of parley)".to_string();
    };
    let mut named = inner.name.clone();
    if let Some(place) = &inner.place {
        let _ = write!(named, " {place}");
    }
    match ours.next() {
        Some(caller) => format!("{named}  <-  {}", caller.name),
        None => named,
    }
}

/// Whether a demangled name is a function of parley, other than the
/// profiler's own.
fn is_ours(name: &str) -> bool {
    let path = name.strip_prefix('<').unwrap_or(name);
    (path.starts_with("parley::") || path.starts_with("parley["))
        && !path.contains("alloc_profile")
}

/// The stack of the current allocation, innermost first.
fn stack() -> Vec<usize> {
    let mut frames = Vec::with_capacity(FRAMES);
    trace(|frame| {
        frames.push(frame.ip().addr().saturating_sub(1));
        frames.len() < FRAMES
    });
    frames
}

fn shard(addr: usize) -> &'static Mutex<BTreeMap<usize, Followed>> {
    &FOLLOWED[(addr >> 4) % SHARDS]
}

/// The slot of `MAYBE_FOLLOWED` for `addr`: the address, without the bits
/// alignment leaves 0, spread by a multiplication and cut to the top bits.
fn filter_slot(addr: usize) -> &'static AtomicU16 {
    let spread = ((addr >> 4) as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    &MAYBE_FOLLOWED[(spread >> (64 - FILTER_BITS)) as usize]
}

/// A lock that a panic while it was held does not keep from being taken:
/// the counts are only reported.
fn locked<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

/// The entry of `Totals::by_size` that counts `size`.
fn size_class(size: u64) -> usize {
    if size <= 1 {
        0
    } else {
        (64 - (size - 1).leading_zeros()) as usize
    }
}

fn size_range(class: usize) -> String {
    match class {
        0 => "0 to 1".to_string(),
        _ => format!(
            "{} to {}",
            grouped((1u64 << (class - 1)) + 1),
            grouped(1u64 << class)
        ),
    }
}

/// A block size as a change in live bytes. No block is half the address
/// space.
fn signed(size: u64) -> i64 {
    i64::try_from(size).expect("a block is smaller than i64::MAX bytes")
}

/// A total, with its thousands separated.
fn total(counter: &AtomicU64) -> String {
    grouped(counter.load(Ordering::Relaxed))
}

/// A total that is a difference, with its thousands separated.
fn signed_total(counter: &AtomicI64) -> String {
    let value = counter.load(Ordering::Relaxed);
    let sign = if value < 0 { "-" } else { "" };
    format!("{sign}{}", grouped(value.unsigned_abs()))
}

/// `n` with its thousands separated by commas.
fn grouped(n: u64) -> String {
    let digits = n.to_string();
    let mut out = String::new();
    for (i, digit) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(digit);
    }
    out
}
