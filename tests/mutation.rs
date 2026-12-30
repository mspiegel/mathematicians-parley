//! A wrong proof is refused somewhere, and never verified.
//!
//! Each mutant is the corpus with one edit that keeps a proof well formed
//! and, most often, makes it wrong: a numeral one more, an order turned
//! around or made strict, a cited line or item another, a line left out of
//! a citation, a hypothesis taken out of a statement, two values of a
//! citation swapped. The mutated theorem is then asked of the checker, and
//! where the checker accepts it, of the elaborator, and where the
//! elaborator builds it, of the verifier.
//!
//! An edit that plainly leaves its line saying what it said is not made:
//! an order turned where its two sides are spelt alike, `n ≤ n` as
//! `n ≥ n`, and a number system narrowed to one a line the reason cites
//! already puts the term in, `N(n) ∈ ℚ` where it cites `N(n) ∈ ℤ` or
//! `N : X → {1, …, k}`. Neither backend writes a membership line, so such
//! an edit would build as committed and read as a fault.
//!
//! Every mutant is refused by the checker, verified, or a fault of the
//! tools, and the test fails on any fault; none is left to be read. The
//! faults are:
//!
//! - a step the checker and the elaborator accept and the verifier refuses:
//!   a step built that the kernel would not take, from a page neither
//!   reader found wrong;
//! - an elaboration that panics where it would report a defect, and a file
//!   built that assumes anything;
//! - a page the checker accepts and the elaborator refuses, which both
//!   backends are to build;
//! - a line left out of a `from` with the step still accepted: the page as
//!   committed cites that line for nothing, which the checker is to refuse;
//! - a file built exactly as committed from a page whose formula changed:
//!   nothing proves what the line now says.
//!
//! A mutant all three accept otherwise proves what its page now says, which
//! an edit can leave true: a narrower hypothesis, `98 < 100` for `97 <
//! 100`, another line cited that says the same.
//!
//! Each file is verified with what it includes and set.mm, and no other,
//! as a reader verifying that one file would.
//!
//! The mutants are many and each the checker accepts is elaborated, so the
//! test is not run with the others. `MUTANTS` says how many to take, in an
//! order shuffled by `MUTATION_SEED`, every one where it is not set:
//!
//! ```text
//! MUTANTS=500 cargo test --release --test mutation -- --ignored --nocapture
//! ```
//!
//! `MUTATION_AT=proofs/wiedijk/bezout.proof:87` asks again of the mutants at the
//! lines it lists, or, with no line, at every line of the files it lists.
//!
//! This reads set.mm, and fails if set.mm cannot be found.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::{Bound, Range};
use std::panic::AssertUnwindSafe;
use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{mpsc, Arc, Mutex};
use std::time::{Duration, Instant};
use std::{env, fs, panic, thread};

use parley::checker::{check_cuts, Cut};
use parley::citing::largest_search;
use parley::corpus::corpus;
use parley::corpus::proof::Theorem;
use parley::formula::notation_id::Spelling;
use parley::formula::page::Written;
use parley::formula::{Grammar, Node, Sorts};
use parley::metamath::elaborate::Options;
use parley::metamath::where_set_mm;
use parley::metamath::Library;
use parley::notations::{
    APPLICATION, COMPLEXES, FUNCTION_TYPE, IN, INTEGERS, INTEGER_RANGE, NATURALS,
    NATURALS0, NUMBER_SYSTEMS, RATIONALS, REALS,
};
use parley::sorts::{sorts_in_scope, Env};
use parley::source::{Disk, Memory, Overlay, Source};
use parley::threads::in_order_slots;
use parley::tools::build::{elaborate_one, library, Libraries};
use parley::tools::{path_of, verify};
use shared::{included, Random};

#[path = "shared/mod.rs"]
mod shared;

/// The threads the cases are shared among: the slots nextest gives this
/// binary's tests (`threads-required` in `.config/nextest.toml`).
const SLOTS: usize = 8;

/// How long each phase of a run took, printed as each ends, so that a run
/// says where its time went.
struct Phases {
    last: Instant,
}

impl Phases {
    fn from(began: Instant) -> Phases {
        Phases { last: began }
    }

    fn ended(&mut self, phase: &str) {
        let now = Instant::now();
        println!("{phase}: {:.1}s", (now - self.last).as_secs_f64());
        self.last = now;
    }
}

/// Tells the thread watching for slow checks that checking has ended, when
/// it is dropped: at the end of checking, and as a panic in a checking
/// thread unwinds past it, where the watcher left waiting would hold the
/// scope open and the test would never end.
struct CheckingEnded<'a> {
    done: &'a AtomicBool,
    watcher: &'a thread::Thread,
}

impl Drop for CheckingEnded<'_> {
    fn drop(&mut self) {
        self.done.store(true, Ordering::Relaxed);
        self.watcher.unpark();
    }
}

/// The seed the order of the mutants is shuffled by where `MUTATION_SEED`
/// does not say another.
const SEED: u64 = 20_261_011;

/// What an elaboration that panicked is given back as, before what the
/// panic said.
const PANICKED: &str = "panicked: ";

/// How many mutants one call of the checker is asked of, reading the corpus
/// once for them.
const SHARE: usize = 50;

/// The most one citation search may ask of the mutants (`largest_search`).
/// A step citing the wrong line searches further than a right one, so this
/// is above what the corpus is held to (`SEARCH_LIMIT` in
/// `tests/planted_check/main.rs`).
const SEARCHED: usize = 4_000;

/// How long checking a share may run before the test names its mutants.
const SLOW: Duration = Duration::from_secs(60);

/// How many verifications run at once: each runs on every core already,
/// and holds a copy of set.mm of its own.
const VERIFYING: usize = 3;

/// The edit a mutant makes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Edit {
    /// A numeral of a formula one more: `k + 1` as `k + 2`.
    Numeral,
    /// An order turned the other way: `a < b` as `a > b`.
    Reversed,
    /// An order made strict, or not: `a < b` as `a ≤ b`.
    Strictness,
    /// A number system the next smaller one: `d ∈ ℤ` as `d ∈ ℕ`.
    Narrowed,
    /// One line or label left out of a `from`.
    Dropped,
    /// A cited line another line of the theorem, or a cited label another
    /// label of its statement.
    OtherLine,
    /// A cited item another item its file cites with the same prefix.
    OtherItem,
    /// A labelled hypothesis taken out of the statement, and out of every
    /// `from` that names it.
    Hypothesis,
    /// The values of two pairs of a citation swapped: `a := x, b := y` as
    /// `a := y, b := x`.
    Swapped,
}

impl Edit {
    fn name(self) -> &'static str {
        match self {
            Edit::Numeral => "a numeral one more",
            Edit::Reversed => "an order turned the other way",
            Edit::Strictness => "an order made strict or not",
            Edit::Narrowed => "a number system narrowed",
            Edit::Dropped => "a cited line left out",
            Edit::OtherLine => "another line cited",
            Edit::OtherItem => "another item cited",
            Edit::Hypothesis => "a hypothesis taken out",
            Edit::Swapped => "two values of a citation swapped",
        }
    }

    /// Whether the edit changes what a line says, rather than what it
    /// cites: built as committed, the kernel proof does not say the line.
    fn says(self) -> bool {
        matches!(
            self,
            Edit::Numeral | Edit::Reversed | Edit::Strictness | Edit::Narrowed
        )
    }
}

/// One mutant: a proof file with one edit made.
struct Mutant {
    edit: Edit,
    path: String,
    /// The theorem's name in its file, and its qualified name.
    theorem: String,
    qualified: String,
    /// The line edited, counting from 1, as it was and as it is.
    line: usize,
    was: String,
    now: String,
    /// What justifies the step the line sits in, `algebra` or
    /// `mun:sum-single`, or `statement` where the line is the theorem's.
    under: String,
    text: String,
}

/// What became of a mutant.
#[derive(Clone, Debug)]
enum Fate {
    /// The checker refused it.
    Checker,
    /// The checker accepted it and the elaborator refused it.
    Elaborator(String),
    /// The elaborator built what is committed: the edit changed nothing the
    /// kernel reads.
    Unchanged,
    /// The elaborator stopped with a panic, where a defect is reported.
    Panicked(String),
    /// The elaborator built a file that assumes something.
    Assumed(String),
    /// The verifier refused what was built.
    Kernel(String),
    /// Verified: the page proves what it now says.
    Survived,
}

impl Fate {
    /// The fault of the tools this fate of a mutant made by `edit` is, if
    /// it is one. Every fate is a fault or is right, and none is left to be
    /// read.
    fn fault(&self, edit: Edit) -> Option<String> {
        match self {
            Fate::Checker => None,
            // A line taken out of a `from` with the step still accepted was
            // cited for nothing, which the checker refuses on the page as
            // committed (`ELABORATION.md`, R3, everything a step names does
            // work).
            _ if edit == Edit::Dropped => Some(
                "the checker accepts the step without the line, so the page as committed \
                 cites it for nothing"
                    .to_string(),
            ),
            // A page the checker accepts is one both backends build.
            Fate::Elaborator(why) => Some(format!(
                "the checker accepted it and the elaborator refused it: {}",
                why.replace('\n', " ")
            )),
            // The line says something else and the kernel proof is the one
            // committed, so nothing proves what the line now says.
            Fate::Unchanged if edit.says() => Some(
                "built as committed though the line now says something else".to_string(),
            ),
            Fate::Panicked(what) => Some(format!("the elaborator panicked: {what}")),
            Fate::Assumed(what) => Some(format!("assumes {what}")),
            Fate::Kernel(what) => Some(format!("the verifier refused it: {what}")),
            // Verified, or a citation changed to one the kernel proof does
            // not read: the page proves what it now says.
            Fate::Unchanged | Fate::Survived => None,
        }
    }

    /// The column of the table the fate counts in: refused by the checker,
    /// right past it, or a fault.
    fn column(&self, edit: Edit) -> usize {
        match (self, self.fault(edit)) {
            (_, Some(_)) => 2,
            (Fate::Checker, None) => 0,
            (_, None) => 1,
        }
    }
}

/// Where a mutant edits a theorem: a line, by its index in the file, and
/// the formula on it an edit of a formula is made within.
struct Formula {
    at: usize,
    text: String,
    /// What the lines its reason cites say: a step's claim's, or a
    /// requires line's; none for a hypothesis, the conclusion or a row.
    cites: Vec<Written>,
}

/// The theorem's formulas, each with the line it is on: its hypotheses and
/// conclusion, its steps' claims, the rows of its calculations and its
/// requires lines' facts.
fn formulas(thm: &Theorem, lines: &[&str]) -> Vec<Formula> {
    let mut out = Vec::new();
    for h in &thm.hypotheses {
        out.push(Formula {
            at: h.line - 1,
            text: h.text.clone(),
            cites: Vec::new(),
        });
    }
    out.push(Formula {
        at: thm.conclusion_line - 1,
        text: thm.conclusion.clone(),
        cites: Vec::new(),
    });
    for step in &thm.steps {
        let cites = cited_claims(thm, &step.just.refs);
        // A claim may run over several lines, up to its justification's; the
        // first starts after the step's number. A claim on one line is the
        // claim as read, without a closing `, which is impossible`.
        let claimed = &lines[step.line - 1..step.just.line - 1];
        if let [_] = claimed {
            out.push(Formula {
                at: step.line - 1,
                text: step.claim_text(),
                cites: cites.clone(),
            });
        } else {
            for (at, written) in (step.line - 1..).zip(claimed) {
                let written = str::trim(written);
                let text = if at == step.line - 1 {
                    written
                        .split_once(char::is_whitespace)
                        .map_or("", |(_, c)| c)
                } else {
                    written
                };
                out.push(Formula {
                    at,
                    text: str::trim(text).to_string(),
                    cites: cites.clone(),
                });
            }
        }
        for (row, line) in &step.just.chain {
            out.push(Formula {
                at: line - 1,
                text: row.clone(),
                cites: Vec::new(),
            });
        }
        for r in &step.requires {
            let cites = match &r.by {
                Ok(by) => cited_claims(thm, &by.refs),
                Err(_) => Vec::new(),
            };
            out.push(Formula {
                at: r.line - 1,
                text: r.fact.text().to_string(),
                cites,
            });
        }
    }
    out
}

/// What the theorem's lines named in `refs` say: a step's claim, by its
/// number or label, or a hypothesis's text, by its label.
fn cited_claims(thm: &Theorem, refs: &[String]) -> Vec<Written> {
    let mut out = Vec::new();
    for r in refs {
        for step in &thm.steps {
            if step.number.to_string() == *r || step.label.as_ref() == Some(r) {
                out.push(step.claim.clone());
            }
        }
        for h in &thm.hypotheses {
            if h.label.as_ref() == Some(r) {
                out.push(Written::new(&h.text, &thm.path, h.line));
            }
        }
    }
    out
}

/// Each numeral of `text` one more, one at a time. A numeral is a run of
/// digits standing alone: not in `H1`, `x₁` or a line's number `1.3`.
fn numerals(text: &str) -> Vec<String> {
    let chars: Vec<(usize, char)> = text.char_indices().collect();
    let joins = |c: char| c.is_alphanumeric() || c == '_' || c == '′';
    let mut out = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        if !chars[i].1.is_ascii_digit() {
            i += 1;
            continue;
        }
        let start = i;
        while i < chars.len() && chars[i].1.is_ascii_digit() {
            i += 1;
        }
        let before = start.checked_sub(1).map(|b| chars[b].1);
        let after = chars.get(i).map(|c| c.1);
        let after_next = chars.get(i + 1).map(|c| c.1);
        let alone = !before.is_some_and(|c| joins(c) || c == '.')
            && !after.is_some_and(joins)
            && !(after == Some('.') && after_next.is_some_and(|c| c.is_ascii_digit()));
        if !alone {
            continue;
        }
        let from = chars[start].0;
        let to = chars.get(i).map_or(text.len(), |c| c.0);
        let Ok(n) = text[from..to].parse::<u64>() else {
            continue;
        };
        out.push(format!("{}{}{}", &text[..from], n + 1, &text[to..]));
    }
    out
}

/// Each order sign of `text` replaced as `turn` says, one at a time.
fn orders(text: &str, turn: fn(char) -> Option<char>) -> Vec<String> {
    text.char_indices()
        .filter_map(|(at, c)| {
            let to = turn(c)?;
            Some(format!("{}{to}{}", &text[..at], &text[at + c.len_utf8()..]))
        })
        .collect()
}

/// Whether an order sign turned in `was`, giving `now`, leaves what it says
/// as it was: `n ≤ n` as `n ≥ n`, where turning the sign swaps two sides
/// spelt alike. Such an edit plants nothing, and the tools are right to
/// take it. A formula that does not read alone, a fragment of a claim
/// over several lines, is taken as changed, so the mutant is still asked.
fn says_the_same(
    was: &str,
    now: &str,
    path: &str,
    line: usize,
    g: &Grammar,
    sorts: &Sorts,
) -> bool {
    let (was, now) = (Written::new(was, path, line), Written::new(now, path, line));
    let (was, now) = (was.sentences(), now.sentences());
    was.len() == now.len()
        && was.iter().zip(now.iter()).all(|(a, b)| {
            match (a.read(g, sorts), b.read(g, sorts)) {
                (Ok(a), Ok(b)) => turned_alike(&a, &b),
                _ => false,
            }
        })
}

/// Whether `turned` is `was` with order signs turned only where the two
/// sides are spelt alike (`says_the_same`).
fn turned_alike(was: &Node, turned: &Node) -> bool {
    let (a, b) = (was.children(), turned.children());
    if a.len() != b.len() {
        return false;
    }
    let sides_alike = a.iter().zip(b).all(|(x, y)| turned_alike(x, y));
    if was.notation() == turned.notation() && was.text() == turned.text() {
        return sides_alike;
    }
    sides_alike && matches!(a, [left, right] if left.spelt_alike(right))
}

/// The number systems, each inside the next.
const SYSTEMS: [Spelling; 6] =
    [NATURALS, NATURALS0, INTEGERS, RATIONALS, REALS, COMPLEXES];

/// Where a number system stands among `SYSTEMS`; None for any other set.
fn system_rank(set: &Node) -> Option<usize> {
    if set.notation() != NUMBER_SYSTEMS {
        return None;
    }
    SYSTEMS.iter().position(|s| *s == set.spelling())
}

/// Whether `now`, a membership in a number system narrowed from a wider
/// one, is said by a line its reason cites: `N(n) ∈ ℚ` where a cited line
/// says `N(n) ∈ ℤ`; and so of a function's type, `w : A → ℝ` where a cited
/// line says `w : A → ℝ` or `w : A → ℤ`. The narrowed line is then still
/// true, and the edit plants nothing. A formula that does not read alone is taken as not
/// said, so the mutant is still asked.
fn narrowed_but_said(
    now: &str,
    cites: &[Written],
    path: &str,
    line: usize,
    g: &Grammar,
    sorts: &Sorts,
) -> bool {
    let now = Written::new(now, path, line);
    let sentences = now.sentences();
    let [sentence] = sentences.as_slice() else {
        return false;
    };
    let Ok(now) = sentence.read(g, sorts) else {
        return false;
    };
    if let (FUNCTION_TYPE, [f, from, into]) = (now.notation(), now.children()) {
        let Some(narrow) = system_rank(into) else {
            return false;
        };
        return cites.iter().any(|cited| {
            cited.sentences().iter().any(|s| {
                s.read(g, sorts)
                    .is_ok_and(|said| typed_within(&said, f, from, narrow))
            })
        });
    }
    let [term, set] = now.children() else {
        return false;
    };
    let Some(narrow) = system_rank(set) else {
        return false;
    };
    if now.spelling() != IN {
        return false;
    }
    cites.iter().any(|cited| {
        cited.sentences().iter().any(|s| {
            let Ok(said) = s.read(g, sorts) else {
                return false;
            };
            said_within(&said, term).is_some_and(|r| r <= narrow)
        })
    })
}

/// Whether `said` types `f` on the set `from`, with values in the number
/// system of rank `narrow` or a narrower one.
fn typed_within(said: &Node, f: &Node, from: &Node, narrow: usize) -> bool {
    match (said.notation(), said.children()) {
        (FUNCTION_TYPE, [g, on, into]) => {
            g.spelt_alike(f)
                && on.spelt_alike(from)
                && system_rank(into).is_some_and(|r| r <= narrow)
        }
        _ => false,
    }
}

/// The narrowest number system a cited line `said` puts `term` in: as a
/// membership, `x ∈ ℤ`, or as a function's type that `term` is a value
/// of, `M : X → {1, …, k}` for `M(j)`, an integer range being in ℤ.
fn said_within(said: &Node, term: &Node) -> Option<usize> {
    let within = |set: &Node| match set.notation() {
        INTEGER_RANGE => SYSTEMS.iter().position(|s| *s == INTEGERS),
        _ => system_rank(set),
    };
    match (said.notation(), said.children()) {
        (_, [t, set]) if said.spelling() == IN && t.spelt_alike(term) => within(set),
        (FUNCTION_TYPE, [f, _, into]) => match (term.notation(), term.children()) {
            (APPLICATION, [g, _]) if g.spelt_alike(f) => within(into),
            _ => None,
        },
        _ => None,
    }
}

fn reversed(c: char) -> Option<char> {
    match c {
        '<' => Some('>'),
        '>' => Some('<'),
        '≤' => Some('≥'),
        '≥' => Some('≤'),
        _ => None,
    }
}

fn strictness(c: char) -> Option<char> {
    match c {
        '<' => Some('≤'),
        '≤' => Some('<'),
        '>' => Some('≥'),
        '≥' => Some('>'),
        _ => None,
    }
}

/// Each number system of `text` the next smaller one, one at a time: ℂ as
/// ℝ, ℝ as ℚ, ℚ as ℤ, ℤ as ℕ, ℕ₀ as ℕ.
fn narrowed(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    for (at, c) in text.char_indices() {
        let after = &text[at + c.len_utf8()..];
        let (to, rest) = match c {
            'ℂ' => ("ℝ", after),
            'ℝ' => ("ℚ", after),
            'ℚ' => ("ℤ", after),
            'ℤ' => ("ℕ", after),
            'ℕ' => match after.strip_prefix('₀') {
                Some(rest) => ("ℕ", rest),
                None => continue,
            },
            _ => continue,
        };
        out.push(format!("{}{to}{rest}", &text[..at]));
    }
    out
}

/// A `from` list on the line at `at`: where its names start, and the names.
/// None on a note's lines, whose prose may say "the vectors from B", and
/// where a name is not one a line is cited by, so that "the integral from
/// a" is no list.
fn from_list<'a>(lines: &[&'a str], at: usize) -> Option<(usize, Vec<&'a str>)> {
    if in_note(lines, at) {
        return None;
    }
    let line = lines[at];
    let at = line.rfind("from ")? + "from ".len();
    let names: Vec<&str> = line[at..].trim_end().split(", ").collect();
    names.iter().all(|r| cited_name(r)).then_some((at, names))
}

/// Whether the line at `at` is a note's: the `note` line, or one of the
/// lines below it indented to where its text starts.
fn in_note(lines: &[&str], at: usize) -> bool {
    let indent = |l: &str| l.len() - l.trim_start().len();
    let text_column = |l: &str| -> Option<usize> {
        let rest = l.trim_start().strip_prefix("note ")?;
        Some(l.len() - rest.trim_start().len())
    };
    if text_column(lines[at]).is_some() {
        return true;
    }
    let column = indent(lines[at]);
    let mut above = at;
    while above > 0 {
        above -= 1;
        let l = lines[above];
        if let Some(c) = text_column(l) {
            return c == column;
        }
        if l.trim().is_empty() || indent(l) != column {
            return false;
        }
    }
    false
}

/// Whether a word is a name a line is cited by: a label, `H1`, `D2`, `K`
/// or `IH`, or a step's number, `10.6`.
fn cited_name(word: &str) -> bool {
    let label = word.starts_with(|c: char| c.is_ascii_uppercase())
        && word.chars().all(|c| c.is_ascii_alphanumeric() || c == '′');
    let number = !word.is_empty()
        && word
            .split('.')
            .all(|n| !n.is_empty() && n.chars().all(|c| c.is_ascii_digit()));
    label || number
}

/// The line with the `from` list's names `kept`, and the `from` itself
/// gone with the comma or space before it where none is kept. None where
/// the line would be left with nothing after its colon.
fn with_from(line: &str, at: usize, kept: &[&str]) -> Option<String> {
    if !kept.is_empty() {
        return Some(format!("{}{}", &line[..at], kept.join(", ")));
    }
    let head = line[..at - "from ".len()].trim_end();
    let head = head.strip_suffix(',').unwrap_or(head);
    (!head.trim().is_empty() && !head.ends_with(':')).then(|| head.to_string())
}

/// The pairs of a citation on a line, each as where its value starts and
/// ends: the commas between pairs, and not those inside brackets.
fn pair_values(line: &str) -> Vec<(usize, usize)> {
    let Some(item) = line
        .find("mun:")
        .or_else(|| line.find("thm:"))
        .or_else(|| line.find("def:"))
        .or_else(|| line.find("axi:"))
    else {
        return Vec::new();
    };
    let end = line[item..].find(" from ").map_or(line.len(), |e| item + e);
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut part = item;
    let cut = |from: usize, to: usize, out: &mut Vec<(usize, usize)>| {
        if let Some(eq) = line[from..to].find(" := ") {
            let start = from + eq + " := ".len();
            let stop = from + line[from..to].trim_end().len();
            out.push((start, stop));
        }
    };
    for (i, c) in line[item..end].char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => {
                cut(part, item + i, &mut out);
                part = item + i + 1;
            }
            _ => {}
        }
    }
    cut(part, end, &mut out);
    out
}

/// The lines of a file a theorem's text runs over, by index: from its
/// `theorem` line to the next theorem's, or the end.
fn region(thm: &Theorem, every: &[&Theorem], lines: usize) -> Range<usize> {
    let next = every
        .iter()
        .filter(|t| t.path == thm.path && t.line > thm.line)
        .map(|t| t.line - 1)
        .min()
        .unwrap_or(lines);
    thm.line - 1..next
}

/// What justifies the step the file line `at` (an index) sits in.
fn under(thm: &Theorem, at: usize) -> String {
    thm.steps
        .iter()
        .filter(|s| s.line - 1 <= at)
        .max_by_key(|s| s.line)
        .map_or("statement".to_string(), |s| {
            if s.just.chain.iter().any(|(_, l)| l - 1 == at) {
                format!("{} (a row)", s.just.head)
            } else {
                s.just.head.to_string()
            }
        })
}

/// Every mutant of every theorem under `proofs/`.
fn mutants(tree: &dyn Source) -> Vec<Mutant> {
    let found = corpus(tree).expect("the corpus reads");
    let theorems: Vec<&Theorem> = found
        .theorems
        .iter()
        .map(|t| &**t)
        .filter(|t| t.path.starts_with("proofs/"))
        .collect();
    let g = Grammar::load(&found.records).expect("the grammar loads");
    let mut out = Vec::new();
    for thm in &theorems {
        let sorts = sorts_in_scope(
            thm,
            Env {
                g: &g,
                scopes: &found.scopes,
            },
        );
        let text = tree.read_text(&thm.path).expect("a proof file reads");
        let lines: Vec<&str> = text.split('\n').collect();
        let mut add = |edit: Edit, at: usize, now: String, edited: Vec<String>| {
            out.push(Mutant {
                edit,
                path: thm.path.clone(),
                theorem: thm.name.clone(),
                qualified: thm.qualified(),
                line: at + 1,
                was: lines[at].trim().to_string(),
                now: now.trim().to_string(),
                under: under(thm, at),
                text: edited.join("\n"),
            });
        };
        let one_line = |at: usize, now: &str| -> Vec<String> {
            let mut edited: Vec<String> = lines.iter().map(|l| l.to_string()).collect();
            edited[at] = now.to_string();
            edited
        };
        for f in formulas(thm, &lines) {
            let line = lines[f.at];
            let Some(start) = line.find(&f.text) else {
                continue;
            };
            let (head, tail) = (&line[..start], &line[start + f.text.len()..]);
            for (edit, made) in [
                (Edit::Numeral, numerals(&f.text)),
                (Edit::Reversed, orders(&f.text, reversed)),
                (Edit::Strictness, orders(&f.text, strictness)),
                (Edit::Narrowed, narrowed(&f.text)),
            ] {
                for m in made {
                    if edit == Edit::Reversed
                        && says_the_same(&f.text, &m, &thm.path, f.at + 1, &g, &sorts)
                    {
                        continue;
                    }
                    if edit == Edit::Narrowed
                        && narrowed_but_said(
                            &m,
                            &f.cites,
                            &thm.path,
                            f.at + 1,
                            &g,
                            &sorts,
                        )
                    {
                        continue;
                    }
                    let now = format!("{head}{m}{tail}");
                    add(edit, f.at, now.clone(), one_line(f.at, &now));
                }
            }
        }
        let span = region(thm, &theorems, lines.len());
        let steps: Vec<String> =
            thm.steps.iter().map(|s| s.number.to_string()).collect();
        let labels: Vec<String> = thm
            .hypotheses
            .iter()
            .filter_map(|h| h.label.clone())
            .collect();
        let mut items: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
        for l in &lines {
            for word in l.split([' ', ',']) {
                if let Some((prefix, name)) = word.split_once(':') {
                    if ["mun", "thm", "def", "axi"].contains(&prefix)
                        && !name.is_empty()
                    {
                        items.entry(prefix).or_default().insert(word);
                    }
                }
            }
        }
        for at in span.clone() {
            let line = lines[at];
            if let Some((start, names)) = from_list(&lines, at) {
                for i in 0..names.len() {
                    let kept: Vec<&str> = names
                        .iter()
                        .enumerate()
                        .filter(|(j, _)| *j != i)
                        .map(|(_, n)| *n)
                        .collect();
                    if let Some(now) = with_from(line, start, &kept) {
                        add(Edit::Dropped, at, now.clone(), one_line(at, &now));
                    }
                    let other =
                        if let Some(k) = steps.iter().position(|s| s == names[i]) {
                            k.checked_sub(1).map(|k| steps[k].clone())
                        } else {
                            labels.iter().find(|l| l.as_str() != names[i]).cloned()
                        };
                    if let Some(other) = other {
                        let mut swapped: Vec<&str> = names.clone();
                        swapped[i] = &other;
                        let now = format!("{}{}", &line[..start], swapped.join(", "));
                        add(Edit::OtherLine, at, now.clone(), one_line(at, &now));
                    }
                }
            }
            for word in line.split([' ', ',']) {
                let Some((prefix, _)) = word.split_once(':') else {
                    continue;
                };
                let Some(same) = items.get(prefix) else {
                    continue;
                };
                let next = same
                    .range::<&str, _>((Bound::Excluded(word), Bound::Unbounded))
                    .next()
                    .or_else(|| same.iter().next())
                    .filter(|n| **n != word);
                if let Some(next) = next {
                    let now = line.replacen(word, next, 1);
                    add(Edit::OtherItem, at, now.clone(), one_line(at, &now));
                }
            }
            let values = pair_values(line);
            for w in values.windows(2) {
                let (a, b) = (&line[w[0].0..w[0].1], &line[w[1].0..w[1].1]);
                if a == b {
                    continue;
                }
                let now = format!(
                    "{}{b}{}{a}{}",
                    &line[..w[0].0],
                    &line[w[0].1..w[1].0],
                    &line[w[1].1..]
                );
                add(Edit::Swapped, at, now.clone(), one_line(at, &now));
            }
        }
        for h in &thm.hypotheses {
            let Some(label) = &h.label else { continue };
            let mut edited: Vec<String> = lines.iter().map(|l| l.to_string()).collect();
            for at in span.clone() {
                let Some((start, names)) = from_list(&lines, at) else {
                    continue;
                };
                let kept: Vec<&str> =
                    names.iter().copied().filter(|n| n != label).collect();
                if kept.len() < names.len() {
                    if let Some(now) = with_from(lines[at], start, &kept) {
                        edited[at] = now;
                    }
                }
            }
            edited.remove(h.line - 1);
            add(Edit::Hypothesis, h.line - 1, String::new(), edited);
        }
    }
    out
}

/// The mutants in an order shuffled by `seed`.
fn shuffled(mut all: Vec<Mutant>, seed: u64) -> Vec<Mutant> {
    let mut random = Random::new(seed);
    for i in (1..all.len()).rev() {
        let j = random.below(i as u64 + 1) as usize;
        all.swap(i, j);
    }
    all
}

#[test]
#[ignore = "elaborates every mutant the checker accepts; run on its own"]
fn a_wrong_proof_is_refused_and_never_verified() {
    let began = Instant::now();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let clean = Memory::copy(&Disk::new(root), &["corpus", "proofs", "tests"]).unwrap();
    let seed = env::var("MUTATION_SEED")
        .ok()
        .map(|s| s.parse::<u64>().expect("MUTATION_SEED is a number"))
        .unwrap_or(SEED);
    let all = shuffled(mutants(&clean), seed);
    let total = all.len();
    let wanted = env::var("MUTANTS")
        .ok()
        .map(|s| s.parse::<usize>().expect("MUTANTS is a number"))
        .unwrap_or(total);
    // `MUTATION_AT` keeps the mutants at the lines it lists, `path:line`
    // with commas between, to ask again of what a run reported; each is
    // then checked on its own, so that one running away is named alone. A
    // `path` with no line keeps every mutant of the file, checked in shares.
    let at: Option<Vec<String>> = env::var("MUTATION_AT")
        .ok()
        .map(|s| s.split(',').map(|p| p.trim().to_string()).collect());
    let taken: Vec<Mutant> = all
        .into_iter()
        .filter(|m| {
            at.as_ref().is_none_or(|at| {
                at.contains(&format!("{}:{}", m.path, m.line))
                    || at.iter().any(|a| **a == *m.path.to_string())
            })
        })
        .take(wanted)
        .collect();
    let by_line = at.is_some_and(|at| at.iter().any(|a| a.contains(':')));
    let share = if by_line { 1 } else { SHARE };
    println!("{} of {total} mutants, seed {seed}", taken.len());
    let mut phases = Phases::from(began);
    phases.ended("making the mutants");

    // Checked a share at a time on every core, each share reading the corpus
    // once. A share still running after `SLOW` is named, since the test
    // cannot stop it: a checker that runs away on a page is a fault too.
    let shares: Vec<Range<usize>> = (0..taken.len())
        .step_by(share)
        .map(|s| s..(s + share).min(taken.len()))
        .collect();
    let running: Mutex<BTreeMap<usize, Instant>> = Mutex::new(BTreeMap::new());
    let done = AtomicBool::new(false);
    let checked: Vec<Vec<String>> = thread::scope(|scope| {
        // Woken when checking ends, so the phase does not wait out a sleep.
        let watching = scope.spawn(|| {
            let mut named: BTreeSet<usize> = BTreeSet::new();
            while !done.load(Ordering::Relaxed) {
                thread::park_timeout(Duration::from_secs(5));
                let now = running.lock().unwrap().clone();
                for (share, began) in now {
                    if began.elapsed() > SLOW && named.insert(share) {
                        eprintln!("checking one of these has run past {SLOW:?}:");
                        for m in &taken[shares[share].clone()] {
                            eprintln!(
                                "  {}:{} ({})  {}",
                                m.path,
                                m.line,
                                m.edit.name(),
                                m.now
                            );
                        }
                    }
                }
            }
        });
        let ended = CheckingEnded {
            done: &done,
            watcher: watching.thread(),
        };
        let out = in_order_slots(
            SLOTS,
            &(0..shares.len()).collect::<Vec<usize>>(),
            || (),
            |_, &share| {
                running.lock().unwrap().insert(share, Instant::now());
                let cuts: Vec<Cut> = taken[shares[share].clone()]
                    .iter()
                    .map(|m| Cut {
                        path: m.path.clone(),
                        text: m.text.clone(),
                        theorem: m.theorem.clone(),
                    })
                    .collect();
                let said = check_cuts(&clean, &cuts).expect("the corpus checks");
                running.lock().unwrap().remove(&share);
                said
            },
        );
        drop(ended);
        out.into_iter().flatten().collect()
    });
    phases.ended("checking");
    let largest = largest_search();
    println!("the largest citation search asked {largest} hypotheses");
    let read = library(root, None)
        .expect(
            "set.mm is found: say where it is with SET_MM, or leave a copy at the root",
        )
        .shared();
    phases.ended("reading set.mm for the elaborator");
    let accepted: Vec<usize> = (0..taken.len())
        .filter(|&i| checked[i].is_empty())
        .collect();
    let built = in_order_slots(
        SLOTS,
        &accepted,
        || Library::new(Arc::clone(&read)),
        |lib: &mut Library, &i| {
            let m = &taken[i];
            let mut tree = Overlay::new(&clean);
            tree.write(&m.path, m.text.clone().into_bytes());
            let run = panic::catch_unwind(AssertUnwindSafe(|| {
                // The mutated theorem checked alone: the build reads the
                // checker's record of it and of no other.
                elaborate_one(&tree, &m.qualified, lib, Options::default())
                    .map(|e| e.text)
                    .map_err(|p| p.to_string())
            }));
            run.unwrap_or_else(|panic| {
                // What the library held when it stopped is not to be trusted.
                *lib = Library::new(Arc::clone(&read));
                let said = panic
                    .downcast_ref::<String>()
                    .cloned()
                    .or_else(|| panic.downcast_ref::<&str>().map(|s| s.to_string()))
                    .unwrap_or_default();
                Err(format!("{PANICKED}{said}"))
            })
        },
    );

    phases.ended(&format!(
        "elaborating the {} the checker accepts",
        accepted.len()
    ));
    let mut fates: Vec<Fate> = checked.iter().map(|_| Fate::Checker).collect();
    let mut to_verify: Vec<(usize, String)> = Vec::new();
    for (&i, result) in accepted.iter().zip(built) {
        let m = &taken[i];
        fates[i] = match result {
            Err(said) => match said.strip_prefix(PANICKED) {
                Some(said) => Fate::Panicked(said.to_string()),
                None => Fate::Elaborator(said),
            },
            Ok(text) => {
                let path = path_of(&m.qualified);
                let assumed: Vec<&str> = text
                    .lines()
                    .filter(|l| l.split_whitespace().nth(1) == Some("$a"))
                    .collect();
                if clean.read_text(&path).ok().as_deref() == Some(text.as_str()) {
                    Fate::Unchanged
                } else if !assumed.is_empty() {
                    Fate::Assumed(assumed.join(" | "))
                } else {
                    to_verify.push((i, text));
                    Fate::Survived
                }
            }
        };
    }

    let libraries = Libraries::read_verifying_often(
        &where_set_mm(None, root)
            .expect("set.mm is found: say where it is with SET_MM"),
    )
    .expect("set.mm reads");
    phases.ended("reading set.mm for the verifier");
    let verdicts = in_order_slots(
        VERIFYING,
        &to_verify,
        || (),
        |_, (i, text)| {
            let m = &taken[*i];
            let path = path_of(&m.qualified);
            let mut tree = Overlay::new(&clean);
            tree.write(&path, text.clone().into_bytes());
            let files = included(&tree, &path, text);
            verify::run(&tree, &files, Some(&libraries))
        },
    );
    phases.ended(&format!("verifying the {} built", to_verify.len()));
    for ((i, _), said) in to_verify.iter().zip(verdicts) {
        if !said.green() {
            fates[*i] = Fate::Kernel(said.printed.trim().replace('\n', " | "));
        }
    }

    let mut table: BTreeMap<Edit, [usize; 3]> = BTreeMap::new();
    for (m, fate) in taken.iter().zip(&fates) {
        table.entry(m.edit).or_default()[fate.column(m.edit)] += 1;
    }
    println!(
        "\n{:<36} {:>8} {:>9} {:>7}",
        "edit", "refused", "verified", "faults"
    );
    for (edit, [c, v, f]) in &table {
        println!("{:<36} {c:>8} {v:>9} {f:>7}", edit.name());
    }
    let say = |m: &Mutant, what: &str| {
        format!(
            "{}:{} ({}, {}) {}\n    was: {}\n    now: {}",
            m.path,
            m.line,
            m.edit.name(),
            m.under,
            what,
            m.was,
            m.now
        )
    };
    let faults: Vec<String> = taken
        .iter()
        .zip(&fates)
        .filter_map(|(m, fate)| fate.fault(m.edit).map(|f| say(m, &f)))
        .collect();
    assert!(
        faults.is_empty(),
        "mutants the tools took wrongly:\n{}",
        faults.join("\n")
    );
    assert!(
        largest <= SEARCHED,
        "a citation search asked {largest} hypotheses, more than {SEARCHED}"
    );
}

/// A panic while checking ends the watch for slow checks, so the scope
/// closes and the panic fails the test, where a watcher left waiting would
/// hold the scope open for ever. The scope runs on a thread of its own, and
/// a watch that does not end is a timeout here.
#[test]
fn a_panic_while_checking_ends_the_watch() {
    let (sent, said) = mpsc::channel();
    thread::spawn(move || {
        let done = AtomicBool::new(false);
        let checked = panic::catch_unwind(AssertUnwindSafe(|| {
            thread::scope(|scope| {
                let watching = scope.spawn(|| {
                    while !done.load(Ordering::Relaxed) {
                        thread::park_timeout(Duration::from_secs(5));
                    }
                });
                let _ended = CheckingEnded {
                    done: &done,
                    watcher: watching.thread(),
                };
                panic!("a checking thread panicked");
            })
        }));
        sent.send(checked.is_err()).unwrap();
    });
    let unwound = said
        .recv_timeout(Duration::from_secs(60))
        .expect("the watch ended after the panic, and the scope closed");
    assert!(unwound, "the panic reached the test");
}

/// A cut whose theorem cites itself is refused, as the whole page is: the
/// cycle is the corpus check's to find, and a cut is asked it too.
#[test]
fn a_cut_whose_theorem_cites_itself_is_refused() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let clean = Memory::copy(&Disk::new(root), &["corpus", "proofs", "tests"]).unwrap();
    let path = "proofs/wiedijk/pythagoras.proof";
    let text = fs::read_to_string(root.join(path)).unwrap();
    let was = "    thm:angle-angle-similar, from H7, H8, H9, H10\n";
    assert!(text.contains(was), "{path} cites angle-angle-similar");
    let cut = Cut {
        path: path.to_string(),
        text: text.replacen(
            was,
            "    thm:similar-triangles, from H7, H8, H9, H10\n",
            1,
        ),
        theorem: "similar-triangles".to_string(),
    };
    let said = check_cuts(&clean, &[cut]).expect("the corpus checks");
    assert!(
        said[0]
            .iter()
            .any(|p| p.ends_with("theorem similar-triangles cites itself")),
        "the cut was not refused for citing itself: {said:?}"
    );
}
