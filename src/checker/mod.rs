//! Checking the corpus against `GRAMMAR.md`.
//!
//! Reports the grammar, the numbering, block structure, pointer resolution,
//! the scope of every citation, calculation chains, that every formula on
//! the page parses one way, that a citation supplies the hypotheses of what
//! it cites, and that its claim is what that item concludes. It does not
//! build the kernel proof; that needs the elaborator.
//!
//! # Threads
//!
//! A run reads the corpus's sorts once and hands the reading to every
//! worker, which then checks the theorems it takes (`front`). So values
//! are of two kinds.
//!
//! - **Shared by every thread**, read and never changed: the `Corpus`, the
//!   `Readings` of its sorts, whose tables are `Frozen`, the sentences
//!   parsed to read them (`Sorted`), the `ItemReading` of every item, each
//!   `CheckedTheorem`, and the trees (`Node`) and sorts (`Sort`) in them.
//!   Equal leaves and sorts are one object whichever thread made them
//!   (`formula::interner`). The test `shareable` holds each of these to
//!   `Send + Sync`, so a field that stops one crossing threads fails there.
//! - **Owned by one worker**, which fills them as it asks: its `Grammar`,
//!   whose parsed sentences are `Seeded` with those the reading parsed, and
//!   its `Checking`, `Known` and `Library`. Their caches are `Memo`s and
//!   cells, which take no lock, and are never handed to another thread.
//!
//! Both kinds hold their parts by `Arc`, so which kind a value is shows in
//! the list above and in its caches, not in its handles.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::iter;
use std::mem;
use std::slice;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

use std::thread;

use indexmap::{IndexMap, IndexSet};

use crate::citing::{Introduced, Library, Proved};
use crate::corpus::define::defined_marks;
use crate::corpus::proof::{chain_reasons, reason_as_step, Range, ReadAs};
use crate::corpus::{
    index, link_definitions, link_functions, module_of, parse_database, parse_proof,
    proof_files, record_files, Called, Corpus, FileScope, Intro, Item, Method, Record,
    RecordKind, ScopeId, Step, Theorem,
};
use crate::formula::grammar::Parsed;
use crate::formula::notation_id::Spelling;
use crate::formula::page::{self, Sentence, Sentences, Written};
use crate::formula::{Grammar, Node, Sort, Sorts};
use crate::matching::Context;
use crate::outcome::{At, Checked, Problem, Route};
use crate::sorts::{
    cited_statement, infer, settled, statement_definitions, CitedStatement, Env,
};
use crate::source::Source;
use crate::text::check_encoding;

use crate::citing::bounds::{PartBounds, SaidBounds};
use crate::citing::finite::{FiniteSets, Named, SaidFinite};
use crate::citing::number_sets::Between;
use crate::citing::things::ThingTypes;
use crate::citing::{finite, number_sets};
use crate::corpus::proof::CHAIN_RELATIONS;
use crate::corpus::{
    phrases, proof, DefineLine, DefineParts, Justification, Requires, RuleText,
};
use crate::formula::node::ByShape;
use crate::formula::notation_id::NotationId;
use crate::formula::symbol::Symbol;
use crate::formula::token::{RAISED, RAISED_OTHERS};
use crate::formula::Binds;
use crate::formula::{Whole, RAISED_HOLE};
use crate::matching::{Binding, Defined, FxIndexMap, Tree};
use crate::memo::Frozen;
use crate::notations::{
    APPLICATION, CARDINALITY, FOR_ALL, FUNCTION_TYPE, MEMBERSHIP, PROPERTY_OF,
};
use crate::rules::System;
/// What the check printed, and the status it exits with.
pub use crate::said::Said as Outcome;
use crate::sorts::introduction::{Form, Introduction};
use crate::{citing, corpus, matching, sorts, text, threads};
pub use library::{statements_in_scope, Known, SaidFrom};
pub use record::{CheckedTheorem, LibraryReading};
pub use structure::{cited_in_order, out_of_reach, unresolved};
use work::Work;

mod angles;
mod bounds;
mod citations;
pub mod conditions;
mod database;
pub mod equal_by_algebra;
mod formulas;
mod intervals;
mod library;
pub mod record;
mod rests;
pub mod shapes;
mod structure;
mod work;
pub mod written;

/// A variable may be a Greek letter and may carry a subscript or a prime.
/// These are not notation and have no record of their own; see `GRAMMAR.md`.
const IDENTIFIER_CHARACTERS: &str =
    "αβγδεζηθικλμνξοπρστυφχψωΑΒΓΔΕΖΗΘΙΚΛΜΝΞΟΠΡΣΤΥΦΧΨΩ₀₁₂₃₄₅₆₇₈₉′";

/// The relations a calculation's lines join by, as the skeleton cuts them.
const RELATIONS: [&str; 6] = CHAIN_RELATIONS;

/// What a run found: every defect.
#[derive(Clone, Default)]
pub struct Report {
    pub problems: Vec<Problem>,
}

impl Report {
    pub fn say(&mut self, path: &str, line: impl Into<At>, message: impl Into<String>) {
        self.problems.push(Problem::new(path, line, message));
    }

    /// A step resting on `method` that its decider settles neither way: the
    /// checker examines every closure step (`methods`), so a claim the
    /// method cannot decide is one the step may not rest on it for.
    pub fn undecided(&mut self, path: &str, method: Method, step: &Step) {
        self.say(
            path,
            step.just.line,
            format!(
                "{} names {}, which does not decide what it claims",
                step.called(),
                method.as_str()
            ),
        );
    }
}

/// Check the corpus under the source's root.
pub fn run(source: &dyn Source) -> Outcome {
    run_named(source, None)
}

/// `run` on `slots` workers, whatever `PARLEY_THREADS` says: for a test that
/// nextest gives that many slots (`threads::in_order_slots`).
pub fn run_slots(source: &dyn Source, slots: usize) -> Outcome {
    let ask = Ask {
        wanted: &|_| true,
        pairs: PairsAsked::Yes,
        conditions: ConditionsAsked::Yes,
    };
    match front_on(slots, source, &ask) {
        Ok(front) => front.said(),
        Err(out) => out,
    }
}

/// Check the theorem whose full name is `name`, or every theorem of the
/// proof file it names, `proofs/wiedijk/wilson/wilson` or
/// `proofs/wiedijk/wilson`; every theorem where there is no name. What
/// reading the corpus finds outside every theorem is said either way, as
/// every theorem reads the whole corpus.
pub fn run_named(source: &dyn Source, name: Option<&str>) -> Outcome {
    let wanted = |thm: &Theorem| {
        name.is_none_or(|name| {
            thm.qualified() == name || thm.module() == name.trim_end_matches(".proof")
        })
    };
    let ask = Ask {
        wanted: &wanted,
        pairs: PairsAsked::Yes,
        conditions: ConditionsAsked::Yes,
    };
    let front = match front(source, &ask) {
        Ok(front) => front,
        Err(out) => return out,
    };
    match name {
        Some(name) if front.asked == 0 => Outcome {
            printed: String::new(),
            complained: format!("no theorem or proof file {}\n", text::repr(name)),
            status: 2,
        },
        Some(_) => summary(
            front.report(),
            Counts {
                checked: Some(front.asked),
                ..front.counts
            },
        ),
        None => front.said(),
    }
}

/// What `front` is asked for: which theorems, whether a pair naming a
/// letter for itself is asked whether it does work, and whether a partial
/// operation a step writes is asked its condition.
pub struct Ask<'a> {
    pub wanted: &'a (dyn Fn(&Theorem) -> bool + Sync),
    pub pairs: PairsAsked,
    pub conditions: ConditionsAsked,
}

/// Whether each partial operation a step writes shows its condition
/// (`formulas::check_conditions`). A proof is asked. A theorem's statement
/// is not, and a restatement a tool writes for itself (`tools::restated`)
/// is one step repeating an item's statement, so it is not either.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ConditionsAsked {
    Yes,
    No,
}

/// Whether each pair naming a letter for itself, in a theorem checked
/// clean, is asked whether the theorem holds without it
/// (`check_pairs_needed`). The page is asked: the pair is how it is
/// written. A theorem the tools write for themselves, a restatement citing
/// an item (`tools::restated`), gives every letter its value on purpose,
/// and is not.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PairsAsked {
    Yes,
    No,
}

/// The corpus read, checked and recorded by one run (`front`): what
/// `parley check` reports, and what a build builds from.
pub struct Front {
    /// What the check reports outside every theorem: of the files, the
    /// records and how the corpus holds together. A theorem's own problems
    /// are its record's (`CheckedTheorem::problems`).
    pub outside: Report,
    counts: Counts,
    /// How many theorems were asked.
    pub asked: usize,
    pub checked: CheckedCorpus,
}

impl Front {
    /// Every problem the check reports: those outside every theorem, and
    /// each theorem's.
    pub fn report(&self) -> Report {
        let mut out = self.outside.clone();
        for record in self.checked.theorems.values() {
            out.problems.extend(record.problems.iter().cloned());
        }
        out
    }

    /// What `parley check` prints of this run, and the status it exits with.
    pub fn said(&self) -> Outcome {
        summary(self.report(), self.counts)
    }
}

/// The corpus under `source` read, checked and recorded: every check
/// `parley check` makes, and every record a build reads. `parley check`
/// prints what it reports and a build builds from it, so the build is the
/// check with a backend after it.
///
/// The corpus is read once, and the sorts of its records and theorems are
/// read once from it, on a thread of their own (`read_sorts`), whose
/// grammar goes when it ends; the sentences it parsed are kept for the
/// next reading of the same records (`Grammar::freeze`). Its theorems are
/// then shared among `threads()` workers. Each prepares its own grammar
/// and library from the one reading and the one set of sorts, since a
/// grammar is not shared between threads, and takes the next theorem not
/// yet taken, so that a theorem with many lines to ask does not hold the
/// others back. A worker parses only what checking its theorems asks.
/// What reading the corpus finds is said once, by the first, which also
/// reads the library.
pub fn front(source: &dyn Source, ask: &Ask<'_>) -> Result<Front, Outcome> {
    front_on(threads::threads(), source, ask)
}

/// The corpus under `source` read, and the sorts of its records and
/// theorems read once from it on a thread of their own (`sorts_of`), for
/// workers to share (`Sorting::Shared`).
fn read_and_sorted(source: &dyn Source) -> Result<(Read, Sorted), Outcome> {
    let mut read = read_corpus(source, &FileReads::new())?;
    if !read.whole {
        let counts = counts_of(&read.corpus);
        return Err(summary(read.report, counts));
    }
    let corpus = &read.corpus;
    let sorted = thread::scope(|scope| {
        scope
            .spawn(|| sorts_of(corpus))
            .join()
            .expect("the thread reading the sorts did not panic")
    });
    match sorted {
        Ok(sorted) => Ok((read, sorted)),
        // A notation no grammar can be built from ends the run, with what
        // the corpus as read was found to say, as `prepared_in` ends it.
        Err(p) => {
            let mut report = mem::take(&mut read.report);
            check_read(
                &mut report,
                corpus,
                &index(&corpus.records, &corpus.theorems),
            );
            report.problems.push(p);
            Err(summary(report, counts_of(corpus)))
        }
    }
}

/// `front` on `workers` workers, whatever `PARLEY_THREADS` says: for a test
/// that nextest gives that many slots (`threads::in_order_slots`).
pub fn front_on(
    workers: usize,
    source: &dyn Source,
    ask: &Ask<'_>,
) -> Result<Front, Outcome> {
    let (mut read, sorted) = read_and_sorted(source)?;
    let corpus = &read.corpus;
    let sorted = &sorted;
    let next = AtomicUsize::new(0);
    let mut found = Some(mem::take(&mut read.report));
    let done = thread::scope(|scope| {
        let running: Vec<_> = (0..workers)
            .map(|w| {
                let next = &next;
                let report = found.take().unwrap_or_default();
                scope.spawn(move || {
                    front_worker(corpus, sorted, report, ask, next, w == 0)
                })
            })
            .collect();
        running
            .into_iter()
            .map(|h| h.join().expect("no checker thread panicked"))
            .collect::<Vec<_>>()
    });
    let mut first: Option<(Report, Counts)> = None;
    let mut theorems = Vec::new();
    let mut library = None;
    for worker in done {
        let (report, counts, (taken, read_library)) = worker?;
        first.get_or_insert((report, counts));
        theorems.extend(taken);
        library = library.or(read_library);
    }
    let (report, counts) = first.expect("at least one worker");
    let library = library.expect("the first worker reads the library");
    theorems.sort_by_key(|t: &Taken| t.at);
    finished(read.corpus, report, counts, theorems, library)
}

/// A theorem checked and recorded, by its place in the corpus.
struct Taken {
    at: usize,
    record: CheckedTheorem,
}

/// The sorts of every record and theorem of `corpus` (`read_sorts`), read
/// with a grammar of this thread's, and the sentences that grammar parsed,
/// frozen for the workers' grammars to start from.
fn sorts_of(corpus: &Corpus) -> Checked<Sorted> {
    let grammar = Grammar::load(&corpus.records)?;
    grammar.seed_with_earlier();
    let env = Env {
        g: &grammar,
        scopes: &corpus.scopes,
    };
    let readings = read_sorts(corpus, env, None);
    Ok(Sorted {
        readings,
        parsed: grammar.freeze(),
    })
}

/// One worker of `front`: each theorem it takes of `corpus` checked and
/// recorded with the sorts `readings` holds, and, where it is `first`, the
/// library read. `report` holds what reading the corpus found for the
/// first worker and is empty for the others, so that it is said once.
#[allow(clippy::type_complexity)]
fn front_worker(
    corpus: &Corpus,
    sorted: &Sorted,
    report: Report,
    ask: &Ask<'_>,
    next: &AtomicUsize,
    first: bool,
) -> Result<(Report, Counts, (Vec<Taken>, Option<LibraryReading>)), Outcome> {
    let checks = if first {
        CorpusChecks::Run
    } else {
        CorpusChecks::Skipped
    };
    prepared_in(corpus, report, checks, Sorting::Shared(sorted), |_, c| {
        let taken = taken(c, ask, || Some(next.fetch_add(1, Ordering::Relaxed)));
        let library = first.then(|| library_reading(c, &corpus.records));
        (taken, library)
    })
}

/// Each theorem `next` gives that `ask` wants, checked and recorded, until
/// `next` gives none or one past the last: the one step `front` and
/// `Clean::run_edited` take for a theorem.
fn taken(
    c: &mut Checking<'_>,
    ask: &Ask<'_>,
    mut next: impl FnMut() -> Option<usize>,
) -> Vec<Taken> {
    let theorems = c.theorems;
    c.conditions = ask.conditions;
    let items = Arc::clone(&c.item_readings);
    let mut out = Vec::new();
    while let Some(at) = next() {
        let Some(thm) = theorems.get(at) else {
            break;
        };
        if !(ask.wanted)(thm) {
            continue;
        }
        let mut own = Report::default();
        match ask.pairs {
            PairsAsked::Yes => check_nth(&mut own, c, at),
            PairsAsked::No => {
                check_theorem(&mut own, c, thm, &c.known[at], &c.clashes[at])
            }
        }
        out.push(Taken {
            at,
            record: theorem_record(c, at, &items, own),
        });
        c.known[at].forget();
    }
    out
}

/// What the checker reads of the library, which every theorem's record
/// shares (`LibraryReading`).
fn library_reading(c: &Checking<'_>, records: &[Record]) -> LibraryReading {
    let groups = c.library.all_groups();
    let phrases = written::library_phrases(records, &groups);
    let function_types = c.library.all_function_types();
    let item_facts = written::item_facts(
        &groups,
        &phrases,
        c.env.g,
        &c.library.ctx,
        &function_types,
        &written::record_graphs(records),
    );
    LibraryReading {
        record_sorts: c.record_sorts.clone(),
        cited: c.cited.clone(),
        groups,
        function_types,
        shapes: c.library.all_shapes_said(),
        statement_shapes: c.library.all_statement_shapes(),
        item_facts,
        property_domains: property_domains(c, records),
        slot_sets: slot_sets(c, records),
        targets: c.library.targets.clone(),
        commuting: structure::commuting_meanings(
            records,
            c.phrase_readings,
            &c.library.ctx,
        ),
        symbol_recursions: c.symbols.clone(),
    }
}

/// The set each `for` condition of a phrase's define puts its slot in,
/// read, by the definition record's full name and the slot
/// (`LibraryReading::slot_sets`), from the one reading of each define
/// (`structure::phrase_readings`). A condition that does not read, or puts
/// its slot inside a set rather than in one, is the define's check to
/// report (`structure::check_phrases`).
fn slot_sets(
    c: &Checking<'_>,
    records: &[Record],
) -> IndexMap<String, IndexMap<String, Node>> {
    let mut out = IndexMap::new();
    for read in c.phrase_readings.values() {
        let sets = read.slot_sets();
        if !sets.is_empty() {
            let r = &records[read.record()];
            out.insert(format!("{}/{}", r.module(), r.name), sets.clone());
        }
    }
    out
}

/// The set each property a record's `let` lines name is of, read, by the
/// record's full name and the property's letter
/// (`LibraryReading::property_domains`).
fn property_domains(
    c: &Checking<'_>,
    records: &[Record],
) -> IndexMap<String, IndexMap<String, Node>> {
    let mut out = IndexMap::new();
    for (i, r) in records.iter().enumerate() {
        let Some(sorts) = c.record_sorts.get(&i) else {
            continue;
        };
        let mut domains = IndexMap::new();
        for h in r.hypotheses.iter().filter(|h| h.kind == Intro::Let) {
            let introduced = Introduction::read(h.body(&r.path));
            let Form::Property { name, domain } = &introduced.form else {
                continue;
            };
            let Ok(part) = introduced.part(domain).formula() else {
                continue; // check_introductions says so
            };
            let Ok(tree) = part.read(c.env.g, sorts) else {
                continue; // check_introductions says so
            };
            domains.insert(name.clone(), tree);
        }
        if !domains.is_empty() {
            out.insert(format!("{}/{}", r.module(), r.name), domains);
        }
    }
    out
}

/// The run's corpus, its records, each written out as the page reads with
/// its file's defines (`written::written_out`), and what the check reports
/// outside every theorem, `outside`.
fn finished(
    corpus: Corpus,
    outside: Report,
    counts: Counts,
    taken: Vec<Taken>,
    library: LibraryReading,
) -> Result<Front, Outcome> {
    let asked = taken.len();
    let mut theorems = IndexMap::new();
    for t in taken {
        theorems.insert(corpus.theorems[t.at].qualified(), t.record);
    }
    // The grammar the checks read with: a grammar is kept for the records it
    // was loaded from (`Grammar::load`), and `prepared_in` loaded it.
    let grammar = Grammar::load(&corpus.records).map_err(|p| {
        let mut report = Report::default();
        report.problems.push(p);
        summary(report, counts_of(&corpus))
    })?;
    let mut checked = CheckedCorpus {
        corpus,
        grammar,
        theorems,
        library,
    };
    let ctx = Context::new(&checked.grammar, &checked.corpus.records);
    let written: Vec<(String, Box<CheckedTheorem>)> = checked
        .corpus
        .theorems
        .iter()
        .filter_map(|thm| {
            let name = thm.qualified();
            let rec = checked.theorems.get(&name)?;
            let made = written::written_out(&checked, &ctx, thm, rec)?;
            Some((name, Box::new(made)))
        })
        .collect();
    for (name, made) in written {
        if let Some(rec) = checked.theorems.get_mut(&name) {
            rec.written = Some(made);
        }
    }
    Ok(Front {
        outside,
        counts,
        asked,
        checked,
    })
}

/// Every theorem as the checker reads it, by its qualified name, and what
/// the checker reports of each (`front`), the pairs asked as the page is.
/// The run's problems outside every theorem are `front`'s to give.
pub fn checked(source: &dyn Source) -> Result<CheckedCorpus, Outcome> {
    checked_where(source, |_| true)
}

/// `checked` on `slots` workers, whatever `PARLEY_THREADS` says, as
/// `run_slots` is `run`.
pub fn checked_slots(
    source: &dyn Source,
    slots: usize,
) -> Result<CheckedCorpus, Outcome> {
    let ask = Ask {
        wanted: &|_| true,
        pairs: PairsAsked::Yes,
        conditions: ConditionsAsked::Yes,
    };
    front_on(slots, source, &ask).map(|f| f.checked)
}

/// The corpus as the checker read it, which the build builds from, and the
/// checker's record of each theorem it was asked for.
pub struct CheckedCorpus {
    pub corpus: Corpus,
    /// The grammar the corpus's records declare, which the checker read with.
    pub grammar: Arc<Grammar>,
    pub theorems: IndexMap<String, CheckedTheorem>,
    /// Every item a citation may name, as the checker read it.
    pub library: LibraryReading,
}

/// Each hypothesis's lines as the record reads them, in order: a `let` the
/// page does not read as a formula, `f : A → B be one-to-one`, as what the
/// checker reads it to assert.
pub fn hypothesis_lines(thm: &Theorem, record: &CheckedTheorem) -> Vec<Node> {
    let mut out = Vec::new();
    for (i, h) in thm.hypotheses.iter().enumerate() {
        let read: Vec<Node> = h
            .body(&thm.path)
            .sentences()
            .iter()
            .filter_map(|s| record.page.get(s).cloned())
            .collect();
        if read.is_empty() {
            out.extend(record.asserted.get(i).cloned().unwrap_or_default());
        } else {
            out.extend(read);
        }
    }
    out
}

/// The header's defines of functions and recursions the statement does not
/// write (`CheckedTheorem::unstated_defines`): the names it writes are those
/// free in its hypotheses and its conclusion, and in each define of the
/// header it writes.
fn unstated_defines(
    thm: &Theorem,
    record: &CheckedTheorem,
    binders: &FxIndexMap<NotationId, Binds>,
) -> BTreeSet<String> {
    let mut written: BTreeSet<String> = hypothesis_lines(thm, record)
        .iter()
        .chain(
            thm.stated()
                .sentences()
                .iter()
                .filter_map(|s| record.page.get(s)),
        )
        .flat_map(|n| matching::free_names(n, binders))
        .collect();
    let header: Vec<&DefineLine> = thm
        .defines
        .iter()
        .filter(|d| d.line < thm.conclusion_line)
        .collect();
    // A define the statement writes, by its name, writes what its own line
    // does; from the last, as a define names those above it.
    for d in header.iter().rev() {
        let Route::Built(parts) = corpus::define_parts(&d.text) else {
            continue;
        };
        // A phrase gives no name: what it means is taken as written.
        let phrase = matches!(parts, DefineParts::Phrase(_));
        if phrase || parts.names().iter().any(|n| written.contains(n)) {
            let line = record.page.entries().filter(|(key, _)| key.line == d.line);
            written.extend(line.flat_map(|(_, n)| matching::free_names(n, binders)));
        }
    }
    header
        .into_iter()
        .filter(|d| match corpus::define_parts(&d.text) {
            Route::Built(parts @ DefineParts::Recursion(_)) => {
                !parts.names().iter().any(|n| written.contains(n))
            }
            Route::Built(DefineParts::One(one)) if !one.params.is_empty() => {
                !written.contains(&one.name)
            }
            _ => false,
        })
        .map(|d| d.label.clone())
        .collect()
}

/// Every define the theorem sees, each with its value, as
/// `citing::finite::finite_names` reads them: those its file writes above
/// it or imports first, as the record holds them written out, since the
/// theorem's own may be made from them, then its own, read from its page.
fn finite_defines<'r>(thm: &Theorem, record: &'r CheckedTheorem) -> Vec<Named<'r>> {
    let outside = record
        .outside
        .iter()
        .map(|(name, d)| crate::citing::finite::Named {
            name: name.clone(),
            value: match d {
                Defined::Term(body) => body,
                Defined::Rule(rule) => &rule.body,
            },
        });
    outside
        .chain(thm.defines.iter().filter_map(|d| define_named(d, record)))
        .collect()
}

/// What a theorem's hypotheses, defines and lines make finite, read from
/// its record's page (`citing::finite::said_finite`). Every define the
/// theorem sees counts, a function's by its body: its own, read from its
/// page, and those its file writes above it or imports, as the record
/// holds them written out (`CheckedTheorem::outside`). A backend that
/// writes the page otherwise, a define of its file written out where
/// applied, reads it again of the page it writes.
/// What any line of the theorem bounds below (`CheckedTheorem::page_bounds`):
/// the statement's bounds, each step's, and those of `requires`, what the
/// requires lines say, each term once at the greatest bound a line gives
/// it. A term that names a define of the header is
/// there as well with the define written out, as the statement is read
/// (`statement_definitions`), `(a + b + c)/2·(…)` beside `s·(…)`.
fn page_bounds(
    record: &CheckedTheorem,
    requires: &SaidBounds,
    ctx: &Context,
) -> SaidBounds {
    let mut out = SaidBounds {
        terms: Vec::new(),
        over_ranges: record.statement_bounds.over_ranges.clone(),
    };
    let all = record
        .statement_bounds
        .terms
        .iter()
        .chain(record.bounds.iter().flat_map(|said| said.terms.iter()))
        .chain(requires.terms.iter());
    for b in all {
        let written_out =
            matching::expand(&b.term, &record.statement_definitions, &ctx.binders);
        let mut ways = vec![b.clone()];
        if written_out.shape() != b.term.shape() {
            let mut out_b = b.clone();
            out_b.term = written_out;
            ways.push(out_b);
        }
        for b in ways {
            match out
                .terms
                .iter_mut()
                .find(|o| o.term.shape() == b.term.shape())
            {
                Some(o) if o.least < b.least => *o = b,
                Some(_) => {}
                None => out.terms.push(b),
            }
        }
    }
    for said in &record.bounds {
        for r in &said.over_ranges {
            if !out.over_ranges.iter().any(|o| o.shape() == r.shape()) {
                out.over_ranges.push(r.clone());
            }
        }
    }
    out
}

/// The sets the lines in scope at each step make finite
/// (`CheckedTheorem::finite_at`), each step's lines read with the letters
/// and bounds the record has there.
pub fn finite_at_lines(
    in_scope: &[Vec<Node>],
    record: &CheckedTheorem,
    ctx: &Context,
) -> Vec<FiniteSets> {
    in_scope
        .iter()
        .zip(&record.introduced)
        .zip(&record.bounds)
        .map(|((lines, letters), said)| {
            let positive = bounds::positive_by(letters, said, ctx);
            finite::finite_sets(lines, &positive)
        })
        .collect()
}

/// What each step's own lines bound below beside the lines in scope
/// (`CheckedTheorem::step_bounds`): its requires lines and the lines its
/// reason cites, as the record's page reads them, with the step's letters
/// and what is in scope.
pub fn step_bounds_of(
    thm: &Theorem,
    record: &CheckedTheorem,
    ctx: &Context,
) -> Vec<SaidBounds> {
    let none = SaidBounds::default();
    let mut out = Vec::new();
    for (i, step) in thm.steps.iter().enumerate() {
        let letters = record.introduced.get(i).cloned().unwrap_or_default();
        let said = record.bounds.get(i).unwrap_or(&none);
        let mut sentences: Vec<Sentence> = step
            .requires
            .iter()
            .flat_map(|r| r.fact.sentences())
            .collect();
        for cited in step.just.cited_once() {
            sentences.extend(line_sentences(thm, &cited));
        }
        let mut lines: Vec<Node> = sentences
            .iter()
            .filter_map(|s| record.page.get(s))
            .cloned()
            .collect();
        // A cited "for all" read at the block's letter (`read_at`), and a
        // membership the step shows beside an equation (`places_shown`),
        // as the step's lines hold them.
        for read in record.read_at.get(i).into_iter().flatten() {
            if let [letter, _, body] = read.said.children() {
                let put = Binding::from([(letter.text(), read.letter.clone())]);
                lines.push(matching::substitute_apart(body, &put, ctx));
            }
        }
        for shown in record.places_shown.get(i).into_iter().flatten() {
            if let record::ShownBy::Beside(beside) = &shown.by {
                if let Some(stated) = &beside.other_stated {
                    if let [_, set] = stated.children() {
                        lines.push(
                            stated.with_children(vec![shown.term.clone(), set.clone()]),
                        );
                    }
                }
            }
        }
        out.push(bounds::said_beside(&lines, &letters, said, ctx));
    }
    out
}

/// The sentences of the line the page cites as `cited`: a step's claim,
/// a hypothesis, or a block's opener; none for any other.
fn line_sentences(thm: &Theorem, cited: &str) -> Sentences {
    if let Some(step) = thm
        .steps
        .iter()
        .find(|s| s.number.number().is_some_and(|n| n.to_string() == cited))
    {
        return step.claim.sentences();
    }
    if let Some(h) = thm
        .hypotheses
        .iter()
        .find(|h| h.label.as_deref() == Some(cited))
    {
        return h.body(&thm.path).sentences();
    }
    thm.steps
        .iter()
        .flat_map(|s| &s.openers)
        .find(|o| o.label == cited)
        .map(|o| o.body(&thm.path).sentences())
        .unwrap_or_default()
}

/// The sets each sentence of each step's claim is written with as finite
/// (`CheckedTheorem::claim_finite`): those the claim's other sentences make
/// finite, and those it vouches for itself, a count at least 1 by the
/// step's letters and the bounds in scope.
pub fn claim_finite_of(
    thm: &Theorem,
    record: &CheckedTheorem,
    ctx: &Context,
) -> Vec<Vec<record::SentenceFinite>> {
    let none = SaidBounds::default();
    let mut out = Vec::new();
    for (i, step) in thm.steps.iter().enumerate() {
        let letters = record.introduced.get(i).cloned().unwrap_or_default();
        let said = record.bounds.get(i).unwrap_or(&none);
        let positive = bounds::positive_by(&letters, said, ctx);
        let sentences: Vec<Option<&Node>> = step
            .claim
            .sentences()
            .iter()
            .map(|s| record.page.get(s))
            .collect();
        let mut each = Vec::new();
        for (at, node) in sentences.iter().enumerate() {
            let others = sentences
                .iter()
                .enumerate()
                .filter(|(k, _)| *k != at)
                .filter_map(|(_, o)| *o);
            each.push(record::SentenceFinite {
                by_others: finite::finite_sets(others, &positive),
                by_itself: finite::finite_sets_vouched(node.iter().copied(), &positive),
            });
        }
        out.push(each);
    }
    out
}

/// For each step's citation, by the step's index, each set the item counts
/// at the citation's values, in its standard spelling, that the page counts
/// written otherwise, with the page's spelling (`Cited::counted_as`): one
/// set to the checker, its bound letter renamed or its order turned,
/// `{x ∈ X : 0 < x}` of `{b ∈ X : b > 0}`. The item counts in what it gives
/// (`Cited::given`) and in its hypotheses at the values; the page in the
/// step's claim and in the lines that supply those hypotheses.
pub fn counted_as_of(
    thm: &Theorem,
    record: &CheckedTheorem,
    ctx: &Context,
) -> Vec<Vec<record::CountedAs>> {
    let none = IndexMap::new();
    let mut out = Vec::new();
    for (step, cited) in thm.steps.iter().zip(&record.cited) {
        let mut each: Vec<record::CountedAs> = Vec::new();
        let Some(cited) = cited else {
            out.push(each);
            continue;
        };
        let supplying = cited.supplied.iter().filter_map(|s| match &s.by {
            record::SuppliedBy::Line(at) | record::SuppliedBy::SaidOnce(at) => {
                Some(&at.written)
            }
            _ => None,
        });
        let claimed: Vec<Node> = step
            .claim
            .sentences()
            .iter()
            .filter_map(|s| record.page.get(s))
            .chain(supplying)
            .flat_map(counted_sets)
            .collect();
        let asked: Vec<Node> = cited
            .supplied
            .iter()
            .map(|s| citing::filled(&s.want, &cited.binding, ctx))
            .collect();
        let given = cited
            .given
            .iter()
            .flatten()
            .chain(&asked)
            .flat_map(counted_sets);
        for item in given {
            if claimed.iter().any(|c| c.spelt_alike(&item))
                || each.iter().any(|e| e.item.spelt_alike(&item))
            {
                continue;
            }
            let page = claimed
                .iter()
                .find(|c| matching::alike(c, &item, ctx, &none, &none));
            if let Some(page) = page {
                each.push(record::CountedAs {
                    item,
                    page: page.clone(),
                });
            }
        }
        out.push(each);
    }
    out
}

/// Each set `formula` counts, |A| of A.
fn counted_sets(formula: &Node) -> Vec<Node> {
    formula
        .walk()
        .into_iter()
        .filter(|c| c.notation() == CARDINALITY)
        .filter_map(|c| c.children().first().cloned())
        .collect()
}

/// What the parts before a part of each formula of each step bound below,
/// by the step's index (`CheckedTheorem::part_bounds`): its claim and
/// requires lines, read with the step's letters and the bounds in scope
/// there.
pub fn part_bounds_of(
    thm: &Theorem,
    record: &CheckedTheorem,
    ctx: &Context,
    grammar: &Grammar,
) -> Vec<PartBounds> {
    let none = SaidBounds::default();
    let mut out = Vec::new();
    for (i, step) in thm.steps.iter().enumerate() {
        let letters = record.introduced.get(i).cloned().unwrap_or_default();
        let said = record.bounds.get(i).unwrap_or(&none);
        // Its claim and requires lines, the lines that open the block it
        // owns, written as the block opens, and the lines it cites, which a
        // backend writes again where it uses them, as `step_bounds` reads.
        let mut sentences = step_formulas(step);
        for opener in &step.openers {
            sentences.extend(opener.body(&thm.path).sentences());
        }
        for cited in step.just.cited_once() {
            sentences.extend(line_sentences(thm, &cited));
        }
        // The requires lines of each let above it, which are read as the
        // step the let would be, standing where this step stands
        // (`citations::lines_read_as_steps`).
        for d in &thm.defines {
            if thm.step_after(d.line).is_some_and(|s| s.line == step.line) {
                sentences.extend(d.requires.iter().flat_map(|r| r.fact.sentences()));
            }
        }
        let mut lines: Vec<Node> = sentences
            .iter()
            .filter_map(|s| record.page.get(s).cloned())
            .collect();
        // A claim of several sentences, joined by "and" as the page joins
        // them, which a backend proves whole where a sentence is itself an
        // "and" (`SYNTAX.md`, a step's sentences).
        let claimed: Vec<Node> = step
            .claim
            .sentences()
            .iter()
            .filter_map(|s| record.page.get(s).cloned())
            .collect();
        if claimed.len() > 1 {
            lines.extend(page::conjoined(grammar, claimed));
        }
        // The lines of the step's reason: its own, its rows' and its requires
        // lines', up to the next step's.
        let rows_end = thm
            .steps
            .get(i + 1)
            .map_or(usize::MAX, |next| next.just.line);
        // Each term of its calculation.
        lines.extend(
            record
                .page
                .entries()
                .filter(|(key, _)| (step.just.line..rows_end).contains(&key.line))
                .map(|(_, node)| node.clone()),
        );
        // What the item the step cites says at the citation's values, and
        // each that a row of its calculation or a requires line cites: its
        // conclusion and each hypothesis a
        // line supplies, as the checker read them there (`Cited::met_trees`,
        // `Supplied::met_trees`).
        let by_lines = record
            .cited_requires
            .iter()
            .filter(|(line, _)| (step.just.line..rows_end).contains(*line))
            .map(|(_, cited)| cited);
        for cited in record.cited.get(i).into_iter().flatten().chain(by_lines) {
            // Each with what it met, whose bound letters may be other than
            // the item's: the page's own formula, and it with each define
            // the meeting read out in it put as what it was read as.
            let met = cited.met_trees.iter().zip(&cited.meetings);
            let supplied = cited.supplied.iter().map(|s| (&s.met_trees, &s.meeting));
            for (trees, meeting) in met.chain(supplied) {
                let Some(trees) = trees else { continue };
                lines.extend([trees.item.clone(), trees.claim.clone()]);
                let read = meeting
                    .as_ref()
                    .and_then(|m| m.with_unfolded(&trees.claim, Tree::Second, ctx));
                lines.extend(read);
            }
            // What each concluded sentence gives at the values, whole
            // (`Cited::given`).
            lines.extend(cited.given.iter().flatten().cloned());
            // A definition's right side read at the citation's values, part
            // by part (`Cited::unfolded`).
            for parts in cited.unfolded.iter().flatten() {
                unfolded_facts(parts, &mut lines);
            }
            // The values it gives the item's letters (`Cited::binding`).
            lines.extend(cited.binding.values().cloned());
        }
        // What it instantiates, at its values, the step's own instantiation
        // and its requires lines' (`CheckedTheorem::instantiated`): what is
        // left of the instance and each condition taken off.
        let own =
            iter::once(step.just.line).chain(step.requires.iter().map(|r| r.line));
        for line in own {
            if let Some(inst) = record.instantiated.get(&line) {
                lines.push(inst.at.written.clone());
                lines.push(inst.met_trees.item.clone());
                lines.extend(inst.conditions.iter().map(|c| c.read.clone()));
            }
        }
        // What it substitutes into, its equation, and what each side put at
        // the recorded places makes (`CheckedTheorem::substituted`, of the
        // step and of each row of its calculation, its sentences and the
        // rows of its `substitute`).
        let substituted = record
            .substituted
            .iter()
            .filter(|(line, _)| (step.just.line..rows_end).contains(*line))
            .map(|(_, s)| s)
            .chain(
                record
                    .substituted_sentences
                    .iter()
                    .filter(|((line, _), _)| *line == step.just.line)
                    .map(|(_, s)| s),
            )
            .chain(
                record
                    .substituted_rows
                    .iter()
                    .filter(|(line, _)| (step.just.line..rows_end).contains(*line))
                    .map(|(_, s)| s),
            );
        for sub in substituted {
            substitution_trees(sub, &mut lines);
        }
        // Each formula its reasons read with identity elements dropped, as
        // recorded and as read without them, which a backend writes where it
        // reads the two as one (`CheckedTheorem::identities_dropped`).
        let read_without = record
            .identities_dropped
            .iter()
            .filter(|(line, _)| (step.just.line..rows_end).contains(*line))
            .flat_map(|(_, reads)| reads);
        for read in read_without {
            lines.push(read.formula.clone());
            lines.extend(read.without());
        }
        // A define of the proof written at this step, the first below it in
        // its block: its line's formulas.
        for d in defines_written_at(thm, record, i) {
            let mut on_line: Vec<(&record::PartKey, &Node)> = record
                .page
                .entries()
                .filter(|(key, _)| key.line == thm.defines[d].line)
                .collect();
            on_line.sort_by(|(a, _), (b, _)| a.text.cmp(&b.text));
            lines.extend(on_line.into_iter().map(|(_, n)| n.clone()));
        }
        // What an `obtain` takes from: the "there is" it reads and each part
        // of it the claim owes (`obtained_from`, `ObtainedPart::owed_written`).
        if let Some(from) = record.obtained_from.get(&step.just.line) {
            lines.push(from.written.clone());
        }
        for part in record
            .obtained_parts
            .get(&step.just.line)
            .into_iter()
            .flatten()
        {
            lines.push(part.owed_written.clone());
        }
        // What the block it stands in owes, which a backend writes where a
        // part of the block closes, at its last step (`Block::owes`).
        for block in record.blocks.iter().filter(|b| b.children.contains(&i)) {
            for owed in &block.owes {
                lines.extend(owed.written.iter().chain(&owed.ends).cloned());
            }
        }
        let mut here = PartBounds::default();
        bounds::parts_bounded(&lines, &letters, said, ctx, &mut here);
        define_arguments_bounded(thm, record, &letters, said, ctx, &mut here);
        out.push(here);
    }
    out
}

/// `part_bounds_of` of every formula of the page no step holds
/// (`CheckedTheorem::statement_part_bounds`): the hypotheses, the
/// conclusion and the defines, read with the header's letters and what the
/// hypotheses bound, in the order they stand.
pub fn statement_part_bounds_of(
    thm: &Theorem,
    record: &CheckedTheorem,
    ctx: &Context,
) -> PartBounds {
    let of_steps: BTreeSet<(usize, String)> = thm
        .steps
        .iter()
        .flat_map(step_formulas)
        .map(|s| (s.line(), s.text().to_string()))
        .collect();
    let mut rest: Vec<(&record::PartKey, &Node)> = record
        .page
        .entries()
        .filter(|(key, _)| !of_steps.contains(&(key.line, key.text.clone())))
        .collect();
    rest.sort_by(|(a, _), (b, _)| (a.line, &a.text).cmp(&(b.line, &b.text)));
    let mut rest: Vec<Node> = rest.into_iter().map(|(_, n)| n.clone()).collect();
    // What a `let` the page does not read as a formula asserts, `let p be a
    // polynomial`, which the statement says as it says any line.
    rest.extend(record.asserted.iter().flatten().cloned());
    // Each as Lean states it, its defines written out (`statement_written`).
    rest.extend(record.statement_written.values().cloned());
    let header = record.introduced.first().cloned().unwrap_or_default();
    let mut out = PartBounds::default();
    bounds::parts_bounded(&rest, &header, &record.statement_bounds, ctx, &mut out);
    define_arguments_bounded(
        thm,
        record,
        &header,
        &record.statement_bounds,
        ctx,
        &mut out,
    );
    out
}

/// Each define's argument read in its domain as a binder's letter is, x of
/// "f(x) = √x, for x ∈ [0, 1]" at least 0, with `letters` and `said`, added
/// to `out`'s binders: a backend writes a function define's equation for
/// every argument of its domain wherever it uses it. The domain is a
/// formula of the define's line, which a backend may also take with the
/// statement's defines written out.
fn define_arguments_bounded(
    thm: &Theorem,
    record: &CheckedTheorem,
    letters: &Introduced,
    said: &SaidBounds,
    ctx: &Context,
    out: &mut PartBounds,
) {
    for d in &thm.defines {
        let Route::Built(DefineParts::One(one)) = corpus::define_parts(&d.text) else {
            continue;
        };
        let on_line: Vec<Node> = record
            .page
            .entries()
            .filter(|(key, _)| key.line == d.line)
            .flat_map(|(_, n)| {
                let written =
                    record.statement_written.get(&ByShape(n.clone())).cloned();
                iter::once(n.clone()).chain(written)
            })
            .collect();
        for param in &one.params {
            let letter = Node::name(Sort::none(), &param.name);
            for domain in &on_line {
                bounds::argument_bounded(&letter, domain, letters, said, ctx, out);
            }
        }
    }
}

/// Each formula of the page, and each assertion a `let` makes, with every
/// name a term define of the statement gives written out as the term it
/// names (`CheckedTheorem::statement_written`), where that changes it.
pub fn statement_written_of(
    record: &CheckedTheorem,
    grammar: &Grammar,
) -> IndexMap<ByShape, Node> {
    let put: Binding = record
        .statement_definitions
        .iter()
        .filter_map(|(name, d)| match d {
            Defined::Term(t) => Some((Symbol::of(name), t.clone())),
            Defined::Rule(_) => None,
        })
        .collect();
    let mut out = IndexMap::new();
    if put.is_empty() {
        return out;
    }
    let binders = grammar.binders();
    let page = record.page.entries().map(|(_, n)| n);
    for node in page.chain(record.asserted.iter().flatten()) {
        let written = written_out(node, &put, &binders);
        if !written.spelt_alike(node) {
            out.insert(ByShape(node.clone()), written);
        }
    }
    out
}

/// `node` with each name `put` gives written out as its term, again while a
/// name is left, once for each name at most: a define's term may name one
/// defined before it, E = {c ∈ O : …} of an O defined above.
fn written_out(
    node: &Node,
    put: &Binding,
    binders: &FxIndexMap<NotationId, Binds>,
) -> Node {
    let named = |n: &Node| {
        matching::free_names(n, binders)
            .iter()
            .any(|name| put.contains_key(&Symbol::of(name)))
    };
    let mut out = node.clone();
    for _ in 0..put.len() {
        if !named(&out) {
            break;
        }
        out = matching::substitute_apart_by(&out, put, binders);
    }
    out
}

/// The defines of the proof, below its conclusion, that stand first above
/// step `i` in its block: written at that step, in its scope.
fn defines_written_at(thm: &Theorem, record: &CheckedTheorem, i: usize) -> Vec<usize> {
    let in_block = |d: usize, j: usize| {
        record.defines.get(d).copied().flatten()
            == record.places.get(j).copied().flatten()
    };
    (0..thm.defines.len())
        .filter(|&d| record.opened_in_proof(thm, &thm.defines[d]))
        .filter(|&d| {
            let first = (0..thm.steps.len())
                .find(|&j| thm.defines[d].line < thm.steps[j].line && in_block(d, j));
            first == Some(i)
        })
        .collect()
}

/// What a substitution writes, added to `out`: what it is put into, its
/// equation, and that with each side of the equation put at the places.
fn substitution_trees(sub: &record::Substituted, out: &mut Vec<Node>) {
    out.push(sub.start.clone());
    out.push(sub.equation.clone());
    for side in sub.equation.children() {
        out.push(matching::put_at_places(&sub.start, &sub.put.places, side));
    }
}

/// Each fact `parts` holds, a witness's membership and its body's parts
/// among them, added to `out`.
fn unfolded_facts(parts: &[record::Unfolded], out: &mut Vec<Node>) {
    for part in parts {
        match part {
            record::Unfolded::Fact { fact, .. } => out.push(fact.clone()),
            record::Unfolded::Witness { member, body, .. } => {
                unfolded_facts(slice::from_ref(member.as_ref()), out);
                unfolded_facts(body, out);
            }
        }
    }
}

/// The sentences of a step's claim and of its requires lines.
fn step_formulas(step: &Step) -> Vec<Sentence> {
    step.claim
        .sentences()
        .into_iter()
        .chain(step.requires.iter().flat_map(|r| r.fact.sentences()))
        .collect()
}

/// What each part of each `join` step's claim says of its own sets
/// (`CheckedTheorem::joined_finite`), a count at least 1 by the step's
/// letters and the bounds in scope, part by part as `joined_claim` holds
/// them.
pub fn joined_finite_of(
    thm: &Theorem,
    record: &CheckedTheorem,
    ctx: &Context,
) -> IndexMap<usize, Vec<FiniteSets>> {
    let none = SaidBounds::default();
    let mut out = IndexMap::new();
    for (i, step) in thm.steps.iter().enumerate() {
        let Some(parts) = record.joined_claim.get(&step.just.line) else {
            continue;
        };
        let letters = record.introduced.get(i).cloned().unwrap_or_default();
        let said = record.bounds.get(i).unwrap_or(&none);
        let positive = bounds::positive_by(&letters, said, ctx);
        let each = parts
            .iter()
            .map(|part| finite::finite_sets_vouched(iter::once(part), &positive))
            .collect();
        out.insert(step.just.line, each);
    }
    out
}

pub fn finite_of(ctx: &Context, thm: &Theorem, record: &CheckedTheorem) -> SaidFinite {
    let defines = finite_defines(thm, record);
    let lines: Vec<&Node> = record.page.entries().map(|(_, node)| node).collect();
    // A count is at least 1 by the letters the statement's header introduces
    // and what its hypotheses bound.
    let header = record.introduced.first().cloned().unwrap_or_default();
    let positive = bounds::positive_by(&header, &record.statement_bounds, ctx);
    finite::said_finite(&hypothesis_lines(thm, record), &defines, &lines, &positive)
}

/// The record's page in the order it is written: by line, and on one line by
/// text. What the first line to say a thing decides is read of the page so,
/// and not in the order its entries are kept, which the spelling of any one
/// of them changes.
fn page_in_order(record: &CheckedTheorem) -> Vec<&Node> {
    let mut entries: Vec<(&record::PartKey, &Node)> = record.page.entries().collect();
    entries.sort_by(|a, b| (a.0.line, &a.0.text).cmp(&(b.0.line, &b.0.text)));
    entries.into_iter().map(|(_, node)| node).collect()
}

/// The number system each set letter of numbers holds, read from the
/// record's page (`citing::number_sets::set_letter_systems`). A backend
/// that writes the page otherwise reads it again of the page it writes, as
/// `finite_of`.
pub fn set_systems_of(record: &CheckedTheorem) -> IndexMap<String, System> {
    let lines = page_in_order(record);
    let mut out = number_sets::set_letter_systems(&lines);
    // A set of numbers no line places among narrower ones, `let A be a set`
    // with 3 ∈ A, holds complex numbers, set.mm's numbers: the page says no
    // narrower system of it.
    for (name, sort) in record.sorts.iter() {
        let of_numbers = matches!(sort.full(), Some(Whole::Set(m))
            if matches!(**m, Whole::Number));
        if of_numbers {
            out.entry(name.to_string()).or_insert(System::C);
        }
    }
    out
}

/// Which of the theorem's sets hold things of one type
/// (`CheckedTheorem::thing_types`): read over its hypotheses first, so that
/// its sets take the type variables in the order they are let, A α and B β
/// of `let A be a set`, `let B be a set`; then over the record's page in
/// the order it is written; then over the values `instantiate` gives the
/// page's own letters, X with A of `instantiate X := A in line 1`.
pub fn thing_types_of(
    thm: &Theorem,
    record: &CheckedTheorem,
    known: &Known,
) -> ThingTypes {
    let hypotheses = hypothesis_lines(thm, record);
    let lines: Vec<&Node> = hypotheses.iter().chain(page_in_order(record)).collect();
    let mut given: Vec<(String, Node)> = Vec::new();
    for step in &thm.steps {
        if !step.just.head.is(Method::Instantiate) {
            continue;
        }
        for (letter, value) in known.seed(&step.just.values, None) {
            given.push((letter.to_string(), value));
        }
    }
    let sets: Vec<String> = written::graph_letters(&thm.hypotheses, &thm.path)
        .map(|g| vec![g.vertices, g.edges])
        .unwrap_or_default();
    ThingTypes::read_given(&sets, &lines, &given, Some(&record.sorts))
}

/// The number system each letter the page's lines put in sets of numbers
/// is in, the widest of them, A of `A ∈ ℝ ∖ ℚ` (`CheckedTheorem::
/// element_systems`), read from the record's page as `set_systems_of`.
pub fn element_systems_of(record: &CheckedTheorem) -> IndexMap<String, System> {
    let lines = page_in_order(record);
    number_sets::element_systems(&lines, &record.set_systems)
}

/// The function letters the page's lines give a type between sets of
/// numbers, with their systems (`CheckedTheorem::function_systems`), read
/// from the record's page as `set_systems_of`.
pub fn function_systems_of(record: &CheckedTheorem) -> IndexMap<String, Between> {
    let lines = page_in_order(record);
    number_sets::function_systems(&lines, &record.set_systems)
}

/// The steps that say which numbers each of the theorem's defines gives
/// (`CheckedTheorem::define_values`), read from the record's page with the
/// letters in scope at each step: a function's type `f : A → S`, its values
/// at every member `for all x ∈ D, f(x) ∈ S`, and of a set `S ⊆ X` or
/// another line `set_letter_systems` reads.
pub fn define_values_of(
    thm: &Theorem,
    record: &CheckedTheorem,
) -> IndexMap<String, Vec<record::ValuesSaid>> {
    let names: Vec<String> = thm
        .defines
        .iter()
        .filter_map(|d| match corpus::define_parts(&d.text) {
            Route::Built(DefineParts::One(def)) => Some(def.name),
            _ => None,
        })
        .collect();
    let letters = number_sets::letters_said(&page_in_order(record));
    let mut out: IndexMap<String, Vec<record::ValuesSaid>> = IndexMap::new();
    for (i, step) in thm.steps.iter().enumerate() {
        let lines: Vec<&Node> = step
            .claim
            .sentences()
            .iter()
            .filter_map(|s| record.page.get(s))
            .collect();
        let system_of = |set: &Node| match citing::set_system(set, &letters) {
            Some(s) => Some(s),
            None if set.is_name() => record.set_systems.get(&*set.text()).copied(),
            None => None,
        };
        let mut said: Vec<(String, System, bool)> = Vec::new();
        for node in lines.iter().flat_map(|l| l.walk()) {
            if let Some((name, system)) = values_said(&node, &system_of) {
                let typed = node.notation() == FUNCTION_TYPE;
                said.push((name, system, typed));
            }
        }
        let sets = number_sets::set_letter_systems(&lines);
        said.extend(sets.into_iter().map(|(name, system)| (name, system, false)));
        for (name, system, typed) in said {
            if !names.contains(&name) {
                continue;
            }
            let entry = out.entry(name).or_default();
            let found = record::ValuesSaid {
                step: i,
                system,
                typed,
            };
            if !entry.contains(&found) {
                entry.push(found);
            }
        }
    }
    out
}

/// The function and numbers a sentence says its values are among: f and S
/// of `f : A → S`, or of `for all x ∈ D, f(x) ∈ S` at its own letter.
fn values_said(
    node: &Node,
    system_of: &dyn Fn(&Node) -> Option<System>,
) -> Option<(String, System)> {
    match (node.notation(), node.children()) {
        (FUNCTION_TYPE, [f, _, to]) if f.is_name() => {
            Some((f.text().to_string(), system_of(to)?))
        }
        (FOR_ALL, [letter, _, body]) => {
            let (MEMBERSHIP, [value, set]) = (body.notation(), body.children()) else {
                return None;
            };
            let (APPLICATION, [f, at]) = (value.notation(), value.children()) else {
                return None;
            };
            if !f.is_name() || !at.is_name() || at.text() != letter.text() {
                return None;
            }
            Some((f.text().to_string(), system_of(set)?))
        }
        _ => None,
    }
}

/// A define, as its name and the term the page reads it to name: a
/// function's, its body; None for a recursion.
fn define_named<'r>(d: &DefineLine, record: &'r CheckedTheorem) -> Option<Named<'r>> {
    let Route::Built(DefineParts::One(def)) = corpus::define_parts(&d.text) else {
        return None;
    };
    // The line's sentence that is the define's body: a function's line
    // holds its domains too, {1, …, N} of `for k ∈ {1, …, N}`. A body by
    // cases names no one set.
    let RuleText::Term(body) = &def.body else {
        return None;
    };
    let value = record
        .page
        .entries()
        .find(|(key, _)| key.line == d.line && key.text == *body)
        .map(|(_, node)| node)?;
    // A function's define names its body for any arguments: where the body
    // is finite whatever they are, so is each application of it.
    Some(crate::citing::finite::Named {
        name: def.name,
        value,
    })
}

/// `checked` of the theorems whose full name `wanted` holds, and of no
/// other: a theorem's record depends on the corpus as read and on nothing
/// another theorem's check did, so each is what `checked` makes of it. A
/// file that does not read or parse is the outcome, as nothing of the
/// corpus can be built without all of it.
pub fn checked_where(
    source: &dyn Source,
    wanted: impl Fn(&str) -> bool + Sync,
) -> Result<CheckedCorpus, Outcome> {
    let wanted = |thm: &Theorem| wanted(&thm.qualified());
    let ask = Ask {
        wanted: &wanted,
        pairs: PairsAsked::Yes,
        conditions: ConditionsAsked::Yes,
    };
    front(source, &ask).map(|f| f.checked)
}

/// How many theorems, steps, items and methods the corpus holds, which a
/// summary ends on.
#[derive(Clone, Copy)]
struct Counts {
    theorems: usize,
    steps: usize,
    items: usize,
    methods: usize,
    /// How many of the theorems were checked, where a name asked for some.
    checked: Option<usize>,
}

fn counts_of(corpus: &Corpus) -> Counts {
    let steps: usize = corpus.theorems.iter().map(|t| t.steps.len()).sum();
    let items = index(&corpus.records, &corpus.theorems).len();
    let methods = corpus
        .records
        .iter()
        .filter(|r| r.kind == RecordKind::Method)
        .count();
    Counts {
        theorems: corpus.theorems.len(),
        steps,
        items,
        methods,
        checked: None,
    }
}

/// Check the corpus under the source's root, after the files `edited` were
/// changed, with only the theorems an edit to them can reach checked
/// (`reached_from`). What is checked of the corpus as a whole is checked,
/// and the counts are the whole corpus's.
///
/// A theorem's problems depend on the corpus as read and on nothing another
/// theorem's check did, so what this reports is what `run` reports less the
/// problems of the theorems it passes over. It is for asking whether an edit
/// is reported, which it answers as `run` does; whether nothing is reported
/// is `run`'s to answer.
pub fn run_edited(source: &dyn Source, edited: &[String]) -> Outcome {
    match read_corpus(source, &FileReads::new()) {
        Ok(read) => edited_run(read, None, edited, Reach::Importers, BuildsRead::Yes),
        Err(out) => out,
    }
}

/// Which theorems a run of an edited corpus checks (`edited_run`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Reach {
    /// Those of the files named, and of every file an edit to them can
    /// reach (`reached_from`).
    Importers,
    /// Those of the files named, and of no other.
    Named,
}

/// Whether a run of an edited corpus also makes what a build reads of it
/// (`edited_run`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum BuildsRead {
    Yes,
    No,
}

/// The readings a clean reading keeps (`Clean`), and the files changed
/// since, whose theorems are read again.
struct Kept<'k> {
    readings: &'k Readings,
    changed: &'k [String],
}

/// `front` of the theorems of `edited` that `reach` says, in one thread,
/// the readings `kept` holds taken as they are: the steps `front` takes for
/// each theorem, so that what it reports is what `front` reports of those
/// theorems. What `front` makes after them for a build, the library's
/// reading and each record written out, reports nothing; it is made where
/// `builds` says, to see that it can be.
fn edited_run(
    read: Read,
    kept: Option<Kept<'_>>,
    edited: &[String],
    reach: Reach,
    builds: BuildsRead,
) -> Outcome {
    let all = |_: &Theorem| true;
    let ask = Ask {
        wanted: &all,
        pairs: PairsAsked::Yes,
        conditions: ConditionsAsked::Yes,
    };
    let Read { corpus, report, .. } = read;
    let checked = {
        let reuse = kept.map(|k| Reuse {
            readings: k.readings,
            moved: reached_from(&corpus.scopes, k.changed),
        });
        prepared_in(
            &corpus,
            report,
            CorpusChecks::Run,
            Sorting::Read(reuse.as_ref()),
            |_, c| {
                let reached = match reach {
                    Reach::Importers => reached_from(c.scopes, edited),
                    Reach::Named => edited.iter().map(String::as_str).collect(),
                };
                let theorems = c.theorems;
                let mut at = (0..theorems.len())
                    .filter(|&i| reached.contains(theorems[i].path.as_str()));
                let taken = taken(c, &ask, || at.next());
                let library = (builds == BuildsRead::Yes)
                    .then(|| library_reading(c, &corpus.records));
                (taken, library)
            },
        )
    };
    let (report, counts, (taken, library)) = match checked {
        Ok(checked) => checked,
        Err(out) => return out,
    };
    let Some(library) = library else {
        let mut report = report;
        for t in taken {
            report.problems.extend(t.record.problems);
        }
        return summary(report, counts);
    };
    match finished(corpus, report, counts, taken, library) {
        Ok(front) => front.said(),
        Err(out) => out,
    }
}

/// The `i`th theorem checked, and where it is checked clean, each pair it
/// writes naming a letter for itself asked whether it does work
/// (`check_pairs_needed`).
/// The checker's record of theorem `i`, which `own` holds the problems of:
/// what the backends build it from (`CheckedTheorem`). `checked` makes it
/// for the build, and `parley check` makes it as well, so that each of its
/// readings runs under a check of the corpus.
fn theorem_record(
    c: &Checking<'_>,
    i: usize,
    items: &Arc<record::ItemReading>,
    own: Report,
) -> CheckedTheorem {
    let thm = &c.theorems[i];
    let mut record = CheckedTheorem::of(thm);
    record.sorts = c.known[i].sorts.clone();
    record.problems = own.problems;
    record.typed = thm
        .steps
        .iter()
        .map(|step| library::typed_in_scope(&c.known[i], step))
        .collect();
    record.said_sums = thm
        .steps
        .iter()
        .map(|step| library::sums_said_once(&c.known[i], step))
        .collect();
    record.introduced = thm
        .steps
        .iter()
        .map(|step| library::introduced(&c.known[i], step))
        .collect();
    record.introduced_at = thm
        .steps
        .iter()
        .map(|step| library::introduced_places(&c.known[i], step))
        .collect();
    record.points_at = thm
        .steps
        .iter()
        .map(|step| library::points_introduced(&c.known[i], step))
        .collect();
    record.cited = thm
        .steps
        .iter()
        .map(|step| citations::cited(step, c.library, &c.known[i]))
        .collect();
    record.cited_requires = citations::requires_cited(thm, c.library, &c.known[i]);
    record.links = formulas::transitivity_links(thm, &c.known[i], c.library);
    record.orders = formulas::order_steps(thm, &c.known[i], c.library);
    record.antisymmetric = formulas::antisymmetries(thm, &c.known[i], c.library);
    record.joined = citations::join_places(thm, c.library, &c.known[i]);
    record.joined_wholes = citations::join_wholes(thm, c.library, &c.known[i]);
    record.joined_claim = citations::join_claim_parts(thm, c.library, &c.known[i]);
    record.exhibited = citations::exhibit_values(thm, c.library, &c.known[i]);
    let obtains = citations::obtained_parts(thm, c.library, &c.known[i]);
    record.obtained_parts = obtains.parts;
    record.obtained_from = obtains.from;
    record.obtained_existence = obtains.existence;
    record.obtained_memberships = obtains.memberships;
    record.instantiated = citations::instantiations(thm, c.library, &c.known[i]);
    record.restated = citations::restatements(thm, c.library, &c.known[i]);
    record.restated_sentences =
        citations::restated_sentences(thm, c.library, &c.known[i]);
    record.define_links = formulas::define_link_meetings(thm, &c.known[i]);
    // How each step citing a recursion takes it, read once for the records
    // that say of it (`recursion_taken`).
    let recursions = formulas::recursions_taken(thm, c.library, &c.known[i]);
    record.define_cases =
        formulas::define_cases(thm, c.library, &c.known[i], &recursions);
    let links = formulas::link_places(thm, c.library, &c.known[i]);
    record.link_places = links.places;
    record.link_facings = links.facings;
    record.define_facings = formulas::define_facings(thm, &c.known[i]);
    record.define_sides =
        formulas::define_sides(thm, c.library, &c.known[i], &recursions);
    record.link_meetings = links.meetings;
    record.substituted = citations::substitutions(thm, c.library, &c.known[i]);
    record.define_cases.extend(citations::substitute_cases(
        thm,
        c.library,
        &c.known[i],
        &record.substituted,
    ));
    record.value_meetings =
        formulas::value_meetings(thm, c.library, &c.known[i], &recursions);
    record.value_meetings.extend(citations::substitute_values(
        thm,
        c.library,
        &c.known[i],
        &record.substituted,
    ));
    record.substituted_rows = citations::row_substitutions(thm, c.library, &c.known[i]);
    record.substituted_sentences =
        citations::sentence_substitutions(thm, &c.known[i], &record.substituted);
    record.asserted = library::let_assertions(&c.known[i]);
    record.opener_asserted = library::opener_assertions(&c.known[i]);
    record.supposed = formulas::suppositions(thm, c.env, &c.known[i]);
    record.contradicted = formulas::contradictions(thm, c.env, &c.known[i]);
    record.cases_from = formulas::cases_splits(thm, &c.known[i]);
    record.ends_met = formulas::ended_meetings(thm, &c.known[i]);
    record.ends_written_out = formulas::ended_written_out(thm, &c.known[i]);
    record.assumed_met = formulas::assumed_meetings(thm, &c.known[i]);
    record.opener_met = formulas::opener_meetings(thm, &c.known[i]);
    record.calculation_ends = formulas::calculation_meetings(thm, &c.known[i]);
    record.calculation_terms = formulas::calculation_terms(thm, &c.known[i]);
    record.substitute_ends = formulas::substitute_row_ends(thm, &c.known[i]);
    record.rows_met = c.known[i].rows_met().clone();
    record.places_shown = thm
        .steps
        .iter()
        .map(|step| formulas::places_at(step, &c.known[i], c.library).shown)
        .collect();
    record.members_shown = formulas::members_shown(thm, &c.known[i], c.library);
    record.inspected = formulas::inspected(thm, &c.known[i], &c.library.targets);
    record.pairs_apart = formulas::pairs_apart(thm, &c.known[i], &c.library.targets);
    record.held_by_lines = formulas::held_by_lines(thm, &c.known[i], c.library);
    record.commuted_by_lines =
        formulas::commuted_by_lines(thm, &c.known[i], &c.library.targets);
    record.rows_commuted =
        formulas::rows_commuted(thm, &c.known[i], &c.library.targets);
    record.cleared = formulas::cleared(thm, &c.known[i], c.library);
    record.conditions =
        formulas::conditions(thm, &c.known[i], &c.library.targets, c.partial);
    let combinations = formulas::combinations(thm, &c.known[i], c.library);
    record.combinations = combinations.made;
    record.one_by_one = combinations.one_by_one;
    record.equal_by_algebra.values = combinations.met;
    record.interval_ends = intervals::interval_ends(thm, &c.known[i]);
    record.rests_on = rests::rests_on(thm, &c.known[i], c.library);
    record.defines_read = formulas::defines_read(thm, &c.known[i]);
    let read_outs = citations::read_outs(
        thm,
        &c.known[i],
        c.scopes,
        &record.cited,
        &record.cited_requires,
    );
    let bound_reads = citations::bound_read_outs(
        thm,
        &c.known[i],
        c.scopes,
        &record.cited,
        &record.cited_requires,
        &record.instantiated,
    );
    let reads = citations::RecordedReads {
        read_outs: &read_outs,
        defines_read: &record.defines_read,
    };
    record.domains_read = citations::domains_read(
        thm,
        c.library,
        &c.known[i],
        c.scopes,
        &reads,
        &bound_reads,
    );
    let put = citations::functions_put(
        thm,
        c.library,
        &c.known[i],
        [&record.substituted, &record.substituted_rows],
    );
    record.functions_put = put.placed;
    for (line, maps) in put.maps {
        record.domains_read.entry(line).or_default().extend(maps);
    }
    record.conclusion_domains =
        citations::conclusion_domains(thm, &c.known[i], c.library, c.scopes);
    record.function_types = citations::function_types(thm, &c.known[i]);
    record.recursion_steps =
        citations::recursion_steps(thm, c.library, &c.known[i], &recursions);
    // A step citing a symbol a define gives by recursion takes a value as a
    // step citing a define by recursion does.
    for (line, read) in
        citations::symbol_steps(thm, c.library, &c.known[i], &record.cited, c.symbols)
    {
        match read {
            citations::SymbolStepRead::Taken(taken) => {
                record.recursion_steps.insert(line, taken.step);
                record.define_sides.insert(line, taken.side);
            }
            citations::SymbolStepRead::Wrong(why) => {
                record.problems.push(Problem::new(&thm.path, line, why));
            }
        }
    }
    record.recursion_calls = formulas::recursion_calls(thm, &c.known[i]);
    record.at_member =
        citations::at_member(thm, c.library, &c.known[i], &record.instantiated);
    let ctx = &c.library.ctx;
    let in_scope: Vec<Vec<Node>> = thm
        .steps
        .iter()
        .map(|step| c.known[i].scope_lines(step))
        .collect();
    record.bounds = in_scope
        .iter()
        .zip(&record.introduced)
        .map(|(lines, letters)| bounds::said_by(lines, letters, ctx))
        .collect();
    let above: Vec<Vec<(String, library::Stated)>> = thm
        .steps
        .iter()
        .map(|step| c.known[i].scope_above(step))
        .collect();
    for (said, lines) in record.bounds.iter_mut().zip(&above) {
        bounds::place(said, lines, &c.known[i]);
    }
    record.finite_at = finite_at_lines(&in_scope, &record, ctx);
    record.read_at = thm
        .steps
        .iter()
        .map(|step| {
            let known = &c.known[i];
            known
                .scope(step)
                .iter()
                .flat_map(|(line, stated)| known.letters_read_at(line, stated))
                .collect()
        })
        .collect();
    record.rests_on.unnamed = rests::unnamed(thm, &c.known[i], &record.introduced_at);
    record.rests_on.sorts = rests::sorts(thm, &c.known[i]);
    // A block whose goals are a defect owes nothing here: the defect is
    // among the record's problems (`check_block_ends`), and the build builds
    // no theorem with one.
    for block in &mut record.blocks {
        let owner = &thm.steps[block.owner];
        let owed = formulas::block_owes(owner, &c.known[i]);
        let written = formulas::block_owes(owner, &c.known[i]).unwrap_or_default();
        let ends = |ends: formulas::Ends| match ends {
            formulas::Ends::Claim(ends) => ends,
            formulas::Ends::Contradiction => Vec::new(),
        };
        let mut written: IndexMap<Option<usize>, Vec<Node>> = written
            .into_iter()
            .map(|o| (o.part, ends(o.ends)))
            .collect();
        block.owes = owed
            .unwrap_or_default()
            .into_iter()
            .map(|o| record::Owed {
                part: o.part,
                written: written.shift_remove(&o.part).unwrap_or_default(),
                ends: ends(o.ends),
                claim: o.claim,
            })
            .collect();
    }
    // After every reading above, as a membership one asks hands back the
    // facts it took with an identity element dropped (`Known::used_bare`).
    let identities = formulas::identities_read(thm, &c.known[i], c.library);
    record.identities_dropped = identities.dropped;
    formulas::cleared_with_drops(&mut record.cleared, identities.divided, &c.known[i]);
    record.page = c.known[i].page_reading();
    let header = record.introduced.first().cloned().unwrap_or_default();
    record.statement_bounds =
        bounds::said_by(&hypothesis_lines(thm, &record), &header, &c.library.ctx);
    // The hypotheses are in scope at the first step, by their labels.
    if let Some(lines) = above.first() {
        bounds::place(&mut record.statement_bounds, lines, &c.known[i]);
    }
    record.unstated_defines =
        unstated_defines(thm, &record, &c.known[i].env.g.binders());
    // What a root said to be real says of the number under it, which no
    // hypothesis writes: bounded in the statement and at every step alike.
    record.statement_roots = bounds::roots_said(
        &hypothesis_lines(thm, &record),
        &header,
        &record.statement_bounds,
        &c.library.ctx,
        c.library.env.g,
    );
    for at_least in &record.statement_roots {
        let bound = bounds::root_bound(at_least);
        record.statement_bounds.terms.push(bound.clone());
        for said in &mut record.bounds {
            said.terms.push(bound.clone());
        }
    }
    record.outside = c.known[i].outside_definitions().clone();
    record.said_finite = finite_of(&c.library.ctx, thm, &record);
    record.shapes = c.known[i].shapes().clone();
    record.equal_by_algebra.sizes = shapes::sizes_met(thm, &c.known[i]);
    record.finite_under = formulas::finite_under(&record.page);
    // A define's name is a finite set at a step where the lines in scope
    // make its value one: U = {S ⊆ X ∖ {a} : |S| = j} after `assume |X| =
    // m + 1`, as the hypotheses make the theorem's own defines finite.
    let finite_at = {
        let defines = finite_defines(thm, &record);
        let mut at = record.finite_at.clone();
        for sets in &mut at {
            finite::finite_defines(sets, &defines);
        }
        at
    };
    record.finite_at = finite_at;
    let in_scope = rests::in_scope(
        thm,
        &c.known[i],
        &record.bounds,
        &record.finite_at,
        &record.said_finite,
    );
    for (unnamed, more) in record.rests_on.unnamed.iter_mut().zip(in_scope) {
        unnamed.extend(more);
    }
    record.claim_finite = claim_finite_of(thm, &record, &c.library.ctx);
    let counted = counted_as_of(thm, &record, &c.library.ctx);
    for (cited, counted) in record.cited.iter_mut().zip(counted) {
        if let Some(cited) = cited {
            cited.counted_as = counted;
        }
    }
    record.joined_finite = joined_finite_of(thm, &record, &c.library.ctx);
    record.part_bounds = part_bounds_of(thm, &record, &c.library.ctx, c.library.env.g);
    record.step_bounds = step_bounds_of(thm, &record, &c.library.ctx);
    // A step's own bounds besides the scope's: its requires lines, each by
    // the record's name for it, and the lines it cites, which are in scope.
    for ((said, lines), step) in
        record.step_bounds.iter_mut().zip(&above).zip(&thm.steps)
    {
        let mut lines = lines.clone();
        lines.extend(step.requires.iter().map(|r| {
            (
                record::requires_label(r.line),
                library::Stated::Written(r.fact.clone()),
            )
        }));
        bounds::place(said, &lines, &c.known[i]);
    }
    record.set_systems = set_systems_of(&record);
    record.thing_types = thing_types_of(thm, &record, &c.known[i]);
    record.element_systems = element_systems_of(&record);
    record.function_systems = function_systems_of(&record);
    record.define_values = define_values_of(thm, &record);
    record.system_names = c.known[i].systems().keys().cloned().collect();
    record.items = Arc::clone(items);
    record.statement_definitions = statement_definitions(thm, c.env, &c.known[i].sorts);
    record.statement_written = statement_written_of(&record, c.env.g);
    record.statement_part_bounds =
        statement_part_bounds_of(thm, &record, &c.library.ctx);
    let requires_said =
        bounds::said_by(&requires_lines(thm, &c.known[i]), &header, &c.library.ctx);
    record.page_bounds = page_bounds(&record, &requires_said, &c.library.ctx);
    record
}

/// What every requires line of the theorem says, a step's, a naming
/// `let`'s or an `assume`'s, each sentence read as written.
fn requires_lines(thm: &Theorem, known: &Known) -> Vec<Node> {
    let steps = thm.steps.iter().flat_map(|s| s.requires.iter());
    let lets = thm.unstepped_requires();
    steps
        .chain(lets)
        .flat_map(|r| r.fact.sentences())
        .filter_map(|s| known.read_as_written(&s))
        .collect()
}

fn check_nth(report: &mut Report, c: &mut Checking<'_>, i: usize) {
    let (theorems, known, clashes) = (c.theorems, c.known, c.clashes);
    check_page(report, c, &theorems[i], &known[i], &clashes[i]);
}

/// Everything checked of a theorem as a page writes it: `check_theorem`,
/// and of one that finds clean, whether each pair naming a letter for
/// itself does work (`check_pairs_needed`). A theorem of the corpus
/// (`check_nth`) and one an edit made (`check_cuts`) are asked the same.
fn check_page(
    report: &mut Report,
    c: &mut Checking<'_>,
    thm: &Theorem,
    k: &Known<'_>,
    clashes: &[infer::Clash],
) {
    let before = report.problems.len();
    check_theorem(report, c, thm, k, clashes);
    if report.problems.len() == before {
        check_pairs_needed(report, c, thm, k);
    }
}

/// The corpus read and prepared once, for checking many edits of it
/// (`Clean::run_edited`).
///
/// What a run reads again is what an edit can change. A file whose bytes
/// are the same is not decoded again, nor a proof file parsed again where it
/// stands where it stood (`read_corpus`). While every record is the same,
/// the records are not read again, and neither is a theorem of a proof file
/// no changed file reaches (`reached_from`): what it reads is its own file
/// and the files it imports, which are the same.
pub struct Clean {
    files: FileReads,
    readings: Readings,
    /// The records the proof files' defines of phrases stand for, as
    /// written out: a proof file changes the records where it changes these.
    phrases: String,
}

/// The records `records` holds that a define of a phrase stands for, written
/// out, so that two readings of the corpus are compared by them.
fn phrase_records_said(records: &[Record]) -> String {
    let made: Vec<&Record> = records.iter().filter(|r| r.phrase.is_some()).collect();
    format!("{made:?}")
}

impl Clean {
    pub fn read(source: &dyn Source) -> Result<Clean, Outcome> {
        let read = read_corpus(source, &FileReads::new())?;
        let phrases = phrase_records_said(&read.corpus.records);
        let grammar = match Grammar::load(&read.corpus.records) {
            Ok(g) => g,
            Err(p) => {
                let mut report = read.report;
                report.problems.push(p);
                return Err(summary(report, counts_of(&read.corpus)));
            }
        };
        let env = Env {
            g: &grammar,
            scopes: &read.corpus.scopes,
        };
        let readings = read_sorts(&read.corpus, env, None);
        Ok(Clean {
            files: read.files,
            readings,
            phrases,
        })
    }

    /// `run_edited` of the corpus under `source`, which says what it does
    /// and what it reports, with the theorems of `edited` checked that
    /// `reach` says.
    pub fn run_edited(
        &self,
        source: &dyn Source,
        edited: &[String],
        reach: Reach,
    ) -> Outcome {
        let read = match read_corpus(source, &self.files) {
            Ok(read) => read,
            Err(out) => return out,
        };
        let changed = self.changed(&read.files);
        // A proof file's define of a phrase stands for records, so an edit
        // to one changes the records although no records file changed.
        let records_alike = changed.iter().all(|path| path.ends_with(".proof"))
            && phrase_records_said(&read.corpus.records) == self.phrases;
        let kept = records_alike.then_some(Kept {
            readings: &self.readings,
            changed: &changed,
        });
        edited_run(read, kept, edited, reach, BuildsRead::No)
    }

    /// The files whose bytes differ from the clean reading's, or which one
    /// of the readings has and the other does not, and the proof files
    /// parsed at another place among the proof files.
    fn changed(&self, files: &FileReads) -> Vec<String> {
        let place = |f: &FileRead| f.proof.as_ref().map(|p| p.at);
        let differ = files.iter().filter(|(path, now)| {
            self.files
                .get(*path)
                .is_none_or(|was| was.raw != now.raw || place(was) != place(now))
        });
        let gone = self.files.keys().filter(|path| !files.contains_key(*path));
        differ.map(|(path, _)| path).chain(gone).cloned().collect()
    }
}

/// The corpus read once, which every theorem's checks are given.
pub struct Checking<'a> {
    theorems: &'a [Arc<Theorem>],
    known: &'a [Known<'a>],
    clashes: &'a [Vec<infer::Clash>],
    env: Env<'a>,
    library: &'a Library<'a>,
    /// Every record: a citation of an item a Parley proof proves rests on
    /// that proof (`structure::check_citation_cycles`).
    records: &'a [Record],
    scopes: &'a [FileScope],
    words: &'a IndexSet<String>,
    /// Each definition's word, and the methods its record says decide it.
    defined: &'a IndexMap<Spelling, formulas::DefinedWord>,
    /// Each operation a notation declares, and whether arithmetic works it out.
    operations: &'a IndexMap<NotationId, bool>,
    /// The same, by whether real arithmetic works it out, constants with
    /// them.
    real_operations: &'a IndexMap<NotationId, bool>,
    /// Each library function, and whether real arithmetic works it out.
    real_functions: &'a IndexMap<String, bool>,
    /// What each partial operation asks of its inputs (`conditions`).
    partial: &'a conditions::Conditions,
    /// Whether those conditions are asked (`Ask::conditions`).
    conditions: ConditionsAsked,
    methods: &'a IndexMap<String, &'a Record>,
    items: &'a IndexMap<String, Item<'a>>,
    statements: &'a IndexMap<String, infer::Reader>,
    /// Each item record's sorts, by its place among the records.
    record_sorts: &'a IndexMap<usize, Sorts>,
    /// How a citation reads each proved theorem's statement.
    cited: &'a IndexMap<String, CitedStatement>,
    /// Every sentence of every item a citation may name, as read
    /// (`Readings::items`).
    item_readings: Arc<record::ItemReading>,
    store: infer::Store,
    /// Each symbol a define gives by recursion, by its notation's name
    /// (`structure::symbol_recursions`).
    symbols: &'a IndexMap<String, record::SymbolRecursion>,
    /// Each phrase define as read once (`structure::phrase_readings`).
    phrase_readings: &'a IndexMap<structure::PhraseKey, structure::PhraseReading>,
}

/// A theorem with nothing in it, which a define a file writes outside its
/// theorems is read in as a let
/// (`Checking::check_file_define_conditions`).
const DEFINE_HOST: &str = "theorem a-define-alone
  then 1 = 1

1.  1 = 1
    arithmetic
";

/// One proof file's text with an edit made, and the theorem in it the edit
/// is inside.
pub struct Cut {
    pub path: String,
    pub text: String,
    pub theorem: String,
}

/// What the checker says of each cut's theorem, the cut file read in place
/// of the file on disk and the rest of the corpus as it stands: the problems
/// it finds in that theorem. The corpus is read once for every cut.
pub fn check_cuts(
    source: &dyn Source,
    cuts: &[Cut],
) -> Result<Vec<Vec<String>>, Outcome> {
    prepared(source, |_, c| {
        cuts.iter().map(|cut| c.check_cut(cut)).collect()
    })
    .map(|(_, _, said)| said)
}

/// The proof files of `scopes` an edit to `edited` can change what is said
/// of: the edited files, and every file importing from one of them, and
/// every file importing from one of those. Where a file edited is not a
/// proof file, a record or a notation, every theorem reads it, and every
/// proof file is reached.
fn reached_from<'a>(scopes: &'a [FileScope], edited: &[String]) -> BTreeSet<&'a str> {
    let every: BTreeSet<&'a str> = scopes.iter().map(|s| s.path.as_str()).collect();
    let mut reached: BTreeSet<&'a str> = BTreeSet::new();
    // A proof file the reader refused has no theorems, and its problem is
    // the reader's, said already; what imports it is reached still. A
    // record reaches every theorem, as what any of them reads may change.
    let mut refused: BTreeSet<&str> = BTreeSet::new();
    for path in edited {
        match every.get(path.as_str()) {
            Some(&proof) => {
                reached.insert(proof);
            }
            None if path.ends_with(".proof") => {
                refused.insert(module_of(path));
            }
            None => return every,
        }
    }
    loop {
        let mut modules: BTreeSet<&str> =
            reached.iter().map(|p| module_of(p)).collect();
        modules.extend(refused.iter().copied());
        let importing: Vec<&'a str> = scopes
            .iter()
            .filter(|s| !reached.contains(s.path.as_str()))
            .filter(|s| {
                let mut from = s
                    .imports
                    .iter()
                    .map(|i| i.module.as_str())
                    .chain(s.items.iter().map(|i| i.module.as_str()))
                    .chain(s.functions.iter().map(|f| f.module.as_str()));
                from.any(|m| modules.contains(m))
            })
            .map(|s| s.path.as_str())
            .collect();
        if importing.is_empty() {
            return reached;
        }
        reached.extend(importing);
    }
}

impl<'a> Checking<'a> {
    /// The problems one cut's theorem has, read from the cut's text. What a
    /// requires line says does not change what the theorem states, so the
    /// rest of the corpus is read as it was.
    fn check_cut(&mut self, cut: &Cut) -> Vec<String> {
        let Some(at) = self.scopes.iter().position(|s| s.path == cut.path) else {
            return vec![format!("{} is not a proof file of the corpus", cut.path)];
        };
        let theorems: Vec<Arc<Theorem>> = match parse_proof(&cut.path, &cut.text, at) {
            Ok((_, found)) => found.into_iter().map(Arc::new).collect(),
            Err(p) => return vec![p.to_string()],
        };
        let Some(thm) = theorems.iter().find(|t| t.name == cut.theorem) else {
            return vec![format!("{} has no theorem {}", cut.path, cut.theorem)];
        };
        let mut said = self.problems_of(thm, Asked::Page);
        // A cut can close a cycle of citations, which no check of one
        // theorem sees. The cycles followed run within one file, so the
        // cut file's theorems are all the check reads.
        let mut cycles = Report::default();
        structure::check_citation_cycles(&mut cycles, &theorems, self.records);
        said.extend(cycles.problems.iter().map(|p| p.to_string()));
        said
    }

    /// The rule of each define a file writes outside its theorems shows the
    /// conditions of the operations it writes, as a let's rule does. A let
    /// is asked in its theorem; a define stands in none, so each is read as
    /// the one let of a theorem of its file standing where it does
    /// (`DEFINE_HOST`).
    fn check_file_define_conditions(&mut self, report: &mut Report) {
        for (at, scope) in self.scopes.iter().enumerate() {
            for d in &scope.defines {
                // A rule that does not read is `check_file_defines`'s to
                // report.
                let Ok(Some(defined)) = sorts::file_define(d, at, self.env) else {
                    continue;
                };
                let mut host = match parse_proof(&scope.path, DEFINE_HOST, at) {
                    Ok((_, mut found)) if found.len() == 1 => found.remove(0),
                    _ => unreachable!("the theorem a define is read in parses"),
                };
                host.line = d.line;
                host.defines = vec![d.clone()];
                for step in &mut host.steps {
                    step.line = d.line + 1;
                }
                let reader = formulas::read_with_citations(
                    &host,
                    self.env,
                    self.statements,
                    &mut self.store,
                );
                let (ctx, targets) = (&self.library.ctx, &self.library.targets);
                let sorts = settled(&reader, &self.store);
                let k = Known::new(&host, self.env, sorts, ctx, targets);
                formulas::check_file_define(
                    report,
                    d,
                    &defined,
                    &k,
                    targets,
                    self.partial,
                );
            }
        }
    }

    /// Whether `thm`, a theorem with a pair taken away from the step at
    /// `step`, is checked clean, each line of that step doing work
    /// (`Asked::Clean`): a pair matching would
    /// find another value for may leave the theorem holding and a line it
    /// cites with nothing to say.
    fn clean(&mut self, thm: &Theorem, step: usize) -> bool {
        self.problems_of(thm, Asked::Clean { step }).is_empty()
    }

    /// What `asked` finds of `thm`, its lines read afresh: a theorem the
    /// corpus does not hold as written, one with a line taken away.
    fn problems_of(&mut self, thm: &Theorem, asked: Asked) -> Vec<String> {
        let reader = formulas::read_with_citations(
            thm,
            self.env,
            self.statements,
            &mut self.store,
        );
        let library = self.library;
        let k = Known::new(
            thm,
            self.env,
            settled(&reader, &self.store),
            &library.ctx,
            &library.targets,
        );
        k.set_rows_met(citations::rows_met(thm, &k, library));
        let mut report = Report::default();
        match asked {
            Asked::Clean { step } => {
                check_holds(&mut report, self, thm, &k, &reader.clashes);
                if report.problems.is_empty() {
                    let asking = Work {
                        c: self,
                        thm,
                        k: &k,
                        clashes: &reader.clashes,
                    };
                    asking.of_step(&mut report, &thm.steps[step]);
                }
            }
            Asked::Page => check_page(&mut report, self, thm, &k, &reader.clashes),
        }
        report.problems.iter().map(|p| p.to_string()).collect()
    }
}

/// What `Checking::problems_of` asks of a theorem read afresh.
#[derive(Clone, Copy)]
enum Asked {
    /// Whether it holds as written (`check_holds`), each line of the step at
    /// `step` doing work.
    Clean { step: usize },
    /// Everything a page is checked for (`check_page`).
    Page,
}

/// What the item each obtain cites says there is, at the step
/// (`citations::obtained_there`).
pub struct ObtainedThere {
    pub path: String,
    /// The line of the obtain's step.
    pub line: usize,
    /// The item's statements, in the page's notation.
    pub said: Route<Vec<String>>,
}

/// What the item each obtain of every theorem cites says there is, where
/// it is an item and not a definition that unfolds.
pub fn obtained_there(source: &dyn Source) -> Result<Vec<ObtainedThere>, Outcome> {
    prepared(source, |_, c| {
        let mut out = Vec::new();
        for (thm, k) in c.theorems.iter().zip(c.known) {
            for step in &thm.steps {
                if let Some(said) = citations::obtained_there(step, c.library, k) {
                    out.push(ObtainedThere {
                        path: thm.path.clone(),
                        line: step.line,
                        said: said.map(|s| s.iter().map(|n| k.print(n)).collect()),
                    });
                }
            }
        }
        out
    })
    .map(|(_, _, said)| said)
}

/// What a citation of an item makes each of its letters
/// (`citations::bound_there`).
pub struct BoundThere {
    pub path: String,
    /// The line of the citing step, or of the row or requires line whose
    /// reason cites the item.
    pub line: usize,
    /// Each letter of the cited theorem, and what it stands for there.
    pub letters: Vec<LetterStands>,
}

/// A letter of a cited theorem and what a citing step makes it.
pub struct LetterStands {
    /// The letter, as the cited theorem names it.
    pub letter: String,
    /// The term it stands for at the citing step, in the page's notation;
    /// None where the match made it a rule, n goes to n·n, which the page
    /// writes only with the set n is in.
    pub stands_for: Option<String>,
}

/// What each citation of an item, in every theorem, makes the cited item's
/// letters.
pub fn bound_there(source: &dyn Source) -> Result<Vec<BoundThere>, Outcome> {
    prepared(source, |_, c| {
        let mut out = Vec::new();
        for (thm, k) in c.theorems.iter().zip(c.known) {
            for step in &thm.steps {
                for bound in citations::bound_there(step, thm, c.library, k) {
                    out.push(BoundThere {
                        path: thm.path.clone(),
                        line: bound.line,
                        letters: bound
                            .binding
                            .iter()
                            .map(|(name, node)| LetterStands {
                                letter: name.to_string(),
                                stands_for: (node.notation() != PROPERTY_OF)
                                    .then(|| k.print(node)),
                            })
                            .collect(),
                    });
                }
            }
        }
        out
    })
    .map(|(_, _, said)| said)
}

/// A step whose claim is a membership the page says once at a step that
/// cites it (`citations::membership_said_once`): written as a requires line
/// of that step, it would say what the step already has.
pub struct SaidOnceThere {
    pub path: String,
    /// The line of the step making the claim.
    pub line: usize,
    /// The line of the step citing it.
    pub at: usize,
}

/// Each step, in every theorem, whose claim is a membership the page says
/// once at a step citing it.
pub fn said_once_there(source: &dyn Source) -> Result<Vec<SaidOnceThere>, Outcome> {
    prepared(source, |_, c| {
        let mut out = Vec::new();
        for (thm, k) in c.theorems.iter().zip(c.known) {
            for citer in &thm.steps {
                for cited in &thm.steps {
                    if !citer.just.refs.contains(&cited.number.to_string()) {
                        continue;
                    }
                    let Some(claim) = k.whole_as_written(&cited.claim) else {
                        continue;
                    };
                    if citations::membership_said_once(&claim, citer, k).is_some() {
                        out.push(SaidOnceThere {
                            path: thm.path.clone(),
                            line: cited.line,
                            at: citer.line,
                        });
                    }
                }
            }
        }
        out
    })
    .map(|(_, _, said)| said)
}

/// A step whose claim writes a partial operation, `1/x` asking `x ≠ 0`,
/// whose condition is shown by a line the step cites or requires
/// (`CheckedTheorem::conditions`): stated as an `assume`, which cites
/// nothing, the claim would ask a condition nothing there shows.
pub struct ConditionedThere {
    pub path: String,
    /// The line of the step making the claim.
    pub line: usize,
}

/// Each step, in every theorem, whose claim's condition rests on a line it
/// cites or requires.
pub fn conditioned_there(
    source: &dyn Source,
) -> Result<Vec<ConditionedThere>, Outcome> {
    prepared(source, |_, c| {
        let mut out = Vec::new();
        for (thm, k) in c.theorems.iter().zip(c.known) {
            let asked = formulas::conditions(thm, k, &c.library.targets, c.partial);
            for step in &thm.steps {
                let Some(shown) = asked.get(&step.just.line) else {
                    continue;
                };
                // The step as an `assume` stands: citing nothing, with no
                // requires line, its conditions shown by what is left.
                let mut bare = step.clone();
                bare.just.refs.clear();
                bare.requires.clear();
                bare.requires_within.clear();
                let alone = Theorem {
                    steps: vec![bare],
                    ..(**thm).clone()
                };
                let shown_bare =
                    formulas::conditions(&alone, k, &c.library.targets, c.partial)
                        .get(&step.just.line)
                        .map_or(0, Vec::len);
                if shown_bare < shown.len() {
                    out.push(ConditionedThere {
                        path: thm.path.clone(),
                        line: step.line,
                    });
                }
            }
        }
        out
    })
    .map(|(_, _, said)| said)
}

/// A step a later step cites and needs: with the citation taken away, the
/// checks find something wrong with the citing step that they do not find
/// with it there, as a requires line does work (`work::check_work`).
pub struct NeededThere {
    pub path: String,
    /// The line of the cited step.
    pub line: usize,
    /// The line of the step citing it.
    pub at: usize,
}

/// Each step, in every theorem, that a step citing it needs, worked out on
/// `workers` workers that share the theorems out (`each_theorem_on`): each
/// step is checked again once for every citation it makes, which is many
/// checks of the corpus over.
pub fn needed_there(
    source: &dyn Source,
    workers: usize,
) -> Result<Vec<NeededThere>, Outcome> {
    let each = each_theorem_on(workers, source, needed_in)?;
    Ok(each.into_iter().flatten().collect())
}

/// Each step of theorem `i` that a step citing it needs (`needed_there`).
fn needed_in(c: &Checking<'_>, i: usize) -> Vec<NeededThere> {
    let thm = &c.theorems[i];
    let (k, clashes) = (&c.known[i], &c.clashes[i]);
    let mut out = Vec::new();
    for citer in &thm.steps {
        let mut found = None;
        for cited in &thm.steps {
            let number = cited.number.to_string();
            if !citer.just.refs.contains(&number) {
                continue;
            }
            let found =
                found.get_or_insert_with(|| found_alone(c, thm, citer, k, clashes));
            let mut lighter = citer.clone();
            lighter.just.refs.retain(|r| *r != number);
            lighter.just.from.retain(|r| *r != number);
            if !found_alone(c, thm, &lighter, k, clashes).within(found) {
                out.push(NeededThere {
                    path: thm.path.clone(),
                    line: cited.line,
                    at: citer.line,
                });
            }
        }
    }
    out
}

/// What `of` gives for each theorem of the corpus under `source`, in the
/// theorems' order, worked out on `workers` workers that share the
/// theorems out as `front`'s do: the sorts read once, and each worker
/// taking the next theorem not yet taken.
fn each_theorem_on<T: Send>(
    workers: usize,
    source: &dyn Source,
    of: impl Fn(&Checking<'_>, usize) -> T + Sync,
) -> Result<Vec<T>, Outcome> {
    let (read, sorted) = read_and_sorted(source)?;
    let corpus = &read.corpus;
    let next = AtomicUsize::new(0);
    let of = &of;
    let sorted = &sorted;
    let next = &next;
    let done = thread::scope(|scope| {
        let running: Vec<_> = (0..workers.max(1))
            .map(|_| {
                scope.spawn(move || {
                    let checks = CorpusChecks::Skipped;
                    let sorting = Sorting::Shared(sorted);
                    prepared_in(corpus, Report::default(), checks, sorting, |_, c| {
                        let mut out = Vec::new();
                        loop {
                            let i = next.fetch_add(1, Ordering::Relaxed);
                            if i >= c.theorems.len() {
                                return out;
                            }
                            out.push(Numbered {
                                at: i,
                                value: of(c, i),
                            });
                            c.known[i].forget();
                        }
                    })
                })
            })
            .collect();
        running
            .into_iter()
            .map(|h| h.join().expect("no worker thread panicked"))
            .collect::<Vec<_>>()
    });
    let mut all = Vec::new();
    for worker in done {
        let (_, _, numbered) = worker?;
        all.extend(numbered);
    }
    all.sort_by_key(|n| n.at);
    Ok(all.into_iter().map(|n| n.value).collect())
}

/// What a worker gave for a theorem, with the theorem's place, so that
/// what every worker gave is put back in the theorems' order.
struct Numbered<T> {
    at: usize,
    value: T,
}

/// Every sentence a step claims or requires, printed from its tree and read
/// again, where the two trees differ: `Grammar::print` is right exactly when
/// this is empty. Each entry is the sentence, what it printed as, and where;
/// with them, how many sentences were read and printed.
pub fn printed_back(source: &dyn Source) -> Result<(usize, Vec<String>), Outcome> {
    prepared(source, |_, c| {
        let mut out = Vec::new();
        let mut read_count = 0;
        for (thm, k) in c.theorems.iter().zip(c.known) {
            for step in &thm.steps {
                let sentences = step
                    .claim
                    .sentences()
                    .into_iter()
                    .chain(step.requires.iter().flat_map(|r| r.fact.sentences()));
                // Read as written, defined names and all, as a reader reads.
                // What does not read is `check_formulas`'s to report.
                let read = |sentence: &Sentence| sentence.read(c.env.g, &k.sorts).ok();
                for sentence in sentences {
                    let text = sentence.text();
                    let Some(node) = read(&sentence) else {
                        continue;
                    };
                    read_count += 1;
                    // What the printer wrote, read back where the sentence
                    // is written, to test the printer.
                    let printed = c.env.g.print(&node);
                    let again =
                        Written::new(&printed, sentence.path(), sentence.line());
                    let again = again.formula().ok();
                    let again = again.as_ref().and_then(read);
                    if !again.as_ref().is_some_and(|a| a.spelt_alike(&node)) {
                        out.push(format!(
                            "{}:{}  {text}  printed as  {printed}",
                            thm.path, step.line
                        ));
                    }
                }
            }
        }
        (read_count, out)
    })
    .map(|(_, _, out)| out)
}

/// The corpus as the checker reads it, and what reading it found wrong.
struct Read {
    corpus: Corpus,
    report: Report,
    /// Whether every file read and parsed, so that `corpus` is all of it:
    /// a file that does not is reported and left out.
    whole: bool,
    /// What each file read gave, by its path.
    files: FileReads,
}

/// What each file a reading of the corpus read gave, by its path, which a
/// later reading is given back for a file whose bytes are the same
/// (`read_corpus`).
type FileReads = IndexMap<String, FileRead>;

/// One record or proof file as read: its bytes, its text, and a proof
/// file's parse.
#[derive(Clone)]
struct FileRead {
    raw: Vec<u8>,
    text: Checked<String>,
    proof: Option<ProofRead>,
}

/// A proof file's parse, and the place among the proof files it was parsed
/// at, which its theorems carry as their scope.
#[derive(Clone)]
struct ProofRead {
    at: ScopeId,
    /// The theorems are those of the corpus read with it (`Corpus::theorems`).
    parsed: Checked<(FileScope, Vec<Arc<Theorem>>)>,
}

/// What the records and theorems of a corpus read as (`read_sorts`): read
/// once, and shared by every worker of `front`.
struct Readings {
    /// The store every reading below holds its sort variables in.
    store: infer::Store,
    /// The reader of each item record and each theorem's statement, by its
    /// qualified name.
    statements: Frozen<String, infer::Reader>,
    /// Each item record's sorts, by its place among the records.
    record_sorts: Frozen<usize, Sorts>,
    /// Each proof file's theorems as read with their citations, in the
    /// order the file writes them.
    theorems: Frozen<String, Vec<TheoremReading>>,
    /// How a citation reads each theorem's statement, by its qualified
    /// name (`cited_statement`).
    cited: Frozen<String, CitedStatement>,
    /// Every sentence of every item a citation may name, read with the
    /// item's sorts (`Library::item_readings`), which every theorem's
    /// record holds.
    items: Arc<record::ItemReading>,
}

/// One theorem as read with its citations: the sorts it settled, and what
/// did not fit.
struct TheoremReading {
    sorts: Sorts,
    clashes: Vec<infer::Clash>,
}

impl Readings {
    /// The reading of `thm`, the `nth` its file writes, which `read_sorts`
    /// makes of every theorem of the corpus it reads.
    fn theorem(&self, thm: &Theorem, nth: usize) -> &TheoremReading {
        &self.theorems[&thm.path][nth]
    }
}

/// The readings a run of an edited corpus takes as they were: every
/// record's, and those of the theorems of each proof file not in `moved`.
struct Reuse<'k> {
    readings: &'k Readings,
    moved: BTreeSet<&'k str>,
}

impl Reuse<'_> {
    /// The reading kept of the theorem `thm`, the `nth` its file writes.
    fn theorem(&self, thm: &Theorem, nth: usize) -> Option<&TheoremReading> {
        if self.moved.contains(thm.path.as_str()) {
            return None;
        }
        self.readings.theorems.get(&thm.path)?.get(nth)
    }

    /// The reader kept of the statement of `thm`.
    fn statement(&self, thm: &Theorem) -> Option<&infer::Reader> {
        if self.moved.contains(thm.path.as_str()) {
            return None;
        }
        self.readings.statements.get(&thm.qualified())
    }

    /// How a citation read the statement of `thm`, as kept.
    fn cited(&self, thm: &Theorem) -> Option<&CitedStatement> {
        if self.moved.contains(thm.path.as_str()) {
            return None;
        }
        self.readings.cited.get(&thm.qualified())
    }
}

/// The sorts of every record and theorem of `corpus`, each read in the
/// order that lets it be read, and what `reuse` kept taken as it is.
///
/// Each item's own lines are read first: what they say its names are, and
/// what its statement says to a step citing it. Records are told apart by
/// where they stand, as two may share a name (`check_database` reports
/// that). One store holds every kind, since a citation copies the kinds of
/// what it cites into the reading of the proof citing it. Then each
/// theorem's statement, then each theorem's lines, after every statement
/// they may cite.
fn read_sorts(corpus: &Corpus, env: Env<'_>, reuse: Option<&Reuse>) -> Readings {
    let Corpus {
        records, theorems, ..
    } = corpus;
    let mut store =
        reuse.map_or_else(infer::Store::default, |k| k.readings.store.clone());
    let mut statements: IndexMap<String, infer::Reader> = IndexMap::new();
    let mut record_sorts: IndexMap<usize, Sorts> = IndexMap::new();
    for (i, r) in records.iter().enumerate().filter(|(_, r)| r.kind.is_item()) {
        let (reader, sorts) = match reuse {
            Some(k) => (
                k.readings.statements[&r.qualified()].clone(),
                k.readings.record_sorts[&i].clone(),
            ),
            None => {
                let reader = infer::read_record(r, env, &mut store);
                let sorts = settled(&reader, &store);
                (reader, sorts)
            }
        };
        record_sorts.insert(i, sorts);
        statements.insert(r.qualified(), reader);
    }
    for thm in theorems {
        let reader = match reuse.and_then(|k| k.statement(thm)) {
            Some(kept) => kept.clone(),
            None => infer::read_statement(thm, env, &mut store),
        };
        statements.insert(thm.qualified(), reader);
    }
    let mut read: IndexMap<String, Vec<TheoremReading>> = IndexMap::new();
    for thm in theorems {
        let in_file = read.entry(thm.path.clone()).or_default();
        let reading = match reuse.and_then(|k| k.theorem(thm, in_file.len())) {
            Some(kept) => TheoremReading {
                sorts: kept.sorts.clone(),
                clashes: kept.clashes.clone(),
            },
            None => {
                let reader =
                    formulas::read_with_citations(thm, env, &statements, &mut store);
                TheoremReading {
                    sorts: settled(&reader, &store),
                    clashes: reader.clashes,
                }
            }
        };
        in_file.push(reading);
    }
    // A theorem is cited by its statement, which is all a proof citing it
    // sees, read once for the checker and the build (`cited_statement`).
    let cited: IndexMap<String, CitedStatement> = theorems
        .iter()
        .map(|thm| {
            let statement = match reuse.and_then(|k| k.cited(thm)) {
                Some(kept) => kept.clone(),
                None => cited_statement(thm, env),
            };
            (thm.qualified(), statement)
        })
        .collect();
    let proved = proved_with(theorems, &cited);
    let library = Library::new(records, Cow::Borrowed(&record_sorts), proved, env);
    let items = Arc::new(library.item_readings());
    Readings {
        store,
        statements: statements.into(),
        record_sorts: record_sorts.into(),
        theorems: read.into(),
        cited: cited.into(),
        items,
    }
}

/// Each theorem of `theorems` as the library holds it, by its qualified
/// name: read as a citation reads it, with the sorts `cited` holds.
fn proved_with<'a>(
    theorems: &'a [Arc<Theorem>],
    cited: &'a IndexMap<String, CitedStatement>,
) -> IndexMap<String, Proved<'a>> {
    theorems
        .iter()
        .map(|thm| {
            let at = Proved {
                thm,
                sorts: Cow::Borrowed(&cited[&thm.qualified()].sorts),
            };
            (thm.qualified(), at)
        })
        .collect()
}

/// Read every record file and proof file under the source's root, and link
/// each file's imports of library functions and definitions; or the
/// outcome where there is no corpus to read.
///
/// A file whose bytes are those `kept` holds for it is not decoded again,
/// and a proof file is not parsed again where it also stands where it
/// stood: what reading it gave is what reading it again would give.
fn read_corpus(source: &dyn Source, kept: &FileReads) -> Result<Read, Outcome> {
    let mut report = Report::default();
    let db_files = record_files(source);
    let proofs = proof_files(source);
    if db_files.is_empty() || proofs.is_empty() {
        return Err(Outcome {
            printed: String::new(),
            complained: format!("no corpus under {}\n", source.root().display()),
            status: 2,
        });
    }

    let mut whole = true;
    let mut files = FileReads::new();
    for rel in db_files.iter().chain(proofs.iter()) {
        let raw = match source.read(rel) {
            Ok(raw) => raw,
            Err(e) => {
                report.say(rel, 1, format!("cannot be read: {e}"));
                whole = false;
                continue;
            }
        };
        let text = match kept_alike(kept, rel, &raw) {
            Some(was) => was.text.clone(),
            None => check_encoding(rel, &raw),
        };
        if let Err(p) = &text {
            report.problems.push(p.clone());
            whole = false;
        }
        files.insert(
            rel.clone(),
            FileRead {
                raw,
                text,
                proof: None,
            },
        );
    }

    let mut records: Vec<Record> = Vec::new();
    for rel in &db_files {
        let Some(Ok(text)) = files.get(rel).map(|f| &f.text) else {
            continue;
        };
        match parse_database(rel, text) {
            Ok(found) => records.extend(found),
            Err(p) => {
                report.problems.push(p);
                whole = false;
            }
        }
    }
    // Whether every file was read up to here, the records files among them.
    let records_whole = whole;

    let mut allowed: IndexSet<char> = IndexSet::new();
    for r in records.iter().filter(|r| r.kind == RecordKind::Notation) {
        for value in r.fields.values() {
            allowed.extend(value.chars());
        }
        // A pattern writing a raised numeral takes every raised digit, and
        // the raised letters, signs and brackets an exponent may be written
        // with (`GRAMMAR.md`, Tokens).
        if r.field("pattern").is_some_and(|p| p.contains(RAISED_HOLE)) {
            allowed.extend(RAISED);
            allowed.extend(RAISED_OTHERS.iter().map(|(raised, _)| *raised));
        }
    }
    allowed.extend(IDENTIFIER_CHARACTERS.chars());
    // The mark of a symbol a define gives, `f†`, is written by the notation
    // record made from the define (`corpus::phrases`), as the database's
    // are by theirs.
    for rel in &proofs {
        if let Some(Ok(text)) = files.get(rel).map(|read| &read.text) {
            allowed.extend(defined_marks(text));
        }
    }

    let mut theorems: Vec<Arc<Theorem>> = Vec::new();
    let mut scopes: Vec<FileScope> = Vec::new();
    for rel in &proofs {
        let Some(read) = files.get_mut(rel) else {
            continue;
        };
        let Ok(text) = &read.text else { continue };
        database::check_characters(&mut report, rel, text, &allowed);
        let at = scopes.len();
        let parsed =
            match kept_alike(kept, rel, &read.raw).and_then(|f| f.proof.as_ref()) {
                Some(was) if was.at == at => was.parsed.clone(),
                _ => parse_proof(rel, text, at).map(|(scope, found)| {
                    (scope, found.into_iter().map(Arc::new).collect())
                }),
            };
        match &parsed {
            Ok((scope, found)) => {
                scopes.push(scope.clone());
                theorems.extend(found.iter().cloned());
            }
            Err(p) => {
                report.problems.push(p.clone());
                whole = false;
            }
        }
        read.proof = Some(ProofRead { at, parsed });
    }
    // A define of a phrase stands for a notation and a definition record,
    // made here so that everything read after reads it as it reads theirs.
    // They are made on the database, and not where a records file did not
    // read: the phrase would then read where nothing around it does.
    if records_whole {
        phrases::add_phrase_records(&mut records, &scopes);
        sorts::settle_phrases(&mut records, &scopes);
    }
    for (path, no, message) in link_functions(&records, &mut scopes)
        .into_iter()
        .chain(link_definitions(&theorems, &mut scopes))
    {
        report.say(&path, no, message);
    }
    proof::read_visible(&mut scopes);
    Ok(Read {
        corpus: Corpus {
            records,
            theorems,
            scopes,
        },
        report,
        whole,
        files,
    })
}

/// What `kept` holds of the file `rel`, where its bytes were `raw`.
fn kept_alike<'k>(kept: &'k FileReads, rel: &str, raw: &[u8]) -> Option<&'k FileRead> {
    kept.get(rel).filter(|f| f.raw == raw)
}

/// Read the corpus, check what is checked of the corpus as a whole, and give
/// what was read to `then`; or the outcome where nothing can be read.
#[allow(clippy::type_complexity)]
fn prepared<T>(
    source: &dyn Source,
    then: impl FnOnce(&mut Report, &mut Checking<'_>) -> T,
) -> Result<(Report, Counts, T), Outcome> {
    let read = read_corpus(source, &FileReads::new())?;
    prepared_in(
        &read.corpus,
        read.report,
        CorpusChecks::Run,
        Sorting::Read(None),
        then,
    )
}

/// Whether a preparation of the corpus (`prepared_in`) also checks it as a
/// whole: its records, imports, citation cycles, names and defines. What
/// those checks find goes only to the report, so a preparation whose report
/// is not said, as every worker of `front` but the first, leaves them out.
#[derive(Clone, Copy, PartialEq, Eq)]
enum CorpusChecks {
    Run,
    Skipped,
}

/// Where a preparation of the corpus (`prepared_in`) takes the sorts of its
/// records and theorems from.
#[derive(Clone, Copy)]
enum Sorting<'k> {
    /// Read in the preparation (`read_sorts`), what `Reuse` kept for the
    /// files not edited taken as it is.
    Read(Option<&'k Reuse<'k>>),
    /// Read once already (`front`), and shared by every preparation given
    /// it, whose grammar starts from the sentences the reading parsed.
    Shared(&'k Sorted),
}

/// The corpus's sorts as one thread read them (`sorts_of`), and every
/// sentence it parsed to read them.
struct Sorted {
    readings: Readings,
    parsed: Parsed,
}

/// `prepared` of a corpus already read, with what reading it found.
#[allow(clippy::type_complexity)]
fn prepared_in<T>(
    corpus: &Corpus,
    mut report: Report,
    checks: CorpusChecks,
    sorting: Sorting<'_>,
    then: impl FnOnce(&mut Report, &mut Checking<'_>) -> T,
) -> Result<(Report, Counts, T), Outcome> {
    let run = checks == CorpusChecks::Run;
    let Corpus {
        records,
        theorems,
        scopes,
    } = corpus;
    let mut methods: IndexMap<String, usize> = IndexMap::new();
    // A method written in words, `both directions`, names its record with
    // a hyphen between them, as every record's name is one word.
    for (i, r) in records.iter().enumerate() {
        if r.kind == RecordKind::Method {
            methods.insert(r.name.replace('-', " "), i);
        }
    }
    let words = structure::declared_words(records);
    let items = index(records, theorems);
    if run {
        check_read(&mut report, corpus, &items);
    }

    let counts = counts_of(corpus);

    // Nothing is read without the grammar, so a notation it cannot be built
    // from ends the run here.
    let grammar = match Grammar::load(records) {
        Ok(g) => g,
        Err(p) => {
            report.problems.push(p);
            return Err(summary(report, counts));
        }
    };
    if let Sorting::Shared(sorted) = sorting {
        grammar.seed(&sorted.parsed);
    }
    let env = Env {
        g: &grammar,
        scopes,
    };
    if run {
        check_written(&mut report, corpus, env);
    }
    // A library function's name of several letters reads as one, as a word
    // does, so two names run together into it are caught as into a word.
    let mut words = words;
    words.extend(
        grammar
            .functions
            .keys()
            .filter(|n| n.chars().count() > 1)
            .cloned(),
    );
    let read_here;
    let readings = match sorting {
        Sorting::Read(reuse) => {
            read_here = read_sorts(corpus, env, reuse);
            &read_here
        }
        Sorting::Shared(sorted) => &sorted.readings,
    };
    let record_sorts = &readings.record_sorts;
    // Each phrase define read once, for its check and for what the library
    // reads of it.
    let phrase_readings = structure::phrase_readings(records, record_sorts, env);
    if run {
        structure::check_phrases(
            &mut report,
            records,
            env,
            record_sorts,
            &phrase_readings,
        );
        check_records(&mut report, records, env, record_sorts, &phrase_readings);
    }
    let defined = formulas::defined_words(&mut report, records, env, record_sorts);
    let operations = formulas::operations(records);
    let real_operations = formulas::real_operations(records);
    let real_functions = formulas::real_functions(records);
    let (partial, unread) = conditions::read(records, env.g);
    report.problems.extend(unread);

    let cited = &readings.cited;
    let proved = proved_with(theorems, cited);
    let library = Library::new(records, Cow::Borrowed(record_sorts), proved, env);
    let (ctx, targets) = (&library.ctx, &library.targets);
    if run {
        angles::check_record_angles(&mut report, records, env, record_sorts, ctx);
        shapes::check_record_sizes(
            &mut report,
            records,
            env,
            record_sorts,
            targets,
            &partial,
        );
    }
    let mut known: Vec<Known> = Vec::new();
    let mut clashes: Vec<Vec<infer::Clash>> = Vec::new();
    let mut nth_in_file: IndexMap<&str, usize> = IndexMap::new();
    for thm in theorems {
        let nth = nth_in_file.entry(thm.path.as_str()).or_default();
        let reading = readings.theorem(thm, *nth);
        *nth += 1;
        let k = Known::new(thm, env, reading.sorts.clone(), ctx, targets);
        k.set_rows_met(citations::rows_met(thm, &k, &library));
        known.push(k);
        clashes.push(reading.clashes.clone());
    }
    if run {
        check_proofs_state_records(&mut report, records, &library);
        formulas::check_item_clashes(&mut report, &readings.statements, &items);
    }
    let methods: IndexMap<String, &Record> = methods
        .iter()
        .map(|(name, &i)| (name.clone(), &records[i]))
        .collect();
    let symbols = structure::symbol_recursions(records, &phrase_readings, env);
    let mut checking = Checking {
        theorems,
        known: &known,
        clashes: &clashes,
        env,
        library: &library,
        records,
        scopes,
        words: &words,
        defined: &defined,
        operations: &operations,
        real_operations: &real_operations,
        real_functions: &real_functions,
        partial: &partial,
        conditions: ConditionsAsked::Yes,
        methods: &methods,
        items: &items,
        statements: &readings.statements,
        record_sorts,
        cited,
        item_readings: Arc::clone(&readings.items),
        store: readings.store.clone(),
        symbols: &symbols,
        phrase_readings: &phrase_readings,
    };
    if run {
        checking.check_file_define_conditions(&mut report);
    }
    let out = then(&mut report, &mut checking);
    Ok((report, counts, out))
}

/// The corpus as read checked as a whole, before any formula is: its
/// records, every theorem named once and every proof a record names, and
/// each file's imports, forbids and citations.
fn check_read(report: &mut Report, corpus: &Corpus, items: &IndexMap<String, Item>) {
    let Corpus {
        records,
        theorems,
        scopes,
    } = corpus;
    database::check_database(report, records);
    database::check_notation(report, records);
    let mut seen: IndexMap<String, usize> = IndexMap::new();
    for thm in theorems {
        let name = thm.qualified();
        if let Some(at) = seen.get(&name) {
            report.say(
                &thm.path,
                thm.line,
                format!("{} {} is already proved at line {at}", thm.called, thm.name),
            );
        }
        seen.entry(name).or_insert(thm.line);
    }
    check_proofs_named(report, records, theorems);
    // The library files a proof may import: those whose items it may cite.
    let library: IndexSet<String> = records
        .iter()
        .filter(|r| r.kind.is_item())
        .map(|r| r.module().to_string())
        .collect();
    structure::check_imports(report, theorems, scopes, items, &library);
    structure::check_forbids(report, theorems, scopes, items);
    structure::check_citation_cycles(report, theorems, records);
}

/// What each file writes checked against what it may write, once the
/// grammar is built: the functions, phrases and defines it names.
fn check_written(report: &mut Report, corpus: &Corpus, env: Env<'_>) {
    let Corpus {
        records,
        theorems,
        scopes,
    } = corpus;
    structure::check_function_names(report, theorems, scopes, &env.g.functions);
    // Which names a file writes is read off its formulas' tokens, which the
    // grammar lexes.
    let files_tokens = structure::files_tokens(theorems, scopes, env.g);
    structure::check_definitions(report, theorems, scopes, &files_tokens);
    structure::check_phrase_imports(report, theorems, scopes, records, &files_tokens);
    structure::check_file_defines(report, env);
    structure::check_function_imports(report, scopes, &files_tokens);
    database::check_functions(report, env.g);
}

/// The records checked once each item's statement is read: their ranges,
/// statements, sorts and symbols.
fn check_records(
    report: &mut Report,
    records: &[Record],
    env: Env<'_>,
    record_sorts: &IndexMap<usize, Sorts>,
    phrase_readings: &IndexMap<structure::PhraseKey, structure::PhraseReading>,
) {
    for (i, r) in records
        .iter()
        .enumerate()
        .filter(|(_, r)| !r.ranges.is_empty())
    {
        let lets: Vec<Written> = r
            .hypotheses
            .iter()
            .filter(|h| h.kind == Intro::Let)
            .map(|h| h.body(&r.path))
            .collect();
        let parts = sorts::record_formulas(r);
        // A phrase define's range of a letter no quantifier of its meaning
        // binds binds it, and no quantifier leans on it, as the define's
        // reading found (`PhraseReading::range_bound`). A record no phrase
        // define makes states no meaning, and its ranges bind nothing.
        let binding: &[Symbol] = phrase_readings
            .values()
            .find(|p| p.record() == i)
            .map_or(&[], |p| p.range_bound());
        let ranges: Vec<Range> = r
            .ranges
            .iter()
            .map(|range| Range {
                names: range
                    .names
                    .iter()
                    .filter(|n| !binding.contains(&Symbol::of(n)))
                    .cloned()
                    .collect(),
                ..range.clone()
            })
            .filter(|range| !range.names.is_empty())
            .collect();
        structure::check_ranges(
            report,
            &r.path,
            &ranges,
            &lets,
            &sorts::written_tokens(&parts, env.g),
            env,
            &record_sorts[&i],
        );
    }
    database::check_statements(report, records, env, record_sorts);
    database::check_unsorted(report, records, env, record_sorts);
    database::check_symbols(report, records);
}

/// A theorem of the standard library proved in Parley is stated by its
/// record, the library's statement of it, which names the proof in a proof
/// field (`Provided::Proof`). So each such theorem is named by a record,
/// and each proof a record names is one the corpus proves. A theorem or a
/// lemma and its proof are headed alike, `mundane` included, so neither
/// says the item is what the other says it is not.
fn check_proofs_named(
    report: &mut Report,
    records: &[Record],
    theorems: &[Arc<Theorem>],
) {
    let proved: IndexMap<String, &Theorem> =
        theorems.iter().map(|t| (t.qualified(), &**t)).collect();
    let mut named: IndexSet<&str> = IndexSet::new();
    for r in records.iter().filter(|r| r.kind.is_item()) {
        for proof in r.parley_proofs() {
            named.insert(proof);
            let Some(thm) = proved.get(proof) else {
                report.say(
                    &r.path,
                    r.line,
                    format!(
                        "{} {} is proved by {proof}, which no proof of the standard library proves",
                        r.header(),
                        r.name
                    ),
                );
                continue;
            };
            let headed = Item::Theorem(thm).header();
            if Called::of(r.kind).is_some() && headed != r.header() {
                report.say(
                    &r.path,
                    r.line,
                    format!(
                        "{} {} is proved by {proof}, which is headed `{headed}`: a record and its proof say the same words before the name",
                        r.header(),
                        r.name
                    ),
                );
            }
        }
    }
    for thm in theorems {
        let name = thm.qualified();
        if corpus::in_stdlib(&name) && !named.contains(name.as_str()) {
            report.say(
                &thm.path,
                thm.line,
                format!(
                    "{} {} proves a library item, and no record names it: its record says `metamath-proof {name}` or `lean-proof {name}`",
                    thm.called, thm.name
                ),
            );
        }
    }
}

/// A record proved by a Parley proof states what the proof proves: the
/// same facts asked and the same sentences concluded, as a citation reads
/// each (`Library::statement_differs`).
fn check_proofs_state_records(
    report: &mut Report,
    records: &[Record],
    library: &Library<'_>,
) {
    for r in records.iter().filter(|r| r.kind.is_item()) {
        for proof in r.parley_proofs() {
            if let Some(why) = library.statement_differs(&r.qualified(), proof) {
                report.say(
                    &r.path,
                    r.line,
                    format!(
                        "{} {} does not state what {proof} proves: {why}",
                        r.header(),
                        r.name
                    ),
                );
            }
        }
    }
}

/// What one theorem is checked for, given the corpus read once, but for
/// the pairs a page gives letters for themselves (`check_page`): a
/// theorem the tools write for themselves is asked this alone.
fn check_theorem(
    report: &mut Report,
    c: &Checking<'_>,
    thm: &Theorem,
    k: &Known<'_>,
    clashes: &[infer::Clash],
) {
    check_holds(report, c, thm, k, clashes);
    work::check_work(report, c, thm, k, clashes);
    check_let_requires(report, c, thm, k, clashes);
    check_assumed_requires(report, c, thm, k, clashes);
}

/// A let's requires lines are checked as a step's are (`GRAMMAR.md`, a
/// naming let with a kind): its reason is read as the step it would be,
/// with them under it, and the checks a step's justification and its
/// requires lines answer to run on that one step.
/// What the checks find at a requires line is said there; what they find of
/// the reason is `citations::check_kinds`'s to say, and of a line whose
/// reason is a method, `check_reasons_as_steps`'s. A line the reason names
/// for nothing is said here (`Work::of_let`).
fn check_let_requires(
    report: &mut Report,
    c: &Checking<'_>,
    thm: &Theorem,
    k: &Known<'_>,
    clashes: &[infer::Clash],
) {
    for d in &thm.defines {
        let asked = !d.requires.is_empty() || d.reason.is_some();
        let Some(after) = thm.step_after(d.line).filter(|_| asked) else {
            continue;
        };
        // A let with a kind is its reason read as a step; any other, the
        // step it would be (`DefineLine::as_step`).
        let as_step = match (&d.reason, d.kinded(&thm.path, &k.env.g.members)) {
            (Some(reason), Ok(Some(kinded))) => {
                let Ok(by) = &reason.by else {
                    continue;
                };
                Step {
                    requires: d.requires.clone(),
                    reason_of: Some(ReadAs::Let(d.label.clone())),
                    ..reason_as_step(after, &kinded.shown, by)
                }
            }
            (None, _) => match d.as_step(after, &thm.names) {
                Some(step) => step,
                None => continue,
            },
            _ => continue,
        };
        // The requires lines are the step's here, and no let carries any.
        let defines = thm
            .defines
            .iter()
            .map(|other| DefineLine {
                requires: Vec::new(),
                ..other.clone()
            })
            .collect();
        let alone = Theorem {
            steps: vec![as_step],
            defines,
            ..thm.clone()
        };
        // The checks a justification answers to, as a chain line's reason
        // is checked (`check_link_reasons`); those a step's requires lines
        // answer to, each a reason of its own.
        let mut seen = Report::default();
        link_passes(&mut seen, c, &alone, k);
        requires_passes(&mut seen, c, &alone, k);
        let at: BTreeSet<usize> = d.requires.iter().map(|r| r.line).collect();
        seen.problems
            .retain(|p| p.path == thm.path && at.contains(&p.line.line));
        // Whether each line does work, the let's reason read as
        // `citations::check_kinds` reads it, the last requires line of the
        // step below.
        if seen.problems.is_empty() {
            let asking = Work {
                c,
                thm: &alone,
                k,
                clashes,
            };
            let as_step = &alone.steps[0];
            asking.requires_alone(&mut seen, as_step);
            for req in &as_step.requires {
                asking.of_requires(&mut seen, as_step, req);
            }
            if let (Some(reason), Ok(Some(kinded))) =
                (&d.reason, d.kinded(&thm.path, &k.env.g.members))
            {
                let under = reason.under(d, after, kinded.shown.fact.clone());
                let asking = Work { c, thm, k, clashes };
                asking.of_let(&mut seen, d, &under);
            }
        }
        report.problems.append(&mut seen.problems);
    }
}

/// The requires lines under the statement's `assume` lines, each checked as
/// a step's is, of the `assume` read as the step it would be
/// (`Theorem::assumed_steps`). What the `assume` says is assumed, so its
/// own claim answers to no check here; what the checks find at a requires
/// line is said there.
fn check_assumed_requires(
    report: &mut Report,
    c: &Checking<'_>,
    thm: &Theorem,
    k: &Known<'_>,
    clashes: &[infer::Clash],
) {
    for step in thm.assumed_steps() {
        if step.requires.is_empty() {
            continue;
        }
        let at: BTreeSet<usize> = step.requires.iter().map(|r| r.line).collect();
        let alone = Theorem {
            steps: vec![step],
            ..thm.clone()
        };
        let mut seen = Report::default();
        requires_passes(&mut seen, c, &alone, k);
        check_reasons_as_steps(&mut seen, c, &alone, k);
        if seen.problems.is_empty() {
            let asking = Work { c, thm, k, clashes };
            let as_step = &alone.steps[0];
            asking.requires_alone(&mut seen, as_step);
            for req in &as_step.requires {
                asking.of_requires(&mut seen, as_step, req);
            }
        }
        report.problems.extend(
            seen.problems
                .into_iter()
                .filter(|p| p.path == thm.path && at.contains(&p.line.line)),
        );
    }
}

/// The checks of a step's requires lines that read them where they stand:
/// what a cited item asks for (`citations::check_requires`), and a
/// manipulation of the one line it names. A requires line whose reason is
/// a method is checked as the step it would be (`check_reasons_as_steps`).
fn requires_passes(
    report: &mut Report,
    c: &Checking<'_>,
    thm: &Theorem,
    k: &Known<'_>,
) {
    citations::check_requires(report, thm, c.library, k);
    formulas::check_requires_manipulations(report, thm, k, &c.library.targets);
}

/// Whether the theorem holds as written: every check but whether each line
/// does work.
fn check_holds(
    report: &mut Report,
    c: &Checking<'_>,
    thm: &Theorem,
    k: &Known<'_>,
    clashes: &[infer::Clash],
) {
    check_passes(report, c, thm, k, clashes);
    formulas::check_ends_numbered(report, thm, k, c.library);
    citations::check_statement_domains(report, thm, c.library, k, c.scopes);
    // Last, as every membership the checks above ask hands back the facts
    // it took with an identity element dropped (`Known::used_bare`).
    formulas::check_identities_numbered(report, thm, k, c.library);
}

/// Every pair naming a letter for itself does work (`SYNTAX.md`, no pair
/// says what goes without saying): taken away, the theorem no longer holds.
/// `f := f` is written only where matching would find something else for
/// f, and where matching finds f from the claim the pair says nothing.
/// Whether a requires line does work is `work::check_work`'s to ask.
///
/// Asked only of a theorem with no problem, since what a pair does is told
/// by the theorem going from clean to not. Each is asked without the ones
/// already found surplus, so that two pairs either of which would do are
/// not both said to be.
fn check_pairs_needed(
    report: &mut Report,
    c: &mut Checking<'_>,
    thm: &Theorem,
    k: &Known<'_>,
) {
    let mut kept = thm.clone();
    for (s, step) in thm.steps.iter().enumerate() {
        for name in pairs_for_themselves(&step.just, k) {
            let mut lighter = kept.clone();
            let just = &mut lighter.steps[s].just;
            just.values = just.values.without(&name);
            if c.clean(&lighter, s) {
                report.say(
                    &thm.path,
                    step.just.line,
                    format!(
                        "{} cites with the pair {name} := {name}, and the theorem is checked without it",
                        step.called()
                    ),
                );
                kept = lighter;
            }
        }
        for req in &step.requires {
            let Ok(by) = &req.by else {
                continue;
            };
            for name in pairs_for_themselves(by, k) {
                let mut lighter = kept.clone();
                let Some(there) = lighter.steps[s]
                    .requires
                    .iter_mut()
                    .find(|r| r.line == req.line)
                else {
                    continue;
                };
                if let Ok(by) = &mut there.by {
                    by.values = by.values.without(&name);
                }
                if c.clean(&lighter, s) {
                    report.say(
                        &thm.path,
                        req.line,
                        format!(
                            "the requires line of {} cites with the pair {name} := {name}, and the theorem is checked without it",
                            step.called()
                        ),
                    );
                    kept = lighter;
                }
            }
        }
    }
}

/// The letters a citation gives as their own values, `f := f`: each pair
/// whose value reads as the very letter it is given for.
fn pairs_for_themselves(just: &Justification, k: &Known<'_>) -> Vec<String> {
    just.values
        .pairs()
        .filter(|(name, value)| {
            k.whole_as_written(value)
                .is_some_and(|n| n.is_name() && n.text().as_str() == *name)
        })
        .map(|(name, _)| name.to_string())
        .collect()
}

/// The problems the checks find of a step checked alone, each with how
/// many times it is said. Two checks may say one problem in the same words
/// at the same line, a define's and its let's reason's, so a problem said
/// once more is something new and is counted.
struct Found {
    said: BTreeMap<String, usize>,
}

impl Found {
    fn of(report: &Report) -> Found {
        let mut said = BTreeMap::new();
        for p in &report.problems {
            *said.entry(p.to_string()).or_insert(0) += 1;
        }
        Found { said }
    }

    /// Whether every problem of `self` is in `other`, as often.
    fn within(&self, other: &Found) -> bool {
        self.said
            .iter()
            .all(|(p, n)| other.said.get(p).is_some_and(|m| m >= n))
    }
}

/// What the checks find of `step` checked as a theorem of that one step.
fn found_alone(
    c: &Checking<'_>,
    thm: &Theorem,
    step: &Step,
    k: &Known<'_>,
    clashes: &[infer::Clash],
) -> Found {
    let alone = Theorem {
        steps: vec![step.clone()],
        ..thm.clone()
    };
    let mut seen = Report::default();
    check_passes(&mut seen, c, &alone, k, clashes);
    // What the step owes where it ends a part of a block or the proof is
    // read in the whole theorem, which the one step's theorem has not.
    formulas::ends_unnumbered(&mut seen, thm, step, k, c.library);
    formulas::check_identities_numbered(&mut seen, &alone, k, c.library);
    Found::of(&seen)
}

/// A chain line or a row giving a reason of its own is checked as the step
/// it would be (`chain_reasons`): the link or the change its claim, the
/// reason its justification, under its step's number and resting on its
/// step's requires lines. What the checks find at the line is said there;
/// what they find of the requires lines is the step's, whose own checks say
/// it.
fn check_link_reasons(
    report: &mut Report,
    c: &Checking<'_>,
    thm: &Theorem,
    k: &Known<'_>,
) {
    for step in &thm.steps {
        for req in &chain_reasons(&step.just, &thm.path, k.rows_met()) {
            // A reason that does not cut is `check_citations`'s to report.
            let Ok(by) = &req.by else {
                continue;
            };
            let mut as_step = reason_as_step(step, req, by);
            as_step.requires = step.requires.clone();
            let alone = Theorem {
                steps: vec![as_step],
                ..thm.clone()
            };
            let mut seen = Report::default();
            link_passes(&mut seen, c, &alone, k);
            report.problems.extend(
                seen.problems
                    .into_iter()
                    .filter(|p| p.path == thm.path && p.line.line == req.line),
            );
        }
    }
}

/// A reason read as the step it would be, and how its problems are said.
struct ReadAsStep {
    /// The one step: the line's fact its claim, its reason the
    /// justification.
    step: Step,
    /// The line a problem is said at.
    said_at: usize,
    /// What a problem is said of, before what the checks found.
    said_of: String,
}

/// Each requires line, and each let's reason, whose reason is a method, as
/// the step it would be (`requires_as_step`, `Reason::under`). A step's
/// requires line, and a let's, rests on nothing but what it cites
/// (`SYNTAX.md`); a let's reason rests besides on the let's requires lines,
/// which stand under it. A reason citing an item, naming lines or naming a
/// manipulation is checked where it stands (`requires_passes`,
/// `citations::check_kinds`).
fn reasons_as_steps(thm: &Theorem, k: &Known<'_>) -> Vec<ReadAsStep> {
    let mut out = Vec::new();
    for step in &thm.steps {
        for req in &step.requires {
            let Some(by) = by_method(&req.by) else {
                continue;
            };
            out.push(ReadAsStep {
                step: reason_as_step(step, req, &by),
                said_at: req.line,
                said_of: format!(
                    "the requires line {} of {}, read as a step citing what it cites",
                    req.fact,
                    step.called()
                ),
            });
        }
    }
    for d in &thm.defines {
        let Some(after) = thm.step_after(d.line) else {
            continue;
        };
        // A let's requires line is one of the step the let would be, and a
        // function's speaks of a member of its domain.
        let base = d
            .as_step(after, &thm.names)
            .unwrap_or_else(|| after.clone());
        for req in &d.requires {
            let Some(by) = by_method(&req.by) else {
                continue;
            };
            out.push(ReadAsStep {
                step: under_let(&base, &d.label, req, &by),
                said_at: req.line,
                said_of: format!(
                    "the requires line {} of let {}, read as a step citing what it cites",
                    req.fact, d.label
                ),
            });
        }
        let Some(reason) = &d.reason else {
            continue;
        };
        let (Ok(Some(kinded)), Some(by)) =
            (d.kinded(&thm.path, &k.env.g.members), by_method(&reason.by))
        else {
            continue;
        };
        let mut as_step = under_let(after, &d.label, &kinded.shown, &by);
        as_step.requires = d.requires.clone();
        out.push(ReadAsStep {
            step: as_step,
            said_at: d.line,
            said_of: format!(
                "the reason under let {} does not show {}",
                d.label,
                str::trim(kinded.shown.fact.text())
            ),
        });
    }
    out
}

/// A line under the let `label`, its reason or one of its requires lines,
/// read as the step it would be: a requires line of `after`, the first step
/// below the let (`GRAMMAR.md`, a naming let with a kind), standing where
/// that step stands, so that it sees what is in scope there.
fn under_let(after: &Step, label: &str, req: &Requires, by: &Justification) -> Step {
    Step {
        reason_of: Some(ReadAs::Let(label.to_string())),
        line: after.line,
        ..reason_as_step(after, req, by)
    }
}

/// A reason as the reader cut it, where it names a method; None for one
/// citing an item, naming lines or a manipulation, and for one that did not
/// cut, which `check_citations` reports.
fn by_method(by: &Checked<Justification>) -> Option<Justification> {
    by.as_ref()
        .ok()
        .filter(|by| by.head.method().is_some())
        .cloned()
}

/// A requires line, and a let's reason, whose reason is a method is checked
/// as the step it would be (`reasons_as_steps`): the checks a step's method
/// answers to (`method_passes`) run on that one step, under what `k` knows
/// of the whole theorem, and what they find at the line is said of it.
fn check_reasons_as_steps(
    report: &mut Report,
    c: &Checking<'_>,
    thm: &Theorem,
    k: &Known<'_>,
) {
    for read in reasons_as_steps(thm, k) {
        // What the checks find of the one step is found at its line or its
        // justification's, which for a requires line of a step are one.
        let at = [read.step.line, read.step.just.line];
        let alone = Theorem {
            steps: vec![read.step],
            ..thm.clone()
        };
        let mut seen = Report::default();
        method_passes(&mut seen, c, &alone, k);
        for p in seen.problems {
            if p.path == thm.path && at.contains(&p.line.line) {
                report.say(
                    &thm.path,
                    read.said_at,
                    format!("{}: {}", read.said_of, p.message),
                );
            }
        }
    }
}

/// The checks a step's method answers to, whether it gives the claim from
/// what the step cites: those a requires line or a let's reason naming the
/// method answers to as well (`check_reasons_as_steps`).
fn method_passes(report: &mut Report, c: &Checking<'_>, thm: &Theorem, k: &Known<'_>) {
    let (library, targets) = (c.library, &c.library.targets);
    formulas::check_decided_words(report, thm, k, c.defined, c.operations, targets);
    formulas::check_real_decided_words(
        report,
        thm,
        k,
        c.defined,
        c.real_operations,
        c.real_functions,
        targets,
    );
    formulas::check_closed_by_arithmetic(report, thm, k, targets);
    formulas::check_closed_by_real_arithmetic(report, thm, k, targets);
    formulas::check_arithmetic_holds(report, thm, k, targets);
    formulas::check_real_arithmetic_holds(report, thm, k, targets);
    formulas::check_algebra_holds(report, thm, k, library);
    formulas::check_group_algebra_holds(report, thm, k, library);
    formulas::check_ring_algebra_holds(report, thm, k, library);
    formulas::check_inequalities_holds(report, thm, k, targets);
    formulas::check_transitivity(report, thm, k, targets);
    formulas::check_antisymmetry(report, thm, k, targets);
    formulas::check_membership_holds(report, thm, k, targets);
    formulas::check_membership_claims(report, thm, k);
    formulas::check_inspection_holds(report, thm, k, targets);
    citations::check_joins(report, thm, library, k);
    citations::check_substitutes(report, thm, library, k);
    citations::check_exhibited(report, thm, library, k);
    citations::check_instantiated(report, thm, library, k);
    citations::check_instance_claimed(report, thm, library, k);
    // A requires line uses each line its method cites, as a step does.
}

/// The checks a step's justification answers to, which a chain line's own
/// reason answers to as well (`check_link_reasons`). The checks of a
/// theorem's shape, its numbering, blocks and what each step is for, are
/// the calculation's, and are not among them.
fn link_passes(report: &mut Report, c: &Checking<'_>, thm: &Theorem, k: &Known<'_>) {
    let (library, scopes, targets) = (c.library, c.scopes, &c.library.targets);
    formulas::check_decided_words(report, thm, k, c.defined, c.operations, targets);
    formulas::check_real_decided_words(
        report,
        thm,
        k,
        c.defined,
        c.real_operations,
        c.real_functions,
        targets,
    );
    formulas::check_arithmetic_holds(report, thm, k, targets);
    formulas::check_real_arithmetic_holds(report, thm, k, targets);
    formulas::check_algebra_holds(report, thm, k, library);
    formulas::check_group_algebra_holds(report, thm, k, library);
    formulas::check_ring_algebra_holds(report, thm, k, library);
    formulas::check_closed_by_arithmetic(report, thm, k, targets);
    formulas::check_closed_by_real_arithmetic(report, thm, k, targets);
    citations::check_hypotheses(report, thm, library, k);
    citations::check_groups_cited(report, thm, library, k);
    citations::check_conclusion(report, thm, library, k);
    citations::check_recursions_cited(report, thm, library, k);
    citations::check_subjects(report, thm, library, k);
    citations::check_substitutes(report, thm, library, k);
    citations::check_function_types(report, thm, library, k, scopes);
    formulas::check_define_citation(report, thm, library, k, scopes);
    formulas::check_define_names(report, thm, k, scopes);
    citations::check_kinds(report, thm, library, k);
    citations::check_defined_types(report, thm, library, k, scopes);
    citations::check_from_lines(report, thm, library, k, scopes);
    citations::check_instantiated(report, thm, library, k);
    citations::check_instance_claimed(report, thm, library, k);
    citations::check_define_domains(report, thm, library, k, scopes);
    citations::check_stated_domains(report, thm, library, k, scopes);
    citations::check_cited_domains(report, thm, library, k, scopes);
    citations::check_read_out_domains(report, thm, library, k, scopes);
    for step in &thm.steps {
        structure::check_justification_form(report, &thm.path, &step.just);
    }
}

/// The checks of one theorem, each asked once.
fn check_passes(
    report: &mut Report,
    c: &Checking<'_>,
    thm: &Theorem,
    k: &Known<'_>,
    clashes: &[infer::Clash],
) {
    let (env, library, scopes) = (c.env, c.library, c.scopes);
    formulas::check_formulas(report, thm, env, k);
    formulas::check_statement_alone(report, thm, k, library);
    formulas::check_letters_introduced(report, thm, env, k);
    structure::check_letters_new(report, thm, k);
    structure::check_member_letters(report, thm, k, library);
    formulas::check_statement_names(report, thm, env, k);
    formulas::check_structure_parts(report, thm, k, &library.targets);
    structure::check_defined_below(report, thm, k);
    formulas::check_clashes(report, thm, clashes);
    formulas::check_contradiction(report, thm, env, k);
    formulas::check_contradicting(report, thm, env, k);
    formulas::check_impossible(report, thm, k, &library.targets);
    formulas::check_decided_words(
        report,
        thm,
        k,
        c.defined,
        c.operations,
        &library.targets,
    );
    formulas::check_real_decided_words(
        report,
        thm,
        k,
        c.defined,
        c.real_operations,
        c.real_functions,
        &library.targets,
    );
    formulas::check_chain_congruences(report, thm);
    formulas::check_chain_joins(report, thm, k);
    formulas::check_place_systems(report, thm, k, library);
    formulas::check_both_directions(report, thm, k);
    formulas::check_block_ends(report, thm, k);
    formulas::check_claimed_cases(report, thm, k);
    formulas::check_cases_cited(report, thm, k);
    formulas::check_closed_arithmetic(report, thm, k);
    let targets = &library.targets;
    formulas::check_closed_by_arithmetic(report, thm, k, targets);
    formulas::check_closed_by_real_arithmetic(report, thm, k, targets);
    formulas::check_arithmetic_holds(report, thm, k, targets);
    formulas::check_real_arithmetic_holds(report, thm, k, targets);
    formulas::check_algebra_holds(report, thm, k, library);
    formulas::check_group_algebra_holds(report, thm, k, library);
    formulas::check_ring_algebra_holds(report, thm, k, library);
    formulas::check_inequalities_holds(report, thm, k, targets);
    formulas::check_inequality_rows(report, thm, k, targets);
    formulas::check_requires_manipulations(report, thm, k, targets);
    formulas::check_transitivity(report, thm, k, targets);
    formulas::check_antisymmetry(report, thm, k, targets);
    formulas::check_membership_holds(report, thm, k, targets);
    formulas::check_inspection_holds(report, thm, k, targets);
    formulas::check_membership_claims(report, thm, k);
    if c.conditions == ConditionsAsked::Yes {
        formulas::check_conditions(report, thm, k, targets, c.partial);
    }
    angles::check_angle_points(report, thm, k);
    intervals::check_interval_ends(report, thm, k);
    shapes::check_shapes(report, thm, k);
    citations::check_hypotheses(report, thm, library, k);
    citations::check_groups_cited(report, thm, library, k);
    citations::check_conclusion(report, thm, library, k);
    citations::check_recursions_cited(report, thm, library, k);
    citations::check_subjects(report, thm, library, k);
    citations::check_joins(report, thm, library, k);
    citations::check_substitutes(report, thm, library, k);
    citations::check_function_types(report, thm, library, k, scopes);
    formulas::check_define_citation(report, thm, library, k, scopes);
    formulas::check_define_names(report, thm, k, scopes);
    citations::check_obtained(report, thm, library, k);
    citations::check_obtained_claims(report, thm, library, k);
    citations::check_requires(report, thm, library, k);
    citations::check_requires_within(report, thm, k);
    citations::check_kinds(report, thm, library, k);
    citations::check_defined_types(report, thm, library, k, scopes);
    // After the surplus of what a requires line cites, which says more of
    // the line than that its term is not the step's.
    formulas::check_requires_combined(report, thm, k, targets);
    citations::check_repeated(report, thm, library, k);
    citations::check_item_restates(report, thm, library, k);
    citations::check_from_lines(report, thm, library, k, scopes);
    citations::check_exhibited(report, thm, library, k);
    citations::check_instantiated(report, thm, library, k);
    citations::check_instance_claimed(report, thm, library, k);
    citations::check_define_domains(report, thm, library, k, scopes);
    citations::check_functions_put(report, thm, library, k);
    citations::check_stated_domains(report, thm, library, k, scopes);
    citations::check_cited_domains(report, thm, library, k, scopes);
    citations::check_read_out_domains(report, thm, library, k, scopes);
    formulas::check_chain_links(report, thm, library, k, scopes);
    check_link_reasons(report, c, thm, k);
    check_reasons_as_steps(report, c, thm, k);
    formulas::check_calculation_claims(report, thm, k);
    formulas::check_substitute_rows(report, thm, k);
    structure::check_last_step(report, thm, k);
    structure::check_steps_used(report, thm, &angles::steps_relied_on(thm, k));
    structure::check_readings(report, thm);
    database::check_introductions(report, thm, env, k);
    formulas::check_recursions(report, thm, k);
    structure::check_sorts(report, thm, k);
    let lets: Vec<Written> = thm
        .hypotheses
        .iter()
        .filter(|h| h.kind == Intro::Let)
        .map(|h| h.body(&thm.path))
        .chain(thm.steps.iter().flat_map(|s| {
            s.openers
                .iter()
                .filter(|o| o.kind == Intro::Let)
                .map(|o| o.body(&thm.path))
        }))
        .collect();
    structure::check_ranges(
        report,
        &thm.path,
        &thm.ranges,
        &lets,
        &sorts::theorem_tokens(thm, env.g),
        env,
        &k.sorts,
    );
    structure::check_capture(report, thm, k);
    structure::check_run_together(report, thm, c.words, c.env.g);
    structure::check_numbering(report, thm);
    structure::check_label_order(report, thm, k.shape(), c.env.scopes);
    structure::check_blocks(report, thm, c.methods, k);
    structure::check_one_line_reasons(report, thm);
    for step in &thm.steps {
        structure::check_justification_form(report, &thm.path, &step.just);
        structure::check_requires_forms(report, &thm.path, step);
        structure::check_chain(report, thm, step);
    }
    structure::check_citations(report, thm, c.items, c.methods, scopes);
}

/// What the run found, as printed, and the exit status.
fn summary(report: Report, counts: Counts) -> Outcome {
    let mut problems = report.problems;
    problems.sort_by(|a, b| a.path.cmp(&b.path).then(a.line.cmp(&b.line)));
    let mut out = String::new();
    for p in &problems {
        out.push_str(&format!("{p}\n"));
    }
    out.push('\n');
    let Counts {
        theorems,
        steps,
        items,
        methods,
        checked,
    } = counts;
    let checked = checked.map_or(String::new(), |n| format!(" ({n} checked)"));
    out.push_str(&format!(
        "{theorems} theorems{checked}, {steps} steps, {items} items, {methods} methods\n"
    ));
    out.push_str(&format!("{} problem(s)\n", problems.len()));
    Outcome {
        printed: out,
        complained: String::new(),
        status: if problems.is_empty() { 0 } else { 1 },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Compiles only for a type every thread may hold and read.
    fn shareable<T: Send + Sync>() {}

    #[test]
    fn a_reading_of_the_corpus_can_be_shared_by_threads() {
        shareable::<Readings>();
        shareable::<Sorted>();
        shareable::<Corpus>();
        shareable::<Node>();
        shareable::<Sort>();
        shareable::<record::ItemReading>();
        shareable::<CheckedTheorem>();
    }
}
