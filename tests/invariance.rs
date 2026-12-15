//! A proof means what it says, however it spells it.
//!
//! A rule that reads the spelling of a line rather than what it says accepts
//! one proof and refuses the same proof written another way: `k ≥ 0` and
//! `0 ≤ k` are one fact, and so are `a = b` and `b = a`. Each change
//! here rewrites every line of the corpus's proofs it applies to, in a way
//! that keeps what each line says, and the corpus must still check with no
//! problem and every theorem in a changed file still elaborate.
//!
//! What a change breaks is listed in `KNOWN`, each a gap a later change
//! closes. The test fails on any other break, and on a known one that is
//! gone, so that the list says what is so. This reads set.mm, and fails if
//! set.mm cannot be found.
//!
//! Some changes rewrite a theorem as a whole: its letters renamed, its
//! claims' sentences joined or split, a part of a claim named by a define
//! (`invariance/rewrites/`). Where such a
//! change cannot tell that it keeps a theorem's meaning, a letter written
//! where no formula is read, it leaves the theorem alone and says so, and
//! the test prints how many theorems each change reached. The letters a
//! cited theorem's statement writes are left as they are: its citers name
//! them, and its elaborated statement, which they read, is not built again
//! here.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::Arc;
use std::{env, fs};

use indexmap::IndexMap;
use parley::checker::{checked, CheckedCorpus};
use parley::corpus::corpus;
use parley::corpus::proof::cited_items;
use parley::lean::doc::file::Lookup;
use parley::lean::modules::{Answer, ModuleTable};
use parley::metamath::elaborate::Options;
use parley::metamath::where_set_mm;
use parley::metamath::Library;
use parley::source::{Disk, Memory, Overlay, Source};
use parley::threads::in_order_slots;
use parley::tools::build::lean::{self, Failure, Made};
use parley::tools::build::{library, verified, Libraries, Loaded};
use parley::tools::{lean_gate, path_of, verify};

use parley::checker;
use parley::corpus::{skeleton, Head, Theorem};
use rewrites::{Context, Declined, Rewritten};

#[path = "invariance/rewrites/mod.rs"]
mod rewrites;

#[path = "invariance/sampled.rs"]
mod sampled;

#[path = "shared/mod.rs"]
mod shared;

mod record;

/// The breaks there are, each a gap a later change closes.
const KNOWN: &[&str] = &[];

/// How many changes' files are verified at once.
const VERIFYING: usize = 3;

/// The threads the sweep shares its changes among: the slots nextest gives
/// this binary (`threads-required` in `.config/nextest.toml`).
const SLOTS: usize = 8;

/// How a change rewrites a proof file.
enum Rewrite {
    /// Line by line: the line rewritten, or None where the change does not
    /// apply to it.
    Line(fn(&str) -> Option<String>),
    /// The file at once, theorem by theorem.
    File(fn(&Context, &str, &str) -> Rewritten),
    /// The file at once, each line it changes keeping its meaning alone, so
    /// that any of them may be changed and the others left (`sampled`).
    Lines(fn(&Context, &str, &str) -> Rewritten),
    /// Every proof file at once: a change to one theorem that every theorem
    /// citing it must follow.
    Corpus(EveryFile),
}

/// A rewrite of every proof file, each given and given back as `(path,
/// text)`.
type EveryFile = fn(&Context, &[(String, String)]) -> Vec<(String, Rewritten)>;

/// The change that turns a fact a requires line says round, `a = b` as
/// `b = a`, and so the way an order step restating the fact reads it.
const EQUATION_TURNED: &str = "an equation in a requires line turned around";

/// One rewriting that keeps what a proof says.
struct Change {
    name: &'static str,
    rewrite: Rewrite,
}

impl Change {
    /// Whether the change turns round which way a fact a requires line cites
    /// faces the line, which the checker records for an order step that
    /// restates it (`OrderRestated::turned`): that record is then the old
    /// one with the facing turned, not the old one.
    fn turns_facing(&self) -> bool {
        self.name == EQUATION_TURNED
    }
}

fn changes() -> Vec<Change> {
    vec![
        Change {
            name: "no spaces around operators in a requires line",
            rewrite: Rewrite::Line(unspaced),
        },
        Change {
            name: "an order in a requires line turned around",
            rewrite: Rewrite::Line(order_turned),
        },
        Change {
            name: EQUATION_TURNED,
            rewrite: Rewrite::Line(equation_turned),
        },
        Change {
            name: "the values of a citation in the other order",
            rewrite: Rewrite::Line(rewrites::values_reversed),
        },
        Change {
            name: "the values of a citation bracketed",
            rewrite: Rewrite::Line(rewrites::values_bracketed),
        },
        Change {
            name: "two letters of a theorem swapped",
            rewrite: Rewrite::File(rewrites::letters_swapped),
        },
        Change {
            name: "introduced letters renamed to the library's letters",
            rewrite: Rewrite::File(rewrites::letters_to_library),
        },
        Change {
            name: "bound letters renamed to the library's letters",
            rewrite: Rewrite::File(rewrites::bound_letters_to_library),
        },
        Change {
            name: "an introduced letter renamed i",
            rewrite: Rewrite::File(rewrites::letter_to_i),
        },
        Change {
            name: "a conjunction claim written as sentences",
            rewrite: Rewrite::File(rewrites::claims_split),
        },
        Change {
            name: "a relation in a claim or an assumption turned around",
            rewrite: Rewrite::Lines(rewrites::relations_turned),
        },
        Change {
            name: "a cited theorem's letters renamed, and its citations with them",
            rewrite: Rewrite::Corpus(rewrites::statements_renamed),
        },
        Change {
            name: "a part of a claim named by a define",
            rewrite: Rewrite::File(rewrites::parts_named),
        },
        Change {
            name: "a number system named by a define",
            rewrite: Rewrite::File(rewrites::systems_named),
        },
        Change {
            name: "a number system named by a define through a second name",
            rewrite: Rewrite::File(rewrites::systems_named_twice),
        },
        Change {
            name: "a step that serves only requires lines written as one",
            rewrite: Rewrite::File(rewrites::dull_steps_moved),
        },
        Change {
            name: "a requires line citing an item written as a step before its own",
            rewrite: Rewrite::File(rewrites::requires_raised),
        },
        Change {
            name: "a define in a proof raised to the start of its run of steps",
            rewrite: Rewrite::File(rewrites::defines_raised),
        },
        Change {
            name: "a block made a lemma",
            rewrite: Rewrite::File(rewrites::blocks_lifted),
        },
        Change {
            name: "an obtain from an item written as a step claiming its \"there is\"",
            rewrite: Rewrite::File(rewrites::obtains_claimed),
        },
        Change {
            name: "a define in a theorem's header raised above the theorem",
            rewrite: Rewrite::File(rewrites::header_defines_raised),
        },
        Change {
            name: "a define in a proof lowered into its theorem's header",
            rewrite: Rewrite::File(rewrites::defines_lowered),
        },
        Change {
            name: "a line cited once restated by a step of its own",
            rewrite: Rewrite::File(rewrites::cited_lines_restated),
        },
        Change {
            name: "a step citing an item written as a requires line of its citer",
            rewrite: Rewrite::File(rewrites::steps_as_requires),
        },
    ]
}

/// `line` with the lines and labels of its `from` list in the order the
/// checker asks for; a list ends where a word that cites nothing starts, as
/// `contradicting 2` does. A `transitivity` step's list is in the chain's
/// order, and is left as it is (`SYNTAX.md`, a list is in order).
fn cited_in_written_order(line: &str) -> String {
    if line.trim_start().starts_with("transitivity,") {
        return line.to_string();
    }
    let Some(at) = line.rfind("from ") else {
        return line.to_string();
    };
    let (head, rest) = line.split_at(at + "from ".len());
    let parts: Vec<&str> = rest.split(", ").collect();
    let cited = parts
        .iter()
        .take_while(|r| {
            !r.is_empty()
                && r.chars()
                    .all(|c| c.is_alphanumeric() || c == '.' || c == '′')
        })
        .count();
    let ordered = checker::cited_in_order(&parts[..cited]);
    let tail = &parts[cited..];
    format!(
        "{head}{}",
        ordered
            .iter()
            .chain(tail)
            .copied()
            .collect::<Vec<_>>()
            .join(", ")
    )
}

/// A requires line taken apart: what comes before its fact, the fact, and
/// its reason from the colon on. A function type's own ` : ` comes before
/// the line's, so the reason starts at the last `: `.
fn requires_parts(line: &str) -> Option<(&str, &str, &str)> {
    let start = line.find("requires ")? + "requires ".len();
    if !line[..start - "requires ".len()].trim().is_empty() {
        return None;
    }
    let end = line.rfind(": ")?;
    (end > start).then(|| (&line[..start], &line[start..end], &line[end..]))
}

/// `c + δ/2 ∈ ℝ` as `c+δ/2∈ℝ`: a space between symbols says nothing.
fn unspaced(line: &str) -> Option<String> {
    let (head, fact, reason) = requires_parts(line)?;
    let mut out = fact.to_string();
    for op in ["+", "−", "·", "/", "=", "≠", "≤", "≥", "<", ">", "∈"] {
        out = out.replace(&format!(" {op} "), op);
    }
    (out != fact).then(|| format!("{head}{out}{reason}"))
}

/// The one relation of a fact that says nothing else, as (left, sign,
/// right): no words, no second relation, one sentence.
fn one_relation<'f>(
    fact: &'f str,
    signs: &[&'static str],
) -> Option<(&'f str, &'static str, &'f str)> {
    let all = ["=", "≠", "≤", "≥", "<", ">", "∈", "∉", "⊆", "≡", "→", ":"];
    let count: usize = all.iter().map(|s| fact.matches(s).count()).sum();
    let worded = fact
        .split(|c: char| !c.is_ascii_alphabetic())
        .any(|w| w.len() > 1);
    if count != 1 || worded || fact.contains(". ") || fact.contains(',') {
        return None;
    }
    signs.iter().find_map(|sign| {
        let (left, right) = fact.split_once(&format!(" {sign} "))?;
        Some((left, *sign, right))
    })
}

/// `x ≥ 0` as `0 ≤ x`, and `a < b` as `b > a`.
fn order_turned(line: &str) -> Option<String> {
    let (head, fact, reason) = requires_parts(line)?;
    if names_manipulation(reason) {
        return None;
    }
    let (left, sign, right) = one_relation(fact, &["≤", "≥", "<", ">"])?;
    let turned = match sign {
        "≤" => "≥",
        "≥" => "≤",
        "<" => ">",
        _ => "<",
    };
    Some(format!("{head}{right} {turned} {left}{reason}"))
}

/// `a = b` as `b = a`, and `a ≠ b` as `b ≠ a`.
fn equation_turned(line: &str) -> Option<String> {
    let (head, fact, reason) = requires_parts(line)?;
    if names_manipulation(reason) {
        return None;
    }
    let (left, sign, right) = one_relation(fact, &["=", "≠"])?;
    Some(format!("{head}{right} {sign} {left}{reason}"))
}

/// Whether a requires line's reason, `: weakening, from 2.4`, names a
/// manipulation: its fact is the line with that manipulation as written,
/// and turning it round is a second manipulation, so the turning rewrites
/// leave it alone (`METHODS.md`, inequalities, Rows).
fn names_manipulation(reason: &str) -> bool {
    let reason = reason.strip_prefix(": ").unwrap_or(reason);
    skeleton::cut_reason(reason, "", 0)
        .is_ok_and(|slots| matches!(slots.head, Head::Manipulation(_)))
}

/// The corpus with one change made to every proof file.
struct Changed {
    tree: Memory,
    /// The files it changed.
    files: Vec<String>,
    /// How many lines it changed.
    lines: usize,
    /// The theorems it changed, where it rewrites theorem by theorem.
    theorems: Vec<String>,
    /// The theorems it left alone, and why.
    declined: Vec<Declined>,
}

/// A file rewritten a line at a time.
fn each_line(text: &str, line: fn(&str) -> Option<String>) -> Rewritten {
    let mut edited = Vec::new();
    let mut lines = 0;
    for l in text.lines() {
        match line(l) {
            Some(new) => {
                edited.push(new);
                lines += 1;
            }
            None => edited.push(l.to_string()),
        }
    }
    let mut out = edited.join("\n");
    if text.ends_with('\n') {
        out.push('\n');
    }
    Rewritten {
        text: out,
        lines,
        theorems: Vec::new(),
        declined: Vec::new(),
    }
}

/// Change `i`'s tree as the checker reads it, with its records of the
/// theorems a round builds and of no other: a thread reads the tree once a
/// round, and checking the whole corpus for it was half of this test's time.
fn round_checked(tree: &Memory, i: usize, jobs: &[(usize, String)]) -> CheckedCorpus {
    let wanted: BTreeSet<&str> = jobs
        .iter()
        .filter(|(j, _)| *j == i)
        .map(|(_, name)| name.as_str())
        .collect();
    let wanted = |thm: &Theorem| wanted.contains(thm.qualified().as_str());
    match changed_front(tree, &wanted) {
        Ok(front) => front.checked,
        Err(out) => panic!("the changed corpus reads:\n{}", out.printed),
    }
}

/// A changed corpus read and checked, the theorems `wanted` names, as
/// `parley check` reads it but for whether a pair naming a letter for
/// itself does work (`PairsAsked::No`). That is how the page is written,
/// and it turns on what the rest of a step spells out: an obtain needs `F
/// := F` where the step claiming its "there is" finds F from its claim,
/// through N := deg(F). A change spells a proof otherwise and means the
/// same, so what it means is what is asked of it.
fn changed_front(
    tree: &Memory,
    wanted: &(dyn Fn(&Theorem) -> bool + Sync),
) -> Result<checker::Front, checker::Outcome> {
    let ask = checker::Ask {
        wanted,
        pairs: checker::PairsAsked::No,
        conditions: checker::ConditionsAsked::Yes,
    };
    checker::front(tree, &ask)
}

/// The proof files the changes rewrite, in order: the corpus's proofs, the
/// elaborator's test proofs, which are where a method or notation no
/// theorem uses yet is written first, the library's, which prove what each
/// item says at one instance, each notation's textbook examples, and the
/// proofs the syntax documents' examples stand in. The corpus's proofs are
/// in a directory for each collection under `proofs/`.
fn proof_paths(clean: &Memory) -> Vec<String> {
    const DIRS: [&str; 5] = [
        "proofs/",
        "tests/elaborator/",
        "tests/stdlib/",
        "tests/notations/",
        "tests/docs/",
    ];
    let mut paths: Vec<String> = clean
        .found(".proof")
        .into_iter()
        .filter(|p| DIRS.iter().any(|d| p.starts_with(d)))
        .collect();
    paths.sort();
    paths
}

fn changed(clean: &Memory, context: &Context, change: &Change) -> Changed {
    let mut tree = Overlay::new(clean);
    let mut files = Vec::new();
    let mut lines = 0;
    let mut theorems = Vec::new();
    let mut declined = Vec::new();
    let texts: Vec<(String, String)> = proof_paths(clean)
        .into_iter()
        .map(|p| {
            let text = clean.read_text(&p).expect("a proof file reads");
            (p, text)
        })
        .collect();
    let rewritten: Vec<(String, Rewritten)> = match change.rewrite {
        Rewrite::Line(line) => texts
            .iter()
            .map(|(p, t)| (p.clone(), each_line(t, line)))
            .collect(),
        Rewrite::File(file) | Rewrite::Lines(file) => texts
            .iter()
            .map(|(p, t)| (p.clone(), file(context, p, t)))
            .collect(),
        Rewrite::Corpus(all) => all(context, &texts),
    };
    for ((path, mut done), (_, text)) in rewritten.into_iter().zip(&texts) {
        // A rewrite that renames or adds a cited line or label writes its
        // list as the language orders it, as a writer would.
        done.text = done
            .text
            .split('\n')
            .map(cited_in_written_order)
            .collect::<Vec<_>>()
            .join("\n");
        declined.extend(done.declined);
        theorems.extend(done.theorems);
        if done.lines > 0 && done.text != *text {
            // INVARIANCE_DUMP names a directory to hold each rewritten file,
            // under the change's name, to read a break against.
            if let Ok(dir) = env::var("INVARIANCE_DUMP") {
                let out = Path::new(&dir)
                    .join(change.name.replace(' ', "-"))
                    .join(&path);
                fs::create_dir_all(out.parent().unwrap()).unwrap();
                fs::write(&out, &done.text).unwrap();
            }
            tree.write(&path, done.text.into_bytes());
            files.push(path);
            lines += done.lines;
        }
    }
    let copied = Memory::copy(&tree, &["corpus", "proofs", "tests"]).unwrap();
    Changed {
        tree: copied,
        files,
        lines,
        theorems,
        declined,
    }
}

/// A rewrite that changes only how a line is spelt leaves what the checker
/// hands the build as it was: each theorem of a file it changed has the
/// record it had (`record::printed_but`), so the build is handed one meaning
/// however a line spells it. A requires line the rewrite changed may be
/// read under another binding that fits it as well, `triangle` at the
/// points of an equation turned round, so its own citation is left out.
/// This half checks alone, and builds nothing. Each changed corpus is
/// checked in a slot of its own, one thread a run, as the sweep below does.
/// INVARIANCE_ONLY keeps the changes whose name holds it.
#[test]
fn a_line_spelt_otherwise_leaves_the_record_as_it_was() {
    env::set_var("PARLEY_THREADS", "1");
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let clean = Memory::copy(&Disk::new(root), &["corpus", "proofs", "tests"]).unwrap();
    let before = checked(&clean).unwrap_or_else(|out| panic!("{}", out.printed));
    let context = Context::new(
        corpus(&clean).expect("the corpus reads"),
        checker::obtained_there(&clean).expect("the corpus reads"),
        checker::bound_there(&clean).expect("the corpus reads"),
        checker::said_once_there(&clean).expect("the corpus reads"),
        checker::needed_there(&clean, SLOTS).expect("the corpus reads"),
        checker::conditioned_there(&clean).expect("the corpus reads"),
    );
    let only = env::var("INVARIANCE_ONLY").ok();
    let changes: Vec<Change> = changes()
        .into_iter()
        .filter(|c| matches!(c.rewrite, Rewrite::Line(_)))
        .filter(|c| only.as_ref().is_none_or(|o| c.name.contains(o.as_str())))
        .collect();
    // Each change's corpus and the requires lines it rewrote, worked out
    // here, since the clean record is read on this thread alone.
    let work: Vec<ChangeRecords> = changes
        .iter()
        .map(|change| {
            let done = changed(&clean, &context, change);
            let thms = corpus(&done.tree)
                .expect("the changed corpus reads")
                .theorems;
            let rewritten = thms
                .iter()
                .filter(|t| done.files.contains(&t.path))
                .map(|t| (t.qualified(), rewritten_requires(&before, t)))
                .collect();
            ChangeRecords { done, rewritten }
        })
        .collect();
    // The checks, which are the work, in the slots.
    let now: Vec<BTreeMap<String, String>> =
        in_order_slots(SLOTS, &work, || (), |_, w| records_now(w));
    let mut compared = 0;
    let mut differ = Vec::new();
    for ((change, w), now) in changes.iter().zip(&work).zip(&now) {
        for (name, now) in now {
            let rewritten = &w.rewritten[name];
            let omitted = |at: &str| rewritten.contains(at);
            // What the rewrite turns round, the record before it must read
            // the other way round to be what the record after it reads.
            let flipped = |at: &str| change.turns_facing() && rewritten.contains(at);
            let was = record::printed_but(
                &before,
                name,
                &record::RequiresRewrite {
                    omitted: &omitted,
                    flipped: &flipped,
                },
            );
            compared += 1;
            if was != *now {
                differ.push(format!(
                    "{} | {name}\n--- was\n{was}--- now\n{now}",
                    change.name
                ));
            }
        }
    }
    // A test over nothing says nothing.
    assert!(
        only.is_some() || compared > 100,
        "only {compared} records were compared"
    );
    assert!(differ.is_empty(), "{}", differ.join("\n"));
}

/// One change's corpus, and for each theorem of a file it changed, the
/// requires lines it rewrote (`rewritten_requires`).
struct ChangeRecords {
    done: Changed,
    rewritten: BTreeMap<String, BTreeSet<String>>,
}

/// The record of each theorem of a file the change rewrote, by its
/// qualified name, its rewritten requires lines' citations left out.
fn records_now(w: &ChangeRecords) -> BTreeMap<String, String> {
    let after = checked(&w.done.tree).unwrap_or_else(|out| panic!("{}", out.printed));
    w.rewritten
        .iter()
        .map(|(name, rewritten)| {
            let omitted = |at: &str| rewritten.contains(at);
            let now = record::printed_but(
                &after,
                name,
                &record::RequiresRewrite {
                    omitted: &omitted,
                    flipped: &|_| false,
                },
            );
            (name.clone(), now)
        })
        .collect()
}

/// The requires lines of `after` whose fact is written otherwise than in
/// the same theorem as `before` read it, by their place in their step,
/// `requires line 1 of step 2`, or under a `let` or an `assume` by their
/// line, `requires line on line 272`.
fn rewritten_requires(before: &CheckedCorpus, after: &Theorem) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let Some(was) = before
        .corpus
        .theorems
        .iter()
        .find(|t| t.qualified() == after.qualified())
    else {
        return out;
    };
    for (old, new) in was.steps.iter().zip(&after.steps) {
        let pairs = old
            .requires
            .iter()
            .zip(&new.requires)
            .chain(old.requires_within.iter().zip(&new.requires_within));
        for (a, b) in pairs {
            if a.fact.text() != b.fact.text() {
                out.insert(record::requires_at(after, b.line));
            }
        }
    }
    for (a, b) in was.unstepped_requires().zip(after.unstepped_requires()) {
        if a.fact.text() != b.fact.text() {
            out.insert(record::requires_at(after, b.line));
        }
    }
    out
}

/// What the Lean build makes of a changed corpus, and what is its own to
/// answer for.
struct LeanOf {
    made: Made,
    /// The files it writes otherwise than the corpus's are.
    differ: BTreeSet<String>,
    /// Everything the build fails on (`Made::failures`), but for a theorem
    /// the checker refuses, which is the checker's break, and one that cites
    /// another not written, which is that one's.
    failures: Vec<String>,
}

/// The Lean of a changed corpus, the files alone kept that differ from
/// `base`'s. The modules of what the table does not answer are not among a
/// file's imports: `LeanOf::modules` has them once Lean is asked.
fn lean_of(
    tree: &Memory,
    table: &ModuleTable,
    base: &IndexMap<String, String>,
) -> LeanOf {
    let front = changed_front(tree, &|_| true)
        .unwrap_or_else(|out| panic!("the changed corpus reads:\n{}", out.printed));
    let mut made = lean::make(&front.checked, table).expect("the Lean is made");
    let refused = |name: &str| {
        let record = front.checked.theorems.get(name);
        record.is_none_or(|r| !r.problems.is_empty())
    };
    let failures = made
        .failures()
        .iter()
        .filter(|f| !f.after && !refused(&f.name))
        .map(Failure::said)
        .collect();
    let differ: BTreeSet<String> = made
        .files
        .iter()
        .filter(|(path, _)| path.starts_with("lean/Parley/"))
        .filter(|(path, text)| base.get(*path) != Some(*text))
        .map(|(path, _)| path.clone())
        .collect();
    made.keep_only(&differ);
    LeanOf {
        made,
        differ,
        failures,
    }
}

impl LeanOf {
    /// The modules of what its files write that the table did not answer
    /// when they were written, as `table` answers it since. What Lean does
    /// not read fails the build.
    fn modules(&mut self, table: &ModuleTable) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for lookup in &self.made.unanswered {
            match table.answers.get(lookup) {
                Some(Answer::Modules(modules)) => out.extend(modules.iter().cloned()),
                Some(Answer::Unread(why)) => self
                    .failures
                    .push(format!("Lean does not read `{}`: {why}", lookup.key())),
                None => panic!("Lean gave no answer for `{}`", lookup.key()),
            }
        }
        out
    }
}

/// A rewritten proof is one Lean accepts as well: the build of a changed
/// corpus fails on nothing (`Made::failures`), and Lean accepts each file written otherwise than the
/// corpus's is. A change's files are joined and read by one run of Lean
/// (`lean_joined`), one change at a time, since a run holds several GB.
/// INVARIANCE_ONLY keeps the changes whose name holds it, and
/// INVARIANCE_DUMP keeps each joined text and what Lean said of it.
#[test]
fn a_rewritten_proof_is_one_lean_accepts() {
    // As the sweep over Metamath, which runs the checker in each slot too.
    env::set_var("PARLEY_THREADS", "1");
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    lean_gate::compiled(root, SLOTS).unwrap_or_else(|why| panic!("{why}"));
    let clean = Memory::copy(&Disk::new(root), &["corpus", "proofs", "tests"]).unwrap();
    let mut table = ModuleTable::read(&Disk::new(root)).expect("the table");
    let base = lean_of(&clean, &table, &IndexMap::new()).made.files;
    let only = env::var("INVARIANCE_ONLY").ok();
    let changes: Vec<Change> = changes()
        .into_iter()
        .filter(|c| only.as_ref().is_none_or(|o| c.name.contains(o.as_str())))
        .collect();
    let context = Context::new(
        corpus(&clean).expect("the corpus reads"),
        checker::obtained_there(&clean).expect("the corpus reads"),
        checker::bound_there(&clean).expect("the corpus reads"),
        checker::said_once_there(&clean).expect("the corpus reads"),
        checker::needed_there(&clean, SLOTS).expect("the corpus reads"),
        checker::conditioned_there(&clean).expect("the corpus reads"),
    );
    let trees: Vec<Memory> = changes
        .iter()
        .map(|c| changed(&clean, &context, c).tree)
        .collect();
    let mut written: Vec<LeanOf> =
        in_order_slots(SLOTS, &trees, || (), |_, tree| lean_of(tree, &table, &base));
    // A run of Lean holds several GB, and the changed corpora as much.
    drop(trees);
    drop(context);
    let asked: BTreeSet<Lookup> = written
        .iter()
        .flat_map(|lean| lean.made.unanswered.iter().cloned())
        .collect();
    if !asked.is_empty() {
        table.ask(root, &asked, SLOTS).expect("Lean answers");
    }
    let dump = env::var("INVARIANCE_DUMP").ok();
    let mut breaks: Vec<String> = Vec::new();
    for (change, lean) in changes.iter().zip(&mut written) {
        let modules = lean.modules(&table);
        let refused = match lean.differ.is_empty() {
            true => Vec::new(),
            false => {
                let (made, differ) = (&lean.made, &lean.differ);
                let run =
                    lean_gate::accepted_joined(root, made, differ, &modules, SLOTS)
                        .unwrap_or_else(|why| panic!("{}: {why}", change.name));
                if let Some(dir) = &dump {
                    let at = Path::new(dir).join(change.name.replace(' ', "-"));
                    fs::create_dir_all(&at).unwrap();
                    fs::write(at.join("joined.lean"), &run.text).unwrap();
                    fs::write(at.join("said"), &run.output).unwrap();
                }
                run.refused
            }
        };
        println!(
            "{}: {} files read, {} refusals, {} build failures",
            change.name,
            lean.differ.len(),
            refused.len(),
            lean.failures.len()
        );
        for (stage, said) in [("write", &lean.failures), ("lean", &refused)] {
            let found = said.iter();
            breaks.extend(found.map(|s| format!("{} | {stage} | {s}", change.name)));
        }
    }
    assert!(breaks.is_empty(), "breaks:\n{}", breaks.join("\n"));
}

#[test]
fn a_proof_means_what_it_says_however_it_spells_it() {
    // Each checker run's front end prepares the whole corpus once per worker
    // thread (`checker::front_worker`), and this test runs the checker on
    // every changed corpus in each of its slots, round after round, so the
    // threads multiply: on 8 threads a run went past 81 minutes where one
    // thread takes about 15. One thread a run until the front end prepares
    // the corpus once and shares it among its workers, which is the fix this
    // stands in for.
    env::set_var("PARLEY_THREADS", "1");
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let clean = Memory::copy(&Disk::new(root), &["corpus", "proofs", "tests"]).unwrap();
    let base = checker::run(&clean);
    assert!(
        base.printed.contains("\n0 problem(s)\n"),
        "the corpus is not clean, so a change proves nothing:\n{}",
        base.printed
    );
    // INVARIANCE_ONLY keeps the changes whose name holds it, to work on one
    // change; the known breaks are then those of the changes kept.
    let only = env::var("INVARIANCE_ONLY").ok();
    let changes: Vec<Change> = changes()
        .into_iter()
        .filter(|c| only.as_ref().is_none_or(|o| c.name.contains(o.as_str())))
        .collect();
    let context = Context::new(
        corpus(&clean).expect("the corpus reads"),
        checker::obtained_there(&clean).expect("the corpus reads"),
        checker::bound_there(&clean).expect("the corpus reads"),
        checker::said_once_there(&clean).expect("the corpus reads"),
        checker::needed_there(&clean, SLOTS).expect("the corpus reads"),
        checker::conditioned_there(&clean).expect("the corpus reads"),
    );
    let trees: Vec<Changed> = changes
        .iter()
        .map(|c| changed(&clean, &context, c))
        .collect();
    let mut found: BTreeSet<String> = BTreeSet::new();
    // What the checker says of each changed corpus.
    let checked: Vec<String> = in_order_slots(
        SLOTS,
        &trees,
        || (),
        |_, done| match changed_front(&done.tree, &|_| true) {
            Ok(front) => front.said().printed,
            Err(out) => out.printed,
        },
    );
    for ((change, done), said) in changes.iter().zip(&trees).zip(&checked) {
        println!(
            "{}: {} lines in {} files, {} theorems changed, {} left alone",
            change.name,
            done.lines,
            done.files.len(),
            done.theorems.len(),
            done.declined.len()
        );
        for d in &done.declined {
            println!("    left alone {}: {}", d.theorem, d.why);
        }
        assert!(done.lines > 0, "{} changes no line", change.name);
        for line in said.lines().filter(|l| l.contains(".proof:")) {
            found.insert(format!("{} | check | {line}", change.name));
        }
    }
    // Every theorem of a changed file, elaborated against set.mm read once.
    // A thread has a library of its own on what was read, and reads each
    // changed corpus it is asked a theorem of once.
    // Each with the theorems of the same change it cites, which are built
    // first, as the build builds what a theorem cites before it: a theorem a
    // change wrote, a lemma lifted out of a block, has no file until then.
    let mut work: Vec<(usize, String, Vec<String>)> = Vec::new();
    for (i, done) in trees.iter().enumerate() {
        let thms = corpus(&done.tree)
            .expect("the changed corpus reads")
            .theorems;
        let changed: BTreeSet<String> = thms
            .iter()
            .filter(|t| done.files.contains(&t.path))
            .map(|t| t.qualified())
            .collect();
        for thm in &thms {
            if done.files.contains(&thm.path) {
                let cites: Vec<String> = cited_items(thm)
                    .into_iter()
                    .map(|(c, _)| c)
                    .filter(|c| changed.contains(c) && *c != thm.qualified())
                    .collect();
                work.push((i, thm.qualified(), cites));
            }
        }
    }
    let read = library(root, None)
        .expect(
            "set.mm is found: say where it is with SET_MM, or leave a copy at the root",
        )
        .shared();
    // What each change built, verified as the gate verifies the tree: every
    // file the tree holds, each built one in place of the one committed.
    // Only a change that built some file otherwise than it is committed is
    // verified, since the committed files are the gate's to verify.
    let mut made: Vec<BTreeMap<String, String>> =
        trees.iter().map(|_| BTreeMap::new()).collect();
    let mut finished: Vec<BTreeSet<String>> =
        trees.iter().map(|_| BTreeSet::new()).collect();
    let mut pending: Vec<&(usize, String, Vec<String>)> = work.iter().collect();
    while !pending.is_empty() {
        let mut ready: Vec<&(usize, String, Vec<String>)> = pending
            .iter()
            .copied()
            .filter(|(i, _, cites)| cites.iter().all(|c| finished[*i].contains(c)))
            .collect();
        // Theorems citing each other round about are built as they stand.
        if ready.is_empty() {
            ready = pending.clone();
        }
        pending.retain(|w| !ready.contains(w));
        // Each change's tree with what it has built so far, where this round
        // builds any of it.
        let overlays: Vec<Option<Memory>> = trees
            .iter()
            .zip(&made)
            .enumerate()
            .map(|(i, (t, m))| {
                if !ready.iter().any(|(j, _, _)| *j == i) {
                    return None;
                }
                let mut o = Overlay::new(&t.tree);
                for (path, text) in m {
                    o.write(path, text.clone().into_bytes());
                }
                Some(Memory::copy(&o, &["corpus", "proofs", "tests"]).unwrap())
            })
            .collect();
        let jobs: Vec<(usize, String)> =
            ready.iter().map(|(i, n, _)| (*i, n.clone())).collect();
        let built = in_order_slots(
            SLOTS,
            &jobs,
            || (Library::new(Arc::clone(&read)), BTreeMap::new()),
            |(lib, loaded): &mut (Library, BTreeMap<usize, Loaded>), (i, name)| {
                let tree = loaded.entry(*i).or_insert_with(|| {
                    let overlay =
                        overlays[*i].as_ref().expect("a tree this round builds");
                    Loaded::with_checked(overlay, round_checked(overlay, *i, &jobs))
                });
                tree.elaborate(name, lib, Options::default())
                    .map(|e| e.text)
                    .map_err(|p| format!("{} | elaborate | {p}", changes[*i].name))
            },
        );
        for ((i, name), result) in jobs.iter().zip(built) {
            finished[*i].insert(name.clone());
            match result {
                Ok(text) => {
                    let path = path_of(name);
                    if trees[*i].tree.read_text(&path).ok().as_deref()
                        != Some(text.as_str())
                    {
                        made[*i].insert(path, text);
                    }
                }
                Err(broke) => {
                    found.insert(broke);
                }
            }
        }
    }
    let libraries = Libraries::read_verifying_often(
        &where_set_mm(None, root)
            .expect("set.mm is found: say where it is with SET_MM"),
    )
    .expect("set.mm reads");
    // A few at a time: each verification runs on every core already, and
    // holds a copy of set.mm of its own.
    let to_verify: Vec<usize> =
        (0..trees.len()).filter(|&i| !made[i].is_empty()).collect();
    let verdicts = in_order_slots(
        VERIFYING,
        &to_verify,
        || (),
        |_, &i| {
            let mut tree = Overlay::new(&trees[i].tree);
            for (path, text) in &made[i] {
                tree.write(path, text.clone().into_bytes());
            }
            let every = verified(&corpus(&tree).expect("the changed corpus reads"));
            verify::run(&tree, &every, Some(&libraries))
        },
    );
    for (&i, said) in to_verify.iter().zip(verdicts) {
        println!(
            "{}: {} files built otherwise, verified",
            changes[i].name,
            made[i].len()
        );
        if !said.green() {
            found.insert(format!(
                "{} | verify | {}",
                changes[i].name,
                said.printed.trim().replace('\n', " | ")
            ));
        }
    }
    let known: BTreeSet<String> = KNOWN
        .iter()
        .filter(|k| {
            changes
                .iter()
                .any(|c| k.starts_with(&format!("{} |", c.name)))
        })
        .map(|s| s.to_string())
        .collect();
    let new: Vec<&String> = found.difference(&known).collect();
    let gone: Vec<&String> = known.difference(&found).collect();
    println!("{} theorems elaborated, {} breaks", work.len(), found.len());
    assert!(
        new.is_empty() && gone.is_empty(),
        "breaks not known:\n{}\n\nknown breaks no longer found:\n{}",
        new.iter()
            .map(|s| s.as_str())
            .collect::<Vec<_>>()
            .join("\n"),
        gone.iter()
            .map(|s| s.as_str())
            .collect::<Vec<_>>()
            .join("\n")
    );
}
