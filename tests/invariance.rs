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

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::Arc;
use std::time::Instant;
use std::{env, fs};

use indexmap::IndexMap;
use parley::checker::{checked, CheckedCorpus};
use parley::corpus::proof::cited_items;
use parley::corpus::{corpus, module_of, Corpus};
use parley::lean::doc::file::Lookup;
use parley::lean::modules::{Answer, ModuleTable};
use parley::lean::names::{self, path_of_module};
use parley::metamath::where_set_mm;
use parley::source::{Disk, Memory, Overlay, Source};
use parley::threads::in_order_slots;
use parley::tools::build::lean::{self, Failure, Made};
use parley::tools::build::metamath::Artifact;
use parley::tools::build::{
    artifacts, made_in_waves, unmeasured, Libraries, MadeAs, Shared,
};
use parley::tools::{lean_gate, verify};

use parley::checker;
use parley::corpus::{skeleton, Head, Theorem};
use rewrites::{Context, Declined, Facts, Rewritten};
use shared::included;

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
struct Changed<'a> {
    /// The committed tree with the files the change rewrote.
    tree: Overlay<'a>,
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

/// A changed corpus read and checked, the theorems `wanted` names, as
/// `parley check` reads it but for whether a pair naming a letter for
/// itself does work (`PairsAsked::No`). That is how the page is written,
/// and it turns on what the rest of a step spells out: an obtain needs `F
/// := F` where the step claiming its "there is" finds F from its claim,
/// through N := deg(F). A change spells a proof otherwise and means the
/// same, so what it means is what is asked of it.
fn changed_front(
    tree: &dyn Source,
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

fn changed<'a>(clean: &'a Memory, context: &Context, change: &Change) -> Changed<'a> {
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
    Changed {
        tree,
        files,
        lines,
        theorems,
        declined,
    }
}

/// The text of a tree's proof files: each theorem's own lines, by its full
/// name, and each file's lines outside every theorem, by its path.
struct Lines {
    theorems: BTreeMap<String, String>,
    outside: BTreeMap<String, String>,
}

impl Lines {
    /// Those of `tree`, whose corpus is `read`.
    fn of(tree: &dyn Source, read: &Corpus) -> Lines {
        let mut by_file: BTreeMap<&str, Vec<&Theorem>> = BTreeMap::new();
        for scope in &read.scopes {
            by_file.insert(&scope.path, Vec::new());
        }
        for thm in &read.theorems {
            by_file.entry(&thm.path).or_default().push(thm);
        }
        let mut out = Lines {
            theorems: BTreeMap::new(),
            outside: BTreeMap::new(),
        };
        for (path, thms) in by_file {
            let text = tree.read_text(path).expect("a proof file reads");
            let mut outside = String::new();
            for (i, line) in text.lines().enumerate() {
                let own = thms.iter().find(|t| t.owns_line(i + 1));
                let into = match own {
                    Some(thm) => out.theorems.entry(thm.qualified()).or_default(),
                    None if line.trim().is_empty() => continue,
                    None => &mut outside,
                };
                into.push_str(line);
                into.push('\n');
            }
            out.outside.insert(path.to_string(), outside);
        }
        out
    }
}

/// What a change can reach. Every other theorem is checked and built from
/// the text it is committed with, so it comes to what the committed corpus's
/// check and builds made of it.
/// Its Lean file alone may differ, in the names the writer gives requires
/// lines by their line on the page, `r451_1`, where lines above it moved.
struct Reached {
    /// The theorems whose own lines it changed, or a line of their file
    /// outside every theorem, or of a file theirs imports from; and each
    /// theorem citing one of those, through others too.
    theorems: BTreeSet<String>,
    /// Those and the theorems they cite, through others too, which the Lean
    /// writer reads to write them.
    read: BTreeSet<String>,
}

/// The theorems of the corpus each theorem cites, by full name, a record a
/// build proves by a Parley proof standing for that proof.
fn citations(read: &Corpus) -> BTreeMap<String, BTreeSet<String>> {
    let ours: BTreeSet<String> = read.theorems.iter().map(|t| t.qualified()).collect();
    let mut proofs: BTreeMap<String, Vec<&str>> = BTreeMap::new();
    for record in &read.records {
        proofs
            .entry(record.qualified())
            .or_default()
            .extend(record.parley_proofs());
    }
    let mut out = BTreeMap::new();
    for thm in &read.theorems {
        let mut cites = BTreeSet::new();
        for (full, _) in cited_items(thm) {
            let named = proofs.get(&full).into_iter().flatten();
            cites.extend(named.map(|p| p.to_string()));
            cites.insert(full);
        }
        cites.retain(|c| ours.contains(c));
        out.insert(thm.qualified(), cites);
    }
    out
}

/// What the change that wrote `tree` reaches, `clean` being the committed
/// corpus's lines.
fn reached(clean: &Lines, tree: &dyn Source) -> Reached {
    let read = corpus(tree).expect("the changed corpus reads");
    let now = Lines::of(tree, &read);
    // The files whose own defines or imports changed, and those importing
    // from them.
    let mut files: BTreeSet<&str> = now
        .outside
        .iter()
        .filter(|(path, text)| clean.outside.get(*path) != Some(*text))
        .map(|(path, _)| path.as_str())
        .collect();
    loop {
        let from = |module: &str| files.iter().any(|f| module_of(f) == module);
        let more: Vec<&str> = read
            .scopes
            .iter()
            .filter(|s| !files.contains(s.path.as_str()))
            .filter(|s| {
                s.imports.iter().any(|i| from(&i.module))
                    || s.items.iter().any(|i| from(&i.module))
            })
            .map(|s| s.path.as_str())
            .collect();
        if more.is_empty() {
            break;
        }
        files.extend(more);
    }
    let mut theorems: BTreeSet<String> = read
        .theorems
        .iter()
        .filter(|t| {
            let name = t.qualified();
            files.contains(t.path.as_str())
                || clean.theorems.get(&name) != now.theorems.get(&name)
        })
        .map(|t| t.qualified())
        .collect();
    let cites = citations(&read);
    loop {
        let more: Vec<String> = cites
            .iter()
            .filter(|(name, cited)| {
                !theorems.contains(*name) && !cited.is_disjoint(&theorems)
            })
            .map(|(name, _)| name.clone())
            .collect();
        if more.is_empty() {
            break;
        }
        theorems.extend(more);
    }
    let mut below = theorems.clone();
    let mut todo: Vec<String> = theorems.iter().cloned().collect();
    while let Some(name) = todo.pop() {
        for cited in cites.get(&name).into_iter().flatten() {
            if below.insert(cited.clone()) {
                todo.push(cited.clone());
            }
        }
    }
    Reached {
        theorems,
        read: below,
    }
}

/// The requires lines of `after` whose fact is written otherwise than in
/// the same theorem as `before` read it, by their place in their step,
/// `requires line 1 of step 2`, or under a `let` or an `assume` by their
/// line, `requires line on line 272`.
fn rewritten_requires(before: &Corpus, after: &Theorem) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let Some(was) = before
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

/// The Lean of a changed corpus as `checked` read it, the files alone kept
/// that differ from `base`'s. The modules of what the table does not answer
/// are not among a file's imports: `LeanOf::modules` has them once Lean is
/// asked. Each theorem of `reached` is written, or is among the failures.
fn lean_of(
    checked: &CheckedCorpus,
    reached: &BTreeSet<String>,
    table: &ModuleTable,
    base: &IndexMap<String, String>,
) -> LeanOf {
    let mut made = lean::make(checked, table).expect("the Lean is made");
    let refused = |name: &str| {
        let record = checked.theorems.get(name);
        record.is_none_or(|r| !r.problems.is_empty())
    };
    let mut failures: Vec<String> = made
        .failures()
        .iter()
        .filter(|f| !f.after && !refused(&f.name))
        .map(Failure::said)
        .collect();
    // One not written after another is answered for by that one's failure,
    // the writer's or the checker's; where there is none, it was lost.
    let answered = !failures.is_empty() || reached.iter().any(|n| refused(n));
    let lost = reached.iter().filter(|name| {
        !answered
            && !made
                .files
                .contains_key(&path_of_module(&names::module_of(name)))
    });
    failures.extend(lost.map(|name| format!("{name}: no Lean file was written")));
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

/// A change's corpus, and what the change reaches in it.
struct Work<'a> {
    done: Changed<'a>,
    reached: Reached,
    /// Of a change to single lines, the requires lines it rewrote in each
    /// theorem it reaches (`rewritten_requires`); None for any other.
    rewritten: Option<BTreeMap<String, BTreeSet<String>>>,
    /// Whether the change turns equations round (`Change::turns_facing`).
    turns_facing: bool,
}

/// What a changed corpus came to.
struct Outcome {
    /// Each problem the checker finds, and each theorem the Metamath build
    /// does not build.
    breaks: Vec<String>,
    /// Each file the Metamath build makes otherwise than it is committed.
    metamath: BTreeMap<String, String>,
    /// Those files and every file they include, and as much for each
    /// theorem reached whose file is as it was: what is verified.
    to_verify: BTreeSet<String>,
    lean: LeanOf,
    /// The record of each theorem reached, by its full name, where the
    /// change is one to single lines (`Work::rewritten`).
    records: BTreeMap<String, String>,
}

/// What every changed corpus is checked and built against.
struct Base<'a> {
    clean: &'a Memory,
    libraries: &'a Libraries,
    table: &'a ModuleTable,
    /// The Lean files of the committed corpus.
    lean: &'a IndexMap<String, String>,
}

/// The changed corpus of `work` checked once, and both backends' files built
/// from that one check, for the theorems the change reaches.
fn outcome(base: &Base<'_>, work: &Work<'_>) -> Outcome {
    let tree = &work.done.tree;
    let reached = &work.reached;
    let wanted = |thm: &Theorem| reached.read.contains(&thm.qualified());
    let front = changed_front(tree, &wanted)
        .unwrap_or_else(|out| panic!("the changed corpus reads:\n{}", out.printed));
    let mut breaks: Vec<String> = front
        .said()
        .printed
        .lines()
        .filter(|l| l.contains(".proof:"))
        .map(|l| format!("check | {l}"))
        .collect();
    let every = artifacts(&front.checked.corpus);
    let asked: Vec<&Artifact> = every
        .iter()
        .filter(|a| reached.theorems.contains(&a.name))
        .collect();
    let shared = Shared::of(tree, &front.checked, base.libraries);
    let mut metamath = BTreeMap::new();
    let ordered = made_in_waves(&shared, &asked, unmeasured, |artifact, made| {
        match made {
            MadeAs::Made { text, .. } => {
                let path = artifact.path();
                if tree.read_text(&path).ok().as_ref() != Some(text) {
                    metamath.insert(path, text.clone());
                }
                true
            }
            MadeAs::Failed(problem) => {
                breaks.push(format!("elaborate | {problem}"));
                false
            }
            // What it waits on is a break of its own.
            MadeAs::After { .. } => false,
        }
    });
    if let Err(problem) = ordered {
        breaks.push(format!("elaborate | {problem}"));
    }
    let mut to_verify = BTreeSet::new();
    if !metamath.is_empty() {
        let built = built_over(base.clean, &metamath);
        for artifact in &asked {
            let path = artifact.path();
            // One not built is said above, and has no file.
            if let Ok(text) = built.read_text(&path) {
                if !to_verify.contains(&path) {
                    to_verify.extend(included(&built, &path, &text));
                }
            }
        }
    }
    let records = work.rewritten.iter().flatten().map(|(name, rewritten)| {
        let omitted = |at: &str| rewritten.contains(at);
        let rewrite = record::RequiresRewrite {
            omitted: &omitted,
            flipped: &|_| false,
            either_way: work.turns_facing,
        };
        let now = record::printed_but(&front.checked, name, &rewrite);
        (name.clone(), now)
    });
    Outcome {
        records: records.collect(),
        lean: lean_of(&front.checked, &reached.theorems, base.table, base.lean),
        breaks,
        metamath,
        to_verify,
    }
}

/// The committed tree with the files a change built in it.
fn built_over<'a>(clean: &'a Memory, made: &BTreeMap<String, String>) -> Overlay<'a> {
    let mut tree = Overlay::new(clean);
    for (path, text) in made {
        tree.write(path, text.clone().into_bytes());
    }
    tree
}

/// The records of a change to single lines that are not what the corpus
/// had, in `before`. A rewrite that changes only how a line is spelt leaves
/// what the checker hands the build as it was: each theorem has the record
/// it had (`record::printed_but`), so the build is handed one meaning
/// however a line spells it. A requires line the rewrite changed may be read
/// under another binding that fits it as well, `triangle` at the points of
/// an equation turned round, so its own citation is left out.
fn records_changed(
    before: &CheckedCorpus,
    work: &Work<'_>,
    now: &BTreeMap<String, String>,
) -> Vec<String> {
    let mut out = Vec::new();
    for (name, rewritten) in work.rewritten.iter().flatten() {
        let omitted = |at: &str| rewritten.contains(at);
        // What the rewrite turns round, the record before it must read the
        // other way round to be what the record after it reads.
        let flipped = |at: &str| work.turns_facing && rewritten.contains(at);
        let rewrite = record::RequiresRewrite {
            omitted: &omitted,
            flipped: &flipped,
            either_way: work.turns_facing,
        };
        let was = record::printed_but(before, name, &rewrite);
        if was != now[name] {
            out.push(format!(
                "record | {name}\n--- was\n{was}--- now\n{}",
                now[name]
            ));
        }
    }
    out
}

/// What Lean says of the files a change wrote otherwise than the corpus's
/// are, joined and read by one run (`lean_joined`): each it refuses, and
/// each the writer could not write. INVARIANCE_DUMP keeps the joined text
/// and what Lean said of it.
fn lean_breaks(
    root: &Path,
    change: &Change,
    lean: &mut LeanOf,
    table: &ModuleTable,
) -> Vec<String> {
    let modules = lean.modules(table);
    let mut refused = Vec::new();
    if !lean.differ.is_empty() {
        let run =
            lean_gate::accepted_joined(root, &lean.made, &lean.differ, &modules, SLOTS)
                .unwrap_or_else(|why| panic!("{}: {why}", change.name));
        if let Ok(dir) = env::var("INVARIANCE_DUMP") {
            let at = Path::new(&dir).join(change.name.replace(' ', "-"));
            fs::create_dir_all(&at).unwrap();
            fs::write(at.join("joined.lean"), &run.text).unwrap();
            fs::write(at.join("said"), &run.output).unwrap();
        }
        refused = run.refused;
    }
    let unwritten = lean.failures.iter().map(|s| format!("write | {s}"));
    unwritten
        .chain(refused.iter().map(|s| format!("lean | {s}")))
        .collect()
}

/// A proof respelt means what it said, to the checker and to both backends:
/// the corpus as each change rewrites it checks with no problem; each
/// theorem elaborates, and what it elaborates to verifies; the Lean build
/// fails on nothing, and Lean accepts each file written otherwise than the
/// corpus's; and a change to single lines leaves the checker's records as
/// they were (`records_changed`).
///
/// A changed corpus is checked once, and only for the theorems the change
/// reaches (`Reached`): the rest is what the committed corpus's own check
/// and builds answer for. INVARIANCE_ONLY keeps the changes whose name holds
/// it, or one of the names it lists between bars, to work on those changes;
/// the known breaks are then those of the changes kept.
#[test]
fn a_proof_means_what_it_says_however_it_spells_it() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let began = Instant::now();
    let stage = |what: &str| println!("{what}: {}s", began.elapsed().as_secs());
    // The committed corpus is checked and written alone, on every thread.
    env::set_var("PARLEY_THREADS", SLOTS.to_string());
    lean_gate::compiled(root, SLOTS).unwrap_or_else(|why| panic!("{why}"));
    let clean = Memory::copy(&Disk::new(root), &["corpus", "proofs", "tests"]).unwrap();
    let before = checked(&clean).unwrap_or_else(|out| panic!("{}", out.printed));
    let problems: Vec<String> = before
        .theorems
        .values()
        .flat_map(|r| r.problems.iter().map(|p| p.to_string()))
        .collect();
    assert!(
        problems.is_empty(),
        "the corpus is not clean, so a change proves nothing:\n{}",
        problems.join("\n")
    );
    let mut table = ModuleTable::read(&Disk::new(root)).expect("the table");
    let written = lean::make(&before, &table).expect("the Lean is made").files;
    let facts = Arc::new(Facts::of(&clean, SLOTS));
    stage("the committed corpus read");
    let only = env::var("INVARIANCE_ONLY").ok();
    let changes: Vec<Change> = changes()
        .into_iter()
        .filter(|c| {
            only.as_ref()
                .is_none_or(|o| o.split('|').any(|one| c.name.contains(one)))
        })
        .collect();
    // From here a slot holds one changed corpus, on one thread.
    env::set_var("PARLEY_THREADS", "1");
    let lines = Lines::of(&clean, &before.corpus);
    let committed = &before.corpus;
    let work: Vec<Work<'_>> = in_order_slots(
        SLOTS,
        &changes,
        || Context::new(&facts),
        |context, change| {
            let done = changed(&clean, context, change);
            let reached = reached(&lines, &done.tree);
            let rewritten = matches!(change.rewrite, Rewrite::Line(_)).then(|| {
                corpus(&done.tree)
                    .expect("the changed corpus reads")
                    .theorems
                    .iter()
                    .filter(|t| reached.theorems.contains(&t.qualified()))
                    .map(|t| (t.qualified(), rewritten_requires(committed, t)))
                    .collect()
            });
            Work {
                done,
                reached,
                rewritten,
                turns_facing: change.turns_facing(),
            }
        },
    );
    stage("the corpus respelt");
    let libraries = Libraries::read_verifying_often(
        &where_set_mm(None, root)
            .expect("set.mm is found: say where it is with SET_MM"),
    )
    .expect("set.mm reads");
    let base = Base {
        clean: &clean,
        libraries: &libraries,
        table: &table,
        lean: &written,
    };
    // The change that reaches the most first, so that none is left running
    // alone at the end.
    let mut order: Vec<usize> = (0..work.len()).collect();
    order.sort_by_key(|&i| Reverse(work[i].reached.read.len()));
    let came = in_order_slots(SLOTS, &order, || (), |_, &i| outcome(&base, &work[i]));
    let mut outcomes: BTreeMap<usize, Outcome> = order.into_iter().zip(came).collect();
    stage("checked and built");
    let mut found: BTreeSet<String> = BTreeSet::new();
    let mut compared = 0;
    for ((change, w), out) in changes.iter().zip(&work).zip(outcomes.values()) {
        println!(
            "{}: {} lines in {} files, {} theorems reached, {} changed, {} left alone",
            change.name,
            w.done.lines,
            w.done.files.len(),
            w.reached.theorems.len(),
            w.done.theorems.len(),
            w.done.declined.len()
        );
        for d in &w.done.declined {
            println!("    left alone {}: {}", d.theorem, d.why);
        }
        assert!(w.done.lines > 0, "{} changes no line", change.name);
        compared += out.records.len();
        let records = records_changed(&before, w, &out.records);
        let breaks = out.breaks.iter().chain(&records);
        found.extend(breaks.map(|b| format!("{} | {b}", change.name)));
    }
    let theorems: usize = work.iter().map(|w| w.reached.theorems.len()).sum();
    drop(work);
    // A test over nothing says nothing.
    assert!(
        only.is_some() || compared > 100,
        "only {compared} records were compared"
    );
    // A few at a time: each verification holds a copy of set.mm of its own.
    let to_verify: Vec<usize> = outcomes
        .iter()
        .filter(|(_, out)| !out.metamath.is_empty())
        .map(|(&i, _)| i)
        .collect();
    let verdicts = in_order_slots(
        VERIFYING,
        &to_verify,
        || (),
        |_, i| {
            let out = &outcomes[i];
            let every: Vec<String> = out.to_verify.iter().cloned().collect();
            verify::run(&built_over(&clean, &out.metamath), &every, Some(&libraries))
        },
    );
    for (i, said) in to_verify.iter().zip(verdicts) {
        println!(
            "{}: {} files built otherwise, verified",
            changes[*i].name,
            outcomes[i].metamath.len()
        );
        if !said.green() {
            found.insert(format!(
                "{} | verify | {}",
                changes[*i].name,
                said.printed.trim().replace('\n', " | ")
            ));
        }
    }
    stage("verified");
    let asked: BTreeSet<Lookup> = outcomes
        .values()
        .flat_map(|out| out.lean.made.unanswered.iter().cloned())
        .collect();
    if !asked.is_empty() {
        table.ask_kept(root, &asked, SLOTS).expect("Lean answers");
    }
    // One run of Lean at a time, since each holds several GB.
    for (change, out) in changes.iter().zip(outcomes.values_mut()) {
        let breaks = lean_breaks(root, change, &mut out.lean, &table);
        println!(
            "{}: {} Lean files read, {} breaks",
            change.name,
            out.lean.differ.len(),
            breaks.len()
        );
        found.extend(breaks.iter().map(|b| format!("{} | {b}", change.name)));
    }
    stage("read by Lean");
    let known: BTreeSet<String> = KNOWN
        .iter()
        .filter(|k| {
            changes
                .iter()
                .any(|c| k.starts_with(&format!("{} |", c.name)))
        })
        .map(|s| s.to_string())
        .collect();
    let new: Vec<&str> = found.difference(&known).map(String::as_str).collect();
    let gone: Vec<&str> = known.difference(&found).map(String::as_str).collect();
    println!("{theorems} theorems built, {} breaks", found.len());
    assert!(
        new.is_empty() && gone.is_empty(),
        "breaks not known:\n{}\n\nknown breaks no longer found:\n{}",
        new.join("\n"),
        gone.join("\n")
    );
}
