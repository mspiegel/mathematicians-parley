//! `parley build lean`: every theorem of the corpus, written as a Lean file
//! over Mathlib under `lean/`.
//!
//! The build writes three kinds of file. Each module of the library with a
//! record that has a `lean-proof` field becomes `lean/Parley/Items/…`, a theorem
//! for each sentence an item concludes. Each theorem becomes a file of its
//! own, which imports the items and the theorems it cites. A theorem the
//! writer cannot write is a gap, and the build fails, as the Metamath
//! build does on an artifact it cannot make. `lean/Parley.lean` imports them all, so that
//! `lake build` checks exactly what this build made. A generated file the
//! build no longer makes is removed. The Lean bridges, written by hand, are
//! in `corpus/lean-bridges/`, a library of their own that every file
//! imports.
//!
//! The build only writes. The gate asks Lean whether the files prove what
//! they say.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::{fs, iter};

use indexmap::IndexMap;

use super::{write_changed, Written};
use crate::checker::CheckedCorpus;
use crate::corpus::{cited_items, RecordKind};
use crate::formula::Grammar;
use crate::lean::casts;
use crate::lean::congruence::Congruences;
use crate::lean::doc::bridges::BridgeModule;
use crate::lean::doc::file::{Binder, Command, DeclProof, Declarations, Lookup, Parts};
use crate::lean::doc::{BoundForm, ConstRef, Source, Tactic, TermKind};
use crate::lean::expr::Writer;
use crate::lean::items::{declaration, item, items_module, record_of, Item};
use crate::lean::modules::{Answer, ModuleTable, TABLE};
use crate::lean::names::{module_of, path_of_module};
use crate::lean::templates::Templates;
use crate::lean::theorem::{as_item, symbols, theorem, Origin, Sources};
use crate::matching::Context;
use crate::methods::terms::Targets;
use crate::outcome::{Decline, Problem, Route};
use crate::said::Said;
use crate::source::Disk;
use crate::threads;
use crate::threads::threads;
use crate::tools::lean_gate::lake_built;

/// The Lean bridges, a library of their own in `corpus/lean-bridges/`,
/// written by hand: the module importing them all.
pub const LIBRARY: &str = "LeanBridges";

/// What a Lean build makes: each file's path and text, and what could not
/// be written and why.
#[derive(Default)]
pub struct Made {
    /// Each file, by its path from the root of the tree.
    pub files: IndexMap<String, String>,
    /// The modules each file imports, by its path, as its header writes
    /// them.
    pub imports: IndexMap<String, Vec<String>>,
    /// What the files write whose modules the table (`ModuleTable`) does
    /// not have: the files are not whole until Lean is asked.
    pub unanswered: BTreeSet<Lookup>,
    /// Everything the files write whose modules come from the table.
    pub looked_up: BTreeSet<Lookup>,
    /// Each item or theorem that could not be written, and why: a gap of
    /// the Lean writer's.
    gaps: IndexMap<String, String>,
    /// Each theorem or file not built because of a failure, and why: the
    /// checker refuses it, Lean does not read what the writer wrote of it,
    /// or it cites one of those. Every one is found in a run.
    failed: IndexMap<String, String>,
    /// Those of `gaps` and `failed` not written only because what they cite
    /// was not.
    after: BTreeSet<String>,
    /// Each declaration written, by its full Lean name, with the arithmetic
    /// the page writes in its statement, which the gate's read-back
    /// compares with what Lean elaborated.
    pub statements: IndexMap<String, BTreeMap<String, usize>>,
    /// Each theorem's file, by its path, with where on the page each of its
    /// lines was written for.
    pub origins: IndexMap<String, Origins>,
}

/// Why a build fails on a theorem, an item or a file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FailureKind {
    /// The writer cannot write it.
    Unwritten,
    /// It is not built because of another failure: the checker refuses it,
    /// or Lean does not read what was written of it.
    NotBuilt,
}

impl FailureKind {
    /// Every kind, in the order a build says them.
    const ALL: [FailureKind; 2] = [FailureKind::Unwritten, FailureKind::NotBuilt];

    /// What a build says above the failures of this kind.
    fn heading(self) -> &'static str {
        match self {
            FailureKind::Unwritten => {
                "the Lean build cannot write these, which the checker accepts"
            }
            FailureKind::NotBuilt => "not built because of a failure",
        }
    }
}

/// One thing a build fails on (`Made::failures`).
#[derive(Clone, Debug)]
pub struct Failure {
    pub kind: FailureKind,
    /// The theorem, item or file, by its full name.
    pub name: String,
    pub why: String,
    /// Whether it is so only because what it cites is not written.
    pub after: bool,
}

impl Failure {
    /// The failure in one line.
    pub fn said(&self) -> String {
        format!("{}: {}", self.name, self.why)
    }
}

/// `failures` as a build says them, each kind under its heading.
pub fn failures_said(failures: &[Failure]) -> String {
    let mut out = String::new();
    for kind in FailureKind::ALL {
        let of_kind: Vec<&Failure> =
            failures.iter().filter(|f| f.kind == kind).collect();
        if of_kind.is_empty() {
            continue;
        }
        out += &format!("\n{}:\n", kind.heading());
        for f in of_kind {
            out += &format!("  {}\n", f.said());
        }
    }
    out
}

impl Made {
    /// Everything the build fails on, in the order it says them. A build that
    /// has none, and an answer for every lookup (`unanswered`), is good.
    pub fn failures(&self) -> Vec<Failure> {
        let failure = |kind, name: &String, why: &String| Failure {
            kind,
            name: name.clone(),
            why: why.clone(),
            after: self.after.contains(name),
        };
        let gaps = self
            .gaps
            .iter()
            .map(|(name, why)| failure(FailureKind::Unwritten, name, why));
        let failed = self
            .failed
            .iter()
            .map(|(name, why)| failure(FailureKind::NotBuilt, name, why));
        gaps.chain(failed).collect()
    }

    /// What the writer declined of the item or theorem `name`: a gap.
    fn declined(&mut self, name: String, d: &Decline) {
        self.gaps.insert(name, d.reason());
    }

    /// Drops every file but `paths`, with what is kept by a file's path.
    pub fn keep_only(&mut self, paths: &BTreeSet<String>) {
        self.files.retain(|path, _| paths.contains(path));
        self.imports.retain(|path, _| paths.contains(path));
        self.origins.retain(|path, _| paths.contains(path));
    }

    /// The theorem `name` not written because it cites `cited`, which is
    /// not: as `cited` was, failed or a gap.
    fn not_built_after(&mut self, name: String, cited: &str) {
        self.after.insert(name.clone());
        if self.failed.contains_key(cited) {
            self.failed
                .insert(name, format!("it cites {cited}, which was not built"));
        } else {
            self.gaps.insert(
                name,
                format!("it cites {cited}, which the Lean build cannot yet write"),
            );
        }
    }
}

/// Where a theorem's Lean file comes from, line by line.
pub struct Origins {
    /// The theorem, by its full name.
    pub theorem: String,
    /// The proof file it is written in.
    pub page: String,
    /// Each line of the Lean file, from 1, with the place on the page it
    /// was written for.
    pub lines: Vec<Origin>,
}

/// A theorem the build wrote that imports a module it could not write.
struct Unwritten {
    /// The theorem's module.
    module: String,
    /// The theorem, by its full name.
    theorem: String,
    /// The module it imports that was not written.
    import: String,
}

/// The Mathlib every generated file imports besides what its names ask:
/// the whole family of each tactic a step calls, with every extension a
/// goal may need, and the instances those goals are solved with. The table
/// of names (`mathlib_of`) gives a tactic's syntax and a constant's module,
/// but not an instance Lean finds by its type, `Finite ↑{1, 2, 3}` of a
/// listed set, nor an extension `linarith` or `norm_num` runs. These are
/// Mathlib's, so a change to the bridges rebuilds no file for them.
const TACTIC_FAMILIES: &[&str] = &[
    "Mathlib.Tactic.Linarith",
    "Mathlib.Tactic.NormNum",
    "Mathlib.Tactic.Positivity",
    "Mathlib.Tactic.Ring",
    "Mathlib.Data.Int.ModEq",
    "Mathlib.Order.Interval.Finset.Defs",
    "Mathlib.Tactic.FieldSimp",
    "Mathlib.Tactic.Linarith.Frontend",
    "Mathlib.Tactic.Rify",
];

/// The modules of the library a record's own Lean proof names, read when
/// the build reads the record: each bridge module it names, `Counting` for
/// a `LeanBridges.Counting.…`. The proof is Lean text the record gives, so
/// it is read as text.
fn named_in(text: &str) -> BTreeSet<String> {
    let prefix = format!("{LIBRARY}.");
    let mut out = BTreeSet::new();
    for (at, _) in text.match_indices(&prefix) {
        let rest = &text[at + prefix.len()..];
        let subject: String = rest
            .chars()
            .take_while(|c| c.is_alphanumeric() || *c == '_')
            .collect();
        if !subject.is_empty() {
            out.insert(subject);
        }
    }
    out
}

/// The modules of the library a declaration uses: the module of each
/// bridge constant it names, and those a record's own proof names. A file
/// imports no module it does not use, so that a change in one rebuilds
/// only the files that use it.
fn modules_of(decl: &Command) -> BTreeSet<String> {
    let mut out = decl.verbatim_modules();
    out.extend(parts_modules(decl.binders(), &decl.parts()));
    out
}

/// The bridge modules a declaration's binders and parts name.
fn parts_modules(binders: &[Binder], parts: &Parts<'_>) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    // A binder the writer gives as Lean text, a graph's class beside it,
    // names its bridge module in that text.
    for b in binders {
        if let Binder::Typed { text, .. } = b {
            out.extend(named_in(text));
        }
    }
    for t in &parts.terms {
        match &t.kind {
            TermKind::Const(ConstRef {
                source: Source::Bridge(m),
                ..
            }) => {
                out.insert(m.name().to_string());
            }
            // A sum over a set: `norm_cast` moves a cast through it by the
            // bridge's `rat_cast_finsum` and `int_cast_finsum`, which no
            // term names.
            TermKind::Bound {
                form:
                    BoundForm::BigOp {
                        product: false,
                        finite: true,
                        ..
                    },
                ..
            } => {
                out.insert(BridgeModule::Sums.name().to_string());
            }
            _ => {}
        }
    }
    // A tactic a bridge defines names its module too.
    for t in &parts.tactics {
        if let Tactic::Call { tactic, .. } = t {
            if let Source::Bridge(m) = tactic.source() {
                out.insert(m.name().to_string());
            }
        }
    }
    out
}

/// The modules of the generated library a declaration's terms name.
fn item_modules(parts: &Parts<'_>) -> BTreeSet<String> {
    parts
        .terms
        .iter()
        .filter_map(|t| match &t.kind {
            TermKind::Const(ConstRef {
                source: Source::Item(m),
                ..
            }) => Some(m.clone()),
            _ => None,
        })
        .collect()
}

/// The modules in an order where each comes after the generated modules it
/// names; modules naming one another in a ring, which Lean cannot import,
/// last.
fn import_order(named: &IndexMap<String, BTreeSet<String>>) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut left: Vec<&String> = named.keys().collect();
    while !left.is_empty() {
        let ready: Vec<&String> = left
            .iter()
            .filter(|m| {
                named[m.as_str()]
                    .iter()
                    .all(|i| out.contains(i) || !named.contains_key(i))
            })
            .copied()
            .collect();
        if ready.is_empty() {
            out.extend(left.iter().map(|m| m.to_string()));
            break;
        }
        left.retain(|m| !ready.contains(m));
        out.extend(ready.into_iter().cloned());
    }
    out
}

/// Every generated module `module` imports, through the others too, each
/// after those it imports; `module` itself left out.
fn imported_closure(
    module: &str,
    named: &IndexMap<String, BTreeSet<String>>,
) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::from([module.to_string()]);
    visit_imports(module, named, &mut seen, &mut out);
    out
}

/// Adds to `out` what `module` imports and has not been seen, each after
/// what it imports (`imported_closure`).
fn visit_imports(
    module: &str,
    named: &IndexMap<String, BTreeSet<String>>,
    seen: &mut BTreeSet<String>,
    out: &mut Vec<String>,
) {
    for i in named.get(module).into_iter().flatten() {
        if seen.insert(i.clone()) {
            visit_imports(i, named, seen, out);
            out.push(i.clone());
        }
    }
}

/// The modules of Lean and Mathlib a file's lookups name, as the table has
/// them; what it lacks is added to `unanswered`, for the build to ask Lean
/// and make again. A bridge is no answer of the table's: a file's bridges
/// are those its trees name (`modules_of`). A sample Lean could not read
/// is a fault in the writer.
fn mathlib_of(
    lookups: BTreeSet<Lookup>,
    table: &ModuleTable,
    made: &mut Made,
) -> Result<BTreeSet<String>, Problem> {
    let mut out = BTreeSet::new();
    for lookup in lookups {
        made.looked_up.insert(lookup.clone());
        match table.answers.get(&lookup) {
            Some(Answer::Modules(m)) => out.extend(
                m.iter()
                    .filter(|m| BridgeModule::of_name(m).is_none())
                    .cloned(),
            ),
            Some(Answer::Unread(why)) => {
                return Err(Problem::new(
                    TABLE,
                    1,
                    format!(
                        "Lean does not read the {} `{}` the Lean writer wrote: {why}",
                        lookup.kind(),
                        lookup.key()
                    ),
                ))
            }
            None => {
                made.unanswered.insert(lookup);
            }
        }
    }
    Ok(out)
}

/// The header every generated file opens with.
fn header(imports: &[String], from: &str) -> String {
    let mut out = String::from("module\n\n");
    for i in imports {
        out.push_str(&format!("public import {i}\n"));
    }
    out.push_str(&format!(
        "\n/-! Written from {from} by parley build lean. -/\n\n"
    ));
    out
}

/// Everything the Lean build makes of the corpus as the checker read it.
pub fn make(checked: &CheckedCorpus, table: &ModuleTable) -> Result<Made, Problem> {
    let templates = Templates::read(&checked.corpus.records)?;
    let targets = Targets::of(&checked.grammar, &checked.corpus.records);
    let ctx = Context::new(&checked.grammar, &checked.corpus.records);
    let mut made = Made::default();
    let writer = Writer::new(
        &checked.grammar,
        &templates,
        &ctx,
        &targets,
        &checked.library.commuting,
        &checked.library.symbol_recursions,
    );

    // The library's items with a lean field, by full name, and each
    // module's declarations.
    let mut items: IndexMap<String, Item> = IndexMap::new();
    let mut modules: IndexMap<String, (String, Vec<Command>)> = IndexMap::new();
    // Each symbol a define gives by recursion: a function its file's items
    // module chooses, with its rules' lemmas, cited as the define's item.
    // They come first in their module, since another item of the file may
    // write the symbol, as the Taylor polynomial's writes f⁽ᵏ⁾.
    for symbol in checked.library.symbol_recursions.values() {
        let Some(record) = record_of(&checked.corpus.records, &symbol.item) else {
            made.declined(
                symbol.item.clone(),
                &Decline::new("a symbol whose define's record is not in the library"),
            );
            continue;
        };
        match symbols::commands(&writer, checked, symbol) {
            Route::Built(commands) => {
                let module = items_module(record);
                modules
                    .entry(module.clone())
                    .or_insert_with(|| (record.path.clone(), Vec::new()))
                    .1
                    .extend(commands);
                items.insert(
                    symbol.item.clone(),
                    Item {
                        module,
                        sentences: Vec::new(),
                        proofs: Vec::new(),
                    },
                );
            }
            Route::Declined(d) => made.declined(symbol.item.clone(), &d),
        }
    }
    let groups = &checked.library.groups;
    let mut congruences = Congruences::of(&checked.corpus.records, groups);
    for record in &checked.corpus.records {
        if record.kind == RecordKind::Notation || record.lean_target().is_none() {
            continue;
        }
        let full = format!("{}/{}", record.module(), record.name);
        // A symbol's define is its function and lemmas, made above.
        if checked
            .library
            .symbol_recursions
            .values()
            .any(|s| s.item == full)
        {
            continue;
        }
        match item(&writer, checked, record) {
            Route::Built(it) => {
                let entry = modules
                    .entry(items_module(record))
                    .or_insert_with(|| (record.path.clone(), Vec::new()));
                for (s, proof) in it.sentences.iter().zip(&it.proofs) {
                    entry.1.push(Command::Theorem(declaration(
                        record,
                        s,
                        proof,
                        named_in(proof),
                    )));
                    made.statements.insert(s.decl.clone(), s.arithmetic.clone());
                    // A phrase's item, with the lemma that it says the same
                    // of an equal function.
                    let lemmas = congruences.add(record, groups, s, &it.module);
                    entry.1.extend(lemmas.into_iter().map(Command::Theorem));
                }
                items.insert(full, it);
            }
            // A phrase's definition is made from its define, its proof
            // `Iff.rfl`. Every record that gives a Lean proof, a phrase's
            // included, claims its statement is one the build writes.
            Route::Declined(d) => made.declined(full, &d),
        }
    }
    // Each module's declarations as Lean text, and the generated modules its
    // terms name: the Taylor polynomial's define writes the n-th derivative
    // of stdlib/derivatives.
    let bodies: IndexMap<String, String> = modules
        .iter()
        .map(|(module, (_, decls))| {
            let texts: Vec<String> = decls.iter().map(Command::text).collect();
            let body = format!(
                "namespace {module}\n\n{}\n\nend {module}\n",
                texts.join("\n\n")
            );
            (module.clone(), body)
        })
        .collect();
    let named: IndexMap<String, BTreeSet<String>> = modules
        .iter()
        .map(|(module, (_, decls))| {
            let names: BTreeSet<String> = decls
                .iter()
                .flat_map(|d| item_modules(&d.parts()))
                .filter(|m| m != module)
                .collect();
            (module.clone(), names)
        })
        .collect();
    for module in import_order(&named) {
        let (path, decls) = &modules[&module];
        let mut library = BTreeSet::new();
        for d in decls {
            library.extend(modules_of(d));
        }
        // A module importing one Lean does not read is not built either.
        let below = imported_closure(&module, &named);
        if let Some(unread) = below
            .iter()
            .find(|m| made.failed.contains_key(*m) || !bodies.contains_key(*m))
        {
            made.failed.insert(
                module.clone(),
                format!("it imports {unread}, which is not built"),
            );
            continue;
        }
        if let Some(ring) = below
            .iter()
            .find(|m| imported_closure(m, &named).contains(&module))
        {
            made.failed.insert(
                module.clone(),
                format!(
                    "it imports {ring}, which imports it, and Lean imports no ring"
                ),
            );
            continue;
        }
        library.extend(named[&module].iter().cloned());
        // Records' own proofs are asked of with their module whole, as
        // Lean elaborates them, after the modules it imports.
        let mut lookups: BTreeSet<Lookup> =
            decls.iter().flat_map(Command::lookups).collect();
        if decls
            .iter()
            .any(|d| matches!(d, Command::Theorem(t) if matches!(t.proof, DeclProof::Verbatim { .. })))
        {
            let imported: Vec<&str> = below.iter().map(|m| bodies[m].as_str()).collect();
            lookups.insert(Lookup::Command(Declarations {
                imported: (!imported.is_empty()).then(|| imported.join("\n")),
                text: bodies[&module].clone(),
            }));
        }
        // A module Lean does not read is not built, and nor is what cites
        // its items; every other file is.
        let mathlib = match mathlib_of(lookups, table, &mut made) {
            Ok(mathlib) => mathlib,
            Err(problem) => {
                made.failed.insert(module.clone(), problem.to_string());
                continue;
            }
        };
        let imports: Vec<String> = library.into_iter().chain(mathlib).collect();
        let mut text = header(&imports, path);
        text.push_str("public section\n\n");
        text.push_str(&bodies[&module]);
        made.files.insert(path_of_module(&module), text);
        made.imports.insert(path_of_module(&module), imports);
    }

    // Every theorem, first as an item a citation names. A record the Lean
    // build proves by a Parley proof is cited as that proof.
    let mut proves: IndexMap<&str, Vec<String>> = IndexMap::new();
    for record in &checked.corpus.records {
        let proof = record
            .lean_provided()
            .and_then(crate::corpus::records::Provided::proof);
        if let Some(proof) = proof {
            proves.entry(proof).or_default().push(record.qualified());
        }
    }
    let mut theorems = Vec::new();
    for thm in &checked.corpus.theorems {
        let name = thm.qualified();
        let Some(rec) = checked.theorems.get(&name) else {
            made.failed
                .insert(name, "the checker has not read it".to_string());
            continue;
        };
        if !rec.problems.is_empty() {
            made.failed
                .insert(name, "the checker refuses it".to_string());
            continue;
        }
        let sources = Sources {
            grammar: &checked.grammar,
            records: &checked.corpus.records,
            library: &checked.library,
            templates: &templates,
            targets: &targets,
            items: &items,
            congruences: &congruences,
            ctx: &ctx,
        };
        match as_item(&sources, thm, rec) {
            Route::Built(it) => {
                theorems.push((thm, rec));
                for record in proves.get(name.as_str()).into_iter().flatten() {
                    items.insert(record.clone(), it.clone());
                }
                // A theorem whose record gives its own Lean proof, from
                // Mathlib, is cited as that record's item; the Parley
                // proof is written beside it all the same.
                items.entry(name).or_insert(it);
            }
            Route::Declined(d) => made.declined(name, &d),
        }
    }
    // A theorem citing one of the corpus the build does not take in is not
    // written either, for the same kind of reason, and nor is one citing
    // it: until no more are.
    let ours: BTreeSet<String> = checked
        .corpus
        .theorems
        .iter()
        .map(|t| t.qualified())
        .collect();
    loop {
        let unread: Vec<(usize, String)> = theorems
            .iter()
            .enumerate()
            .filter_map(|(k, (thm, _))| {
                let name = thm.qualified();
                cited_items(thm)
                    .into_iter()
                    .map(|(full, _)| full)
                    .find(|full| {
                        ours.contains(full)
                            && *full != name
                            && !items.contains_key(full)
                    })
                    .map(|full| (k, full))
            })
            .collect();
        if unread.is_empty() {
            break;
        }
        for (k, cited) in unread.into_iter().rev() {
            let (thm, _) = theorems.remove(k);
            let name = thm.qualified();
            items.shift_remove(&name);
            for record in proves.get(name.as_str()).into_iter().flatten() {
                items.shift_remove(record);
            }
            made.not_built_after(name, &cited);
        }
    }
    let mut written: Vec<String> = modules
        .keys()
        .filter(|m| !made.failed.contains_key(*m))
        .cloned()
        .collect();
    // Each theorem's module, with the theorem and the modules it imports.
    let mut imported: IndexMap<String, (String, Vec<String>)> = IndexMap::new();
    // Each theorem is written by itself from what is shared, so the
    // theorems are written side by side and taken in their order, each
    // thread with a grammar of the same records loaded for it.
    let records = &checked.corpus.records;
    let library = &checked.library;
    let files = threads::in_order(
        &theorems,
        || Grammar::load(records),
        |grammar, (thm, rec)| {
            let grammar = match grammar {
                Ok(grammar) => grammar,
                Err(problem) => return Err(problem.clone()),
            };
            let sources = Sources {
                grammar,
                records,
                library,
                templates: &templates,
                targets: &targets,
                items: &items,
                congruences: &congruences,
                ctx: &ctx,
            };
            theorem(&sources, thm, rec)
        },
    );
    for ((thm, _), file) in theorems.into_iter().zip(files) {
        let name = thm.qualified();
        let file = match file {
            Ok(Route::Built(f)) => f,
            Ok(Route::Declined(d)) => {
                made.declined(name, &d);
                continue;
            }
            Err(problem) => {
                made.failed.insert(name, problem.to_string());
                continue;
            }
        };
        let module = module_of(&name);
        // The modules of the items it cites, which must be written for it
        // to be, and beside them the library it uses.
        let mut cited: BTreeSet<String> = BTreeSet::new();
        for (full, _) in cited_items(thm) {
            if let Some(it) = items.get(&full) {
                if it.module != module {
                    cited.insert(it.module.clone());
                }
            }
        }
        // An items module a term names without a citation, the function of
        // a symbol given by recursion in a statement.
        cited.extend(
            item_modules(&file.decl.parts())
                .into_iter()
                .filter(|m| *m != module),
        );
        let cited: Vec<String> = cited.into_iter().collect();
        imported.insert(module.clone(), (name.clone(), cited.clone()));
        let decl = &file.decl;
        let body = format!("{}\n", decl.text());
        let mut library = decl.verbatim_modules();
        library.extend(parts_modules(&decl.binders, &decl.parts()));
        let mut mathlib = match mathlib_of(decl.lookups(), table, &mut made) {
            Ok(mathlib) => mathlib,
            Err(problem) => {
                made.failed.insert(name, problem.to_string());
                continue;
            }
        };
        mathlib.extend(TACTIC_FAMILIES.iter().map(|m| m.to_string()));
        let imports: Vec<String> =
            library.into_iter().chain(mathlib).chain(cited).collect();
        let mut text = header(&imports, &thm.path);
        text.push_str(&format!("public section\n\nnamespace {module}\n\n"));
        let above = text.lines().count();
        text.push_str(&body);
        text.push_str(&format!("\nend {module}\n"));
        let origins = file
            .origins
            .into_iter()
            .map(|o| Origin {
                line: o.line + above,
                ..o
            })
            .collect();
        let path = path_of_module(&module);
        made.origins.insert(
            path.clone(),
            Origins {
                theorem: name.clone(),
                page: thm.path.clone(),
                lines: origins,
            },
        );
        if let Some(s) = items.get(&name).and_then(|it| it.sentences.first()) {
            made.statements.insert(s.decl.clone(), s.arithmetic.clone());
        }
        made.files.insert(path.clone(), text);
        made.imports.insert(path, imports);
        written.push(module);
    }

    // A theorem citing one the build could not write cannot be written
    // either, and nor can one citing it.
    loop {
        let missing: Vec<Unwritten> = imported
            .iter()
            .filter(|(m, _)| written.contains(m))
            .filter_map(|(m, (name, imports))| {
                imports
                    .iter()
                    .find(|i| !written.contains(i))
                    .map(|i| Unwritten {
                        module: m.clone(),
                        theorem: name.clone(),
                        import: i.clone(),
                    })
            })
            .collect();
        if missing.is_empty() {
            break;
        }
        for Unwritten {
            module,
            theorem: name,
            import,
        } in missing
        {
            written.retain(|w| *w != module);
            let path = path_of_module(&module);
            made.files.shift_remove(&path);
            made.imports.shift_remove(&path);
            made.origins.shift_remove(&path);
            if let Some(s) = items.get(&name).and_then(|it| it.sentences.first()) {
                made.statements.shift_remove(&s.decl);
            }
            // Not built as what it imports was not: the theorem that module
            // writes, a theorem the writer declined by the module it would
            // have been, or the module itself where it is the library's.
            let declined = made
                .failed
                .keys()
                .chain(made.gaps.keys())
                .find(|t| module_of(t) == import)
                .cloned();
            let cited = imported
                .get(&import)
                .map(|(cited, _)| cited.clone())
                .or(declined)
                .unwrap_or_else(|| import.clone());
            made.not_built_after(name, &cited);
        }
    }

    // The cast table's facts, checked by Lean as everything else is
    // (`lean::casts`).
    let cast_table = "Parley.Tests.CastTable";
    let cast_table_path = path_of_module(cast_table);
    made.files
        .insert(cast_table_path.clone(), casts::lean_test(cast_table));
    made.imports
        .insert(cast_table_path, vec!["Mathlib".to_string()]);
    let root_imports: Vec<String> = iter::once(LIBRARY.to_string())
        .chain(written.iter().cloned())
        .chain(iter::once(cast_table.to_string()))
        .collect();
    let mut root = String::from("module\n\n");
    for m in &root_imports {
        root.push_str(&format!("public import {m}\n"));
    }
    made.files.insert("lean/Parley.lean".to_string(), root);
    made.imports
        .insert("lean/Parley.lean".to_string(), root_imports);
    Ok(made)
}

/// Every `.lean` file under `lean/Parley/` the build wrote before.
pub fn generated_in_tree(root: &Path) -> Vec<String> {
    let mut out = Vec::new();
    let mut stack = vec![root.join("lean/Parley")];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = fs::read_dir(&dir) else {
            continue;
        };
        for e in entries.flatten() {
            let path = e.path();
            let rel = path
                .strip_prefix(root)
                .map(|p| p.to_string_lossy().to_string())
                .unwrap_or_default();
            if path.is_dir() {
                stack.push(path);
            } else if rel.ends_with(".lean") {
                out.push(rel);
            }
        }
    }
    out.sort();
    out
}

/// What the build makes, with every module its files write something of:
/// where the table lacks some, Lean is asked once, the table in the tree
/// kept with its answers, and the files made again.
fn made_with_modules(
    root: &Path,
    source: &Disk,
    checked: &CheckedCorpus,
) -> Result<Made, Problem> {
    let mut table = ModuleTable::read(source)?;
    let mut made = make(checked, &table)?;
    if !made.unanswered.is_empty() {
        // Lean answers with the compiled bridges, so a bridge edited since is
        // compiled first: an item its old text does not prove is refused.
        lake_built(root, &[LIBRARY], threads())
            .map_err(|why| Problem::new(TABLE, 1, why))?;
        table.ask(root, &made.unanswered, threads())?;
        made = make(checked, &table)?;
    }
    if let Some(l) = made.unanswered.first() {
        return Err(Problem::new(
            TABLE,
            1,
            format!("Lean gave no answer for the {} `{}`", l.kind(), l.key()),
        ));
    }
    // The table keeps what the files write, and nothing they no longer do.
    table.answers.retain(|l, _| made.looked_up.contains(l));
    write_changed(root, TABLE, &table.text())?;
    Ok(made)
}

/// Build the Lean files of the tree at `root`, writing each file that
/// changed. Every file is made each time, since `lean/Parley.lean` imports
/// them all; a theorem `wanted` names that is not in the build is
/// reported, with why, and nothing is written.
pub fn run(root: &Path, wanted: &[&str]) -> Said {
    let source = Disk::new(root.to_path_buf());
    match super::checked_first(&source) {
        Ok((said, checked)) => built(root, wanted, &source, said, &checked),
        Err(out) => out,
    }
}

/// `run` of a corpus already checked, `said` being what its check said,
/// which what the build says is added to.
pub fn built(
    root: &Path,
    wanted: &[&str],
    source: &Disk,
    mut said: Said,
    checked: &CheckedCorpus,
) -> Said {
    let made = match made_with_modules(root, source, checked) {
        Ok(made) => made,
        Err(problem) => {
            said.complained = format!("{problem}\n");
            said.status = 2;
            return said;
        }
    };
    let failures = made.failures();
    let missing: Vec<String> = wanted
        .iter()
        .filter(|name| !made.files.contains_key(&path_of_module(&module_of(name))))
        .map(|&name| match failures.iter().find(|f| f.name == name) {
            Some(f) => format!("{name} is not in the Lean build: {}\n", f.why),
            None => format!("no theorem {name}\n"),
        })
        .collect();
    if !missing.is_empty() {
        said.complained = missing.concat();
        said.status = 2;
        return said;
    }
    let mut changed = 0;
    let mut failed = false;
    for (path, text) in &made.files {
        match write_changed(root, path, text) {
            Ok(Written::Changed) => {
                changed += 1;
                said.printed += &format!("* {path}\n");
            }
            Ok(Written::Same) => said.printed += &format!("  {path}\n"),
            Err(problem) => {
                said.complained += &format!("{problem}\n");
                failed = true;
            }
        }
    }
    for path in generated_in_tree(root) {
        if !made.files.contains_key(&path) {
            match fs::remove_file(root.join(&path)) {
                Ok(()) => {
                    changed += 1;
                    said.printed += &format!("- {path}\n");
                }
                Err(e) => {
                    said.complained += &format!("{path}: {e}\n");
                    failed = true;
                }
            }
        }
    }
    let failures = made.failures();
    said.complained += &failures_said(&failures);
    failed |= !failures.is_empty();
    said.printed += &format!("\n{} built, {changed} changed\n", made.files.len());
    if failed {
        said.status = 1;
    }
    said
}
