//! The Metamath backend: from a readable proof to a Metamath file.
//!
//! `METAMATH.md` describes the six parts the elaborator is built from, and
//! each has a module here: reading a line as kernel terms (`reading`), the
//! scope each line is proved under (`scopes`), fitting a lemma to a claim
//! (`matcher`), the rule tables (`tables`), the calculators (`calculators`,
//! over `field`, `linear` and `normal`), and what a step's proof may rest on
//! (`provenance`). `elaborate` is the main loop and the file it writes.
//!
//! Below the elaborator is what only this backend needs of Metamath:
//! reading a database's labels (`library`) and its grammar (`syntax`),
//! building proofs as shared steps (`spell`), and the compressed format they
//! are written in (`compress`). `proofs` holds the Metamath proofs written
//! directly, for what set.mm does not state and the readable layer cannot.
//!
//! The elaborator reads no text: every sentence it takes is a tree the
//! checker read (`Elaborator::read`), and the ways text becomes a tree are
//! denied here (`clippy.toml`, `disallowed-methods`).
#![deny(clippy::disallowed_methods)]

use std::borrow;
use std::cell::RefCell;
use std::hash::Hash;
use std::rc::Rc;

use indexmap::IndexMap;

pub(crate) use crate::methods::{field, linear};
use crate::term::Rpn;

pub use cited::Line;
pub use elaborate::{elaborate, statement_of, Elaborated, Library, ReadLibrary};
pub use library::{
    read, read_texts, where_set_mm, Float, Kind, Layered, Lookup, Signature, Signatures,
};
pub use spell::{Builder, Part, Proof, Step, StepRef};
pub use syntax::Syntax;

pub(crate) mod calculators;
mod cited;
pub mod compress;
pub(crate) mod definitions;
pub mod elaborate;
pub(crate) mod in_hand;
mod inspection;
pub(crate) mod library;
pub(crate) mod matcher;
pub(crate) mod normal;
pub mod numerals;
pub(crate) mod pairs;
pub mod proofs;
pub(crate) mod provenance;
pub(crate) mod reading;
pub(crate) mod real;
pub(crate) mod recursion;
pub(crate) mod scopes;
pub mod spell;
mod spoken;
pub(crate) mod state;
pub(crate) mod syntax;
pub(crate) mod tables;

/// A table that more than one holder may share and change, as the frames of
/// scopes and the step loop share what is known at a scope.
///
/// Cloning the table shares it; [`Table::copy`] is a table of its own with
/// the same entries.
pub struct Table<K, V>(Rc<RefCell<IndexMap<K, V>>>);

impl<K, V> Clone for Table<K, V> {
    fn clone(&self) -> Self {
        Table(self.0.clone())
    }
}

impl<K: Clone + Eq + Hash, V: Clone> Default for Table<K, V> {
    fn default() -> Self {
        Table::new()
    }
}

impl<K: Clone + Eq + Hash, V: Clone> Table<K, V> {
    pub fn new() -> Self {
        Table(Rc::new(RefCell::new(IndexMap::new())))
    }

    pub fn of(map: IndexMap<K, V>) -> Self {
        Table(Rc::new(RefCell::new(map)))
    }

    /// A table of its own with the same entries.
    pub fn copy(&self) -> Self {
        Table::of(self.0.borrow().clone())
    }

    /// This table's entries made `saved`'s again, for every holder of it.
    pub fn restore(&self, saved: &Table<K, V>) {
        *self.0.borrow_mut() = saved.0.borrow().clone();
    }

    pub fn get<Q: Hash + Eq + ?Sized>(&self, key: &Q) -> Option<V>
    where
        K: borrow::Borrow<Q>,
    {
        self.0.borrow().get(key).cloned()
    }

    pub fn has<Q: Hash + Eq + ?Sized>(&self, key: &Q) -> bool
    where
        K: borrow::Borrow<Q>,
    {
        self.0.borrow().contains_key(key)
    }

    pub fn set(&self, key: impl Into<K>, value: V) {
        self.0.borrow_mut().insert(key.into(), value);
    }

    /// The entry, where there is none yet.
    pub fn set_default(&self, key: impl Into<K>, value: V) {
        self.0.borrow_mut().entry(key.into()).or_insert(value);
    }

    /// Every entry as it stands now, in order.
    pub fn entries(&self) -> Vec<(K, V)> {
        self.0
            .borrow()
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect()
    }

    pub fn keys(&self) -> Vec<K> {
        self.0.borrow().keys().cloned().collect()
    }

    pub fn len(&self) -> usize {
        self.0.borrow().len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.borrow().is_empty()
    }

    /// This table's entries with `over`'s laid on top: `{**self, **over}`.
    pub fn with(&self, over: &Table<K, V>) -> Self {
        let mut out = self.0.borrow().clone();
        for (k, v) in over.0.borrow().iter() {
            out.insert(k.clone(), v.clone());
        }
        Table::of(out)
    }

    /// The entries that pass `keep`, as a table of their own.
    pub fn filtered(&self, keep: impl Fn(&K, &V) -> bool) -> Self {
        Table::of(
            self.0
                .borrow()
                .iter()
                .filter(|(k, v)| keep(k, v))
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect(),
        )
    }

    pub fn same(&self, other: &Table<K, V>) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}

/// What is known at a scope: a proof of each claim under it.
///
/// A fact is found by its standard form, the one the normalizer gives it
/// (`Elaborator::fact_key`), so a fact written one way is held whichever way
/// a route asks for it: `0 ≠ k`, `k ≠ 0` and `¬ k = 0` are one fact. The
/// table keeps each claim as it was proved, with its standard form beside
/// it, and only the elaborator stores or finds one (`Elaborator::know`,
/// `Elaborator::held`): reading a standard form and proving one spelling
/// from another are its.
///
/// Cloning the table shares it; [`Facts::copy`] is a table of its own with
/// the same entries.
#[derive(Clone, Default)]
pub struct Facts {
    proofs: Table<Rpn, Proof>,
    /// Each standard form, and the claims held under it in the order they
    /// were proved.
    standard: Table<Rpn, Vec<Rpn>>,
    /// Each side of an equation held, by the side's form with its bound
    /// letters canonical (`Elaborator::side_key`), and the equations with a
    /// side of that form, in the order they were proved: what a rewrite by
    /// an equation in hand looks up (`rewritten`).
    sides: Table<Rpn, Vec<Rpn>>,
    /// Each claim as each line proved it, by the line and the claim: two
    /// lines may say one thing, and a step naming one rests on that one,
    /// where `proofs` holds the claim as it was proved last.
    by_line: Table<LineClaim, Proof>,
    /// The whole scope this table was narrowed from (`in_hand`), which only
    /// `in_hand` reads; None for a table that is no narrowing of another.
    scope: Option<in_hand::Scope>,
}

/// A claim a line gave (`Facts::by_line`).
#[derive(Clone, PartialEq, Eq, Hash)]
struct LineClaim {
    line: String,
    claim: Rpn,
}

impl LineClaim {
    fn of(line: &str, claim: &Rpn) -> LineClaim {
        LineClaim {
            line: line.to_string(),
            claim: claim.clone(),
        }
    }
}

/// The line a proof is that line's own proof of, where it rests on one
/// line alone, as a sealed step's proof and what is carried from it do.
fn sole_line(proof: &Proof) -> Option<&str> {
    match proof.origin.iter().collect::<Vec<_>>().as_slice() {
        [one] => Some(one.as_str()),
        _ => None,
    }
}

/// An index of claims by form, `below`'s with `over`'s laid on top: what is
/// laid on top is the latest under its form.
fn laid_over(
    below: &Table<Rpn, Vec<Rpn>>,
    over: &Table<Rpn, Vec<Rpn>>,
) -> Table<Rpn, Vec<Rpn>> {
    let out = below.copy();
    for (key, claims) in over.entries() {
        let mut held = out.get(&key).unwrap_or_default();
        for claim in claims {
            held.retain(|c| *c != claim);
            held.push(claim);
        }
        out.set(key, held);
    }
    out
}

/// An index of claims by form, keeping only the claims `proofs` holds.
fn kept_of(
    index: &Table<Rpn, Vec<Rpn>>,
    proofs: &Table<Rpn, Proof>,
) -> Table<Rpn, Vec<Rpn>> {
    let out = Table::new();
    for (key, claims) in index.entries() {
        let kept: Vec<Rpn> = claims.into_iter().filter(|c| proofs.has(c)).collect();
        if !kept.is_empty() {
            out.set(key, kept);
        }
    }
    out
}

impl Facts {
    pub fn new() -> Self {
        Facts::default()
    }

    /// An empty table standing where this one does: behind it is the whole
    /// scope this one was narrowed from (`in_hand`), for a table built from
    /// this one's facts and handed on in its place.
    pub fn empty_like(&self) -> Self {
        Facts {
            scope: self.scope.clone(),
            ..Facts::default()
        }
    }

    /// A table of its own with the same entries.
    pub fn copy(&self) -> Self {
        Facts {
            proofs: self.proofs.copy(),
            standard: self.standard.copy(),
            sides: self.sides.copy(),
            by_line: self.by_line.copy(),
            scope: self.scope.clone(),
        }
    }

    /// Every claim and its proof as they stand now, in order.
    pub fn entries(&self) -> Vec<(Rpn, Proof)> {
        self.proofs.entries()
    }

    /// Every claim, in order.
    pub fn keys(&self) -> Vec<Rpn> {
        self.proofs.keys()
    }

    pub fn len(&self) -> usize {
        self.proofs.len()
    }

    pub fn is_empty(&self) -> bool {
        self.proofs.is_empty()
    }

    /// This table's facts with `over`'s laid on top.
    pub fn with(&self, over: &Facts) -> Self {
        Facts {
            proofs: self.proofs.with(&over.proofs),
            standard: laid_over(&self.standard, &over.standard),
            sides: laid_over(&self.sides, &over.sides),
            by_line: self.by_line.with(&over.by_line),
            scope: self.scope.clone(),
        }
    }

    /// The facts that pass `keep`, as a table of their own.
    pub fn filtered(&self, keep: impl Fn(&Rpn, &Proof) -> bool) -> Self {
        let by_line = self.by_line.filtered(|key, proof| keep(&key.claim, proof));
        let proofs = self.proofs.filtered(keep);
        let standard = kept_of(&self.standard, &proofs);
        let sides = kept_of(&self.sides, &proofs);
        Facts {
            proofs,
            standard,
            sides,
            by_line,
            scope: self.scope.clone(),
        }
    }

    /// `filtered`, keeping what each line gave as it stands: a claim left
    /// out of the scope is still the claim of the line that gave it, which a
    /// step naming that line reads (`named_first`, `carried`).
    pub fn filtered_claims(&self, keep: impl Fn(&Rpn, &Proof) -> bool) -> Self {
        let mut out = self.filtered(keep);
        out.by_line = self.by_line.filtered(|_, _| true);
        out
    }

    pub fn same(&self, other: &Facts) -> bool {
        self.proofs.same(&other.proofs)
    }

    /// The same claims, each proved by what `carry` makes of its proof, as a
    /// table of its own: a fact's standard form is its claim's, whatever
    /// proves it, so the table is carried to a wider scope as it stands.
    pub fn rebased(&self, mut carry: impl FnMut(&Rpn, Proof) -> Proof) -> Self {
        let proofs = Table::new();
        for (claim, proof) in self.proofs.entries() {
            let made = carry(&claim, proof);
            proofs.set(claim, made);
        }
        let by_line = Table::new();
        for (key, proof) in self.by_line.entries() {
            let made = carry(&key.claim, proof);
            by_line.set(key, made);
        }
        // The whole scope behind a narrowed table is carried with it, so
        // that it stands at the scope the table does.
        let scope = self.scope.as_ref().map(|s| s.rebased(&mut carry));
        Facts {
            proofs,
            standard: self.standard.copy(),
            sides: self.sides.copy(),
            by_line,
            scope,
        }
    }

    /// The proof of `claim` that `line` gave, carried to this scope, where
    /// the table holds one.
    pub(crate) fn line_proof(&self, line: &str, claim: &Rpn) -> Option<Proof> {
        self.by_line.get(&LineClaim::of(line, claim))
    }

    /// Every claim `line` gave, with the proof it gave, in order.
    pub(crate) fn of_line(&self, line: &str) -> Vec<(Rpn, Proof)> {
        self.by_line
            .entries()
            .into_iter()
            .filter(|(key, _)| key.line == line)
            .map(|(key, proof)| (key.claim, proof))
            .collect()
    }

    /// The line `proof` rests on as having given `claim`, leaving the claim
    /// as it was proved last: a part of a line that an earlier line said too.
    pub(crate) fn store_for_line(&self, claim: &Rpn, proof: Proof) {
        if let Some(line) = sole_line(&proof) {
            self.by_line.set(LineClaim::of(line, claim), proof.clone());
        }
    }

    /// `claim` proved by `proof`, held under `standard`, its standard form.
    pub(crate) fn store(&self, claim: Rpn, standard: Rpn, proof: Proof) {
        if let Some(line) = sole_line(&proof) {
            self.by_line.set(LineClaim::of(line, &claim), proof.clone());
        }
        self.proofs.set(claim.clone(), proof);
        // The claims under a standard form stand in the order they were
        // last proved, so the latest is last.
        let mut held = self.standard.get(&standard).unwrap_or_default();
        held.retain(|c| *c != claim);
        held.push(claim);
        self.standard.set(standard, held);
    }

    /// The claims held under a standard form, in the order they were last
    /// proved.
    pub(crate) fn under(&self, standard: &Rpn) -> Vec<Rpn> {
        self.standard.get(standard).unwrap_or_default()
    }

    /// `equation`, held already, filed under each of `keys`, its sides'
    /// forms (`sides`).
    pub(crate) fn store_sides(&self, equation: &Rpn, keys: &[Rpn]) {
        for key in keys {
            let mut held = self.sides.get(key).unwrap_or_default();
            held.retain(|c| c != equation);
            held.push(equation.clone());
            self.sides.set(key.clone(), held);
        }
    }

    /// The equations held with a side of the form `key`, in the order they
    /// were proved.
    pub(crate) fn with_side(&self, key: &Rpn) -> Vec<Rpn> {
        self.sides.get(key).unwrap_or_default()
    }

    /// The proof of a claim held as it is spelt.
    pub(crate) fn proof(&self, claim: &Rpn) -> Option<Proof> {
        self.proofs.get(claim)
    }
}

/// What the lines of the step being proved wrote, each with the scope it
/// was proved under, which the membership lookup and the one-lemma bridge
/// read before any search (`Elaborator::writing`). A fact here is found by
/// its standard form as one in `Facts` is (`Elaborator::written_held`).
///
/// A clone is a table of its own, since what a step wrote is set aside and
/// put back around the work that changes it.
#[derive(Default)]
pub struct Written {
    facts: Facts,
    /// Each claim, as it was proved, and the scope it was proved under.
    at: IndexMap<Rpn, Rpn>,
}

/// A fact the step's lines wrote: its proof, and the scope it is under.
pub struct WrittenFact {
    pub proof: Proof,
    pub at: Rpn,
}

impl Clone for Written {
    fn clone(&self) -> Self {
        Written {
            facts: self.facts.copy(),
            at: self.at.clone(),
        }
    }
}

impl Written {
    pub fn new() -> Self {
        Written::default()
    }

    /// Each claim, its proof and its scope, in order.
    pub fn entries(&self) -> Vec<(Rpn, WrittenFact)> {
        self.facts
            .entries()
            .into_iter()
            .map(|(claim, proof)| {
                let at = self.at.get(&claim).cloned().unwrap_or_default();
                (claim, WrittenFact { proof, at })
            })
            .collect()
    }

    /// The facts whose proofs pass `keep`.
    pub fn filtered(&self, keep: impl Fn(&Proof) -> bool) -> Self {
        let facts = self.facts.filtered(|_, p| keep(p));
        let at = self
            .at
            .iter()
            .filter(|(claim, _)| facts.proof(claim).is_some())
            .map(|(c, s)| (c.clone(), s.clone()))
            .collect();
        Written { facts, at }
    }

    /// `claim`, proved by `proof` under `at`, held under `standard`.
    pub(crate) fn store(&mut self, claim: Rpn, standard: Rpn, at: Rpn, proof: Proof) {
        self.at.insert(claim.clone(), at);
        self.facts.store(claim, standard, proof);
    }

    /// The facts held under a standard form, and the latest of them.
    pub(crate) fn facts(&self) -> &Facts {
        &self.facts
    }

    /// The scope a claim was proved under.
    pub(crate) fn at(&self, claim: &Rpn) -> Option<&Rpn> {
        self.at.get(claim)
    }
}

/// Each proved line of the theorem, by its label or number.
pub type Lines = Table<String, Line>;

/// One part of a proof being assembled, from whatever holds it.
pub trait PartOf {
    fn part(&self) -> Part<'_>;
}

impl PartOf for str {
    fn part(&self) -> Part<'_> {
        Part::Text(self)
    }
}

impl PartOf for String {
    fn part(&self) -> Part<'_> {
        Part::Text(self)
    }
}

impl PartOf for Rc<str> {
    fn part(&self) -> Part<'_> {
        Part::Text(self)
    }
}

impl PartOf for Rpn {
    fn part(&self) -> Part<'_> {
        Part::Tokens(self)
    }
}

impl PartOf for Proof {
    fn part(&self) -> Part<'_> {
        Part::Proof(self)
    }
}

impl<T: PartOf + ?Sized> PartOf for &T {
    fn part(&self) -> Part<'_> {
        (**self).part()
    }
}

pub fn part<T: PartOf + ?Sized>(x: &T) -> Part<'_> {
    x.part()
}

/// Tokens in order, skipping any that are empty: a term or a formula in
/// reverse Polish.
#[macro_export]
macro_rules! t {
    ($($x:expr),* $(,)?) => {
        $crate::term::Rpn::of(&[$(&$x as &dyn $crate::term::Spell),*])
    };
}

/// A proof assembled from labels and proofs in order, on a builder.
#[macro_export]
macro_rules! pf {
    ($b:expr; $($x:expr),* $(,)?) => {
        $b.proof(&[$($crate::metamath::part(&$x)),*])
    };
}

/// What was built, or the decline handed back to the caller as it stands.
#[macro_export]
macro_rules! take {
    ($e:expr) => {
        match $e {
            $crate::outcome::Route::Built(v) => v,
            $crate::outcome::Route::Declined(d) => {
                return Ok($crate::outcome::Route::Declined(d))
            }
        }
    };
}
