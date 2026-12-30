//! The matcher: a lemma fitted to a claim.
//!
//! This is the third of the elaborator's six parts (`METAMATH.md`, "How
//! the elaborator is built"). Given a lemma's statement, a claim, and the
//! facts a step names, it produces what the lemma's variables stand for and
//! the antecedents left to discharge, and discharges them. `settle` proves a
//! side condition the page does not write, by the routes the record and the
//! shared rules give and the one lemma `rules::PHRASINGS` names for set.mm's
//! wording of a fact; `apply_lemma` fits one named lemma;
//! `rewrite` and `descend` carry an equation to where it is used inside a
//! term.
//!
//! What it matches modulo is written here as cases: a claim spelt with other
//! bound letters (`respelt`, `renaming`), a biconditional read either way
//! (`fits`, `one_direction`), an equation that says a term another way
//! (`rewritten`), a lemma's implicit substitution
//! (`instanced`, `substituted_slot`, `as_class`), an existential introduced
//! or eliminated (`witnessed_at`, `introduced`, `through_existential`), and a
//! conjunct projected (`as_conjunct`).

use std::collections::BTreeSet;
use std::rc::Rc;

use indexmap::IndexMap;

use super::elaborate::TurnedProof;
use super::provenance::{may_rest_on, MEMBERSHIP};
use super::state::{
    fit, fit_respelt, names_of, Binding, Elaborator, Frame, LemmaSide, Shape, Vars,
};
use super::tables::{Leaf, MapsRead, Row};
use super::{Facts, WrittenFact};
use crate::corpus::{Ask, Step};
use crate::formula::symbol::Symbol;
use crate::formula::Node;
use crate::metamath::spell::Proof;
use crate::metamath::Signature;
use crate::outcome::{Built, Checked, Decline, Declined, Route};
use crate::rules::{self, discharge, lookup, Join, Side};
use crate::term::{Rpn, Term};
use crate::{binds, pf, t, take};

pub(in crate::metamath) use self::pieces::reorders;
use self::pieces::*;
pub use self::pieces::{as_class, binds_somewhere, bound_moved, conjuncts_of, sethood};
pub(in crate::metamath) use self::standard::Reads;

mod applying;
mod asks;
mod classes;
mod closing;
mod facts;
mod lemmas;
mod letters;
mod pieces;
mod renaming;
mod rewriting;
mod standard;

/// One rule of the standard form: its label, the side it rewrites, the side
/// it becomes, and the lemma's variables.
#[derive(Clone)]
pub struct Rewrite {
    pub label: String,
    pub given: Term,
    pub gives: Term,
    pub names: Vars,
}

/// A term with the two holes its notation puts in no order exchanged
/// (`Elaborator::pair_exchanged`).
struct PairExchanged {
    /// The lemma that exchanges them (`rules::PAIRS_EXCHANGED`).
    lemma: &'static str,
    term: Term,
    /// Whether the two stood out of the standard order.
    out_of_order: bool,
    /// The two as they stood, the first hole's and the second's.
    first: Term,
    second: Term,
}

/// How one rewrite toward the standard form is made at the head of a term.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum How {
    /// A name a `define` introduced, read as its body.
    Defined,
    /// A defined function applied, read as its rule at the value.
    Applied,
    /// A rule of `rules::STANDARD`, by its label.
    Rule(String),
    /// An equation's sides put in order.
    Eqcom,
    /// A symmetric pair put in order.
    Commuted,
    /// Two elements of a listed set of three or more exchanged, by the
    /// lemma of `rules::LISTED` named.
    Listed(&'static str),
    /// Two holes in no order put in order, `commutes any order of holes 1
    /// and 2`, by the lemma of `rules::PAIRS_EXCHANGED` named.
    Exchanged(&'static str),
}

/// A fact in hand and its proof, ( scope -> said ).
#[derive(Clone, Copy)]
pub struct Held<'h> {
    pub said: &'h Rpn,
    pub proof: &'h Proof,
}

/// One hypothesis of a cited item, as the step supplies it: ( scope ->
/// said ), at the citation's values.
#[derive(Clone)]
pub struct ItemFact {
    /// Its place among the item's hypotheses, counted from 0.
    pub place: usize,
    /// Which of the things the hypothesis says it is, counted from 0:
    /// `p : ℂ → ℂ be a polynomial` says p's type and that it is one.
    pub sentence: usize,
    pub said: Rpn,
    pub proof: Proof,
}

/// The cited item's hypotheses as the step supplies them
/// (`recorded_hypotheses`): as facts, and each by its place.
pub struct RecordedHypotheses {
    pub facts: Facts,
    pub items: Vec<ItemFact>,
}

/// A cited library item's hypotheses as the step supplies them, and what
/// its record says each hypothesis of its lemma stands for: what
/// `proof_from_lemma` proves the lemma's hypotheses from, for the lemmas
/// the record names, at the citation's scope.
#[derive(Clone)]
pub struct ItemHypotheses {
    /// The record's `metamath-hypotheses`, by lemma, one entry per lemma
    /// hypothesis; a lemma not listed pairs them one for one in the item's
    /// order.
    pub lists: Vec<(String, Vec<Ask>)>,
    /// The label of each of the item's hypotheses, by place.
    pub labels: Vec<Option<String>>,
    pub items: Vec<ItemFact>,
    /// The set.mm lemmas the record names.
    pub lemmas: Vec<String>,
    /// The citation's scope, which the items are proved under.
    pub scope: Rpn,
    /// The facts at the citation, read only for what a `let` line seals
    /// there: a letter's sethood (`sethoods`), and the equation of a term it
    /// names (`item_widened`).
    pub at_citation: Facts,
    /// That each group the citation gives the item is one, which says of
    /// several in scope the one a lemma is read of (`groups_cited`).
    pub groups: Facts,
}

impl ItemHypotheses {
    /// What the hypothesis `label` says at the citation, the first fact of
    /// each thing it says, in the order it says them; empty where the step
    /// supplies nothing for it.
    pub fn said_by(&self, label: &str) -> Vec<&ItemFact> {
        let place = self.labels.iter().position(|l| l.as_deref() == Some(label));
        let mut said: Vec<&ItemFact> = Vec::new();
        for item in self.items.iter().filter(|i| Some(i.place) == place) {
            if said.iter().all(|s| s.sentence != item.sentence) {
                said.push(item);
            }
        }
        said.sort_by_key(|s| s.sentence);
        said
    }
}

/// The entries a lemma's hypotheses are proved by, in its order
/// (`Elaborator::lemma_entries`), and how far they are taken.
pub struct Entries {
    /// One to a hypothesis the lemma asks, as `DATABASE.md` counts them.
    pub asks: Vec<Ask>,
    /// Whether the record lists them; where it does not they are the
    /// item's hypotheses one for one, which a lemma may ask fewer of.
    pub listed: bool,
    /// The next entry to take.
    pub next: usize,
}

/// Where a lemma's hypotheses are proved by their entries: the scope, what
/// the step holds there, and the lemma and line a defect names.
#[derive(Clone, Copy)]
pub struct EntryAt<'e> {
    pub scope: &'e Rpn,
    /// What the step holds, where a thing in the class its `let` line names
    /// is found (`conjuncts_by_entries`).
    pub held: &'e Facts,
    pub label: &'e str,
    pub line: usize,
}

/// A link of a chain of equalities or equivalences: ( scope -> from = to ),
/// or `<->` between formulas.
#[derive(Clone)]
pub struct ChainLink {
    pub from: Term,
    pub to: Term,
    pub proof: Proof,
}

/// A node's holes walked: each as written and as rewritten, by place.
struct Walked {
    holes: Vec<Rpn>,
    after: Vec<Rpn>,
    /// The proof at each place that changed, that the hole as written is the
    /// hole as rewritten.
    proofs: IndexMap<usize, Proof>,
}

// --- the facts at a scope, by standard form ---------------------------
