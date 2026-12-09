//! Proofs written as Metamath directly, below the readable layer.
//!
//! The corpus supplies an item in one of three ways: a set.mm label, a proof
//! file in the readable layer, or a Metamath proof here, for what set.mm does
//! not state and the readable layer cannot. `stdlib` holds those, each group
//! written in a block of its own. `comparison` holds the hand-written proofs
//! `METAMATH.md` compares the elaborated ones with.
//!
//! Proofs are built rather than written. A Metamath proof is a flat sequence
//! of labels in reverse Polish, and `Builder::ap` assembles one from a label
//! and what it is applied to, so a statement is written once, in the
//! notation set.mm writes it in, and never transcribed into stack order by
//! hand.

use crate::metamath::Proof;

pub mod comparison;
pub(crate) mod stdlib;
pub(crate) mod worksheet;

/// One lemma: its label, its statement, its proof, and the hypotheses it
/// states.
pub struct Lemma {
    pub label: String,
    pub statement: String,
    pub proof: Proof,
    pub hyps: Vec<Hypothesis>,
}

/// A hypothesis a lemma states, `label $e statement $.`.
pub struct Hypothesis {
    pub label: String,
    /// What it states, `|- …`, as Metamath text.
    pub statement: String,
}

impl Lemma {
    pub fn new(label: &str, statement: impl Into<String>, proof: Proof) -> Lemma {
        Lemma {
            label: label.to_string(),
            statement: statement.into(),
            proof,
            hyps: Vec::new(),
        }
    }
}
