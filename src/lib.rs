//! The checker and elaborator for the readable proof layer over Metamath.
//!
//! `parley check` reads the corpus against the grammar and reports every
//! defect it finds. `parley build metamath` elaborates every readable proof
//! into a Metamath file, and `parley build lean` writes it as a Lean file
//! over Mathlib. `parley gate` is everything that must be green before a
//! commit: the checker, a fresh build compared with the files committed, the
//! set.mm labels the database names, that every library item is cited or
//! tested, that nothing is taken as stated unrecorded, and an external
//! verifier over every proof.

pub use outcome::{Built, Checked, Decline, Declined, Problem, Route};

pub mod checker;
pub mod citing;
pub mod corpus;
pub mod formula;
pub mod lean;
pub mod matching;
pub mod memo;
pub mod metamath;
pub mod methods;
pub mod notations;
pub mod outcome;
pub(crate) mod rules;
pub mod said;
pub mod sorts;
pub mod source;
pub(crate) mod targets;
pub mod term;
pub(crate) mod text;
pub mod threads;
pub mod tools;
