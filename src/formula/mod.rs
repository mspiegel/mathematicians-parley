//! Formulas, parsed from the notations declared in `corpus/db/notation.records`.
//!
//! `GRAMMAR.md`'s "Formulas" section is the specification. Nothing here knows
//! any notation by name: the patterns, their hole sorts, their precedence
//! levels and their associativity all come from the database, so adding a
//! notation is a database entry and never a change to this module.

pub use grammar::{
    fits, holds, wanted_reading, Grammar, Sorts, RING_ELEMENT, TERM_SORTS,
};
pub use node::{walk, ByShape, Node, NodeId, Side, Sort, Span, Whole};
pub use notation::{
    binds_tighter, categories_of, holes_in, patterns_of, Binds, Notation, Part,
    Tighter, RAISED_HOLE,
};

pub mod grammar;
pub(crate) mod interner;
pub(crate) mod library;
pub mod node;
pub(crate) mod notation;
pub mod notation_id;
pub mod page;
mod print;
pub mod symbol;
pub mod token;
