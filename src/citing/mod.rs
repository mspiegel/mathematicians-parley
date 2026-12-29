//! What a cited item asks a citation to supply, and whether a citation's
//! claim is what the item concludes.
//!
//! An item's statement is read as patterns (`Library`, one `Group` per `then`
//! group), and a citation's lines and claim as ground facts (`Parts`). The
//! search here matches the one against the other: the hypotheses supplied by
//! the facts (`supply`), and the claim taken from a reading of the
//! conclusion (`concludes`). Each tool reads the page its own way and hands
//! the nodes over; the checker and the elaborator ask the one question
//! here, so that they answer it alike.

pub use asked::{asked, asks_of, filled, Asked};
pub use conclude::{
    claims_taken, concludes, identities_unsaid, link_unsaid, not_numbers, obtained,
    obtains, points_unplaced, substitution_unsaid, taken, taken_ways, witnesses_unsaid,
    Concluded, FirstFact, Supplying, Taken,
};
pub use library::{
    conjuncts, conjuncts_in, forward_side, library_functions, part_at, readings,
    supplies, with_parts, Cite, Group, GroupLine, HypothesisAt, KindLine, Library,
    PartAt, PlaceSystems, Proved, Reading, Want, Way,
};
pub use once::{
    a_number, closed_interval, closed_nonzero, closed_sign, closed_value,
    divisor_parts, index_system, interval_system, introduction, listed, listed_system,
    log_taken, nonzero_by_parts, nonzero_parts, nonzero_subject, nonzero_tree,
    range_system, reason, reason_within, reason_within_ranges, root_taken, said_once,
    set_system, stated_absolute, stated_nonzero, sum_said_once, system_member, within,
    Divisor, Introduced, NonzeroHow, NonzeroTree, OnceAsk, OnceReason, Shape,
};
pub use parts::{
    at_a_member, bound_in, claimed_member, finished, function_values, implied_by,
    implied_facts, says_range, shaped_seed, speaks_of_claim_letter, stood_for,
    subset_members, type_said_otherwise, typed_seed, under_binders_named,
    under_claim_binders, BoundLevel, Implication, Parts, ReadAtMember, SaidOnceFact,
};
pub use supply::{
    largest_search, names_of, numerals_apart, numerals_hold, over_sets,
    plain_arithmetic, search, set_within, supplier, supply, ExistsLetter, Sites, Ways,
};
pub use typed::{codomain_reason, CodomainAsk, CodomainReason};

mod asked;
pub mod bounds;
mod conclude;
pub mod finite;
mod library;
pub mod number_sets;
mod once;
mod parts;
mod supply;
pub mod things;
mod typed;
