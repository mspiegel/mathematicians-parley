//! What the formulas on the page say: that each reads, that their sorts
//! fit, and that the methods which relate formulas are given the shapes
//! they need.

use std::collections::BTreeSet;

use indexmap::IndexMap;

use super::library::{Known, SaidFrom, Stated};
use super::record::{
    Antisymmetric, CasesSplit, Chain, ChainLink, CheckedTheorem, Contradicted, FirstAt,
    Negating, OrderFact, OrderPart, OrderRestated, OrderStep, Supposed, Supposition,
    Weakened,
};
use super::structure::{defined_below, introduced, letters_in_scope};
use super::Report;
use crate::citing::{
    claimed_member, implied_facts, link_unsaid, not_numbers, said_once, Library, Parts,
};
use crate::corpus::proof::{
    chain, requires_as_step, rows, substitute_rows, visible, ChainLine, Row, RowReason,
    RowsMet,
};
use crate::corpus::{
    define_parts, DefineParts, FileScope, Head, Intro, Item, Justification, Method,
    Opener, Record, RecordKind, Recursion, Requires, RuleText, Source, Step, Theorem,
    Value, Values,
};
use crate::formula::notation_id::{NotationId, Spelling};
use crate::formula::page::{
    conjoined, disjoined, made, made_by_name, numeral, related, Sentence, Written,
};
use crate::formula::symbol::Symbol;
use crate::formula::{walk, Node, Sort, Sorts};
use crate::matching::{
    alike_top, free_names, identities_dropped, substitute_apart_by, Binding,
    FxIndexSet, Meeting,
};
use crate::methods::field::{decide_closed, Verdict};
use crate::methods::terms::{term_of_node, term_of_node_reading, Targets};
use crate::methods::{
    algebra, inequalities, linear, membership as methods_membership, reals,
};
use crate::notations::{
    APPLICATION, APPLICATION_TO_SEVERAL, AT_LEAST, AT_MOST, BICONDITIONAL, BY_CASES,
    CONDITIONAL, EQUALITY, EQUALS, EQUAL_CHAIN, FOR_ALL, FOR_ALL_GROUPS, FOR_ALL_SETS,
    GREATER, IMPLICATION, INTEGER_RANGE, IS_A_GROUP, LESS, LOGICAL_NOT, MEMBERSHIP,
    NUMBER_SYSTEMS, NUMERAL, ORDER, PLUS, PRODUCT, PRODUCT_OVER, REAL_POWER, SINGLETON,
    SUM, THERE_IS_GROUP, TIMES, UNION,
};
use crate::outcome::{Built, Checked, Declined, Problem};
use crate::rules::System;
use crate::sorts::infer::{self, Reader, Store};
use crate::sorts::introduction::{Form, Introduction};
use crate::sorts::{define_sorts, types_a_function, unlabel, written_tokens, Env};
use crate::targets::split_entries;
use crate::term::{FloatLabels, Term};

pub use self::clashes::{
    check_clashes, check_decided_words, check_formulas, check_item_clashes,
    check_real_decided_words, check_statement_alone, defined_words, operations,
    read_with_citations, real_functions, real_operations, DefinedWord,
};
pub(super) use self::clashes::{claim_parts, one_formula_parts, FormulaPart};
use self::closures::*;
pub(super) use self::closures::{
    arithmetic_worked, case_of, define_labels, fact_placed, real_worked,
    recursions_taken, value_met, RealWorked, RecursionTaken, Worked,
};
pub use self::closures::{
    check_chain_links, check_closed_arithmetic, check_closed_by_arithmetic,
    check_closed_by_real_arithmetic, check_define_citation, check_membership_claims,
    check_real_arithmetic_holds, check_recursions, define_cases, define_facings,
    define_link_meetings, define_sides, defines_read, link_places, pairs_apart,
    recursion_calls, row_reasons, value_meetings,
};
use self::ends::*;
pub(super) use self::ends::{block_owes, last_of_part, Ends, Owed};
pub use self::ends::{
    cases_splits, chain_links, check_algebra_holds, check_arithmetic_holds,
    check_block_ends, check_cases_cited, check_chain_congruences, check_chain_joins,
    check_ends_numbered, check_place_systems, ended_meetings, ended_written_out,
    ends_unnumbered, places_at, proof_end_read, Link,
};
pub use self::group_words::check_group_algebra_holds;
use self::group_words::{decided_by_elements, decided_elsewhere};
pub(in crate::checker) use self::identities::met_by;
pub use self::identities::{
    check_identities_numbered, cleared_with_drops, identities_read, restate_refused,
    walk_needs,
};
pub(super) use self::letters::wrappers;
pub use self::letters::{
    assumed_meetings, check_both_directions, check_claimed_cases, check_contradicting,
    check_contradiction, check_impossible, check_letters_introduced,
    check_statement_names, check_structure_parts, contradictions, opener_meetings,
    suppositions,
};
pub use self::partial::{check_conditions, check_file_define, conditions};
pub(in crate::checker) use self::partial::{
    numerals_decide, numerals_place, permuted_domain, says_again, HeldAt,
};
pub(super) use self::relations::define_equation;
use self::relations::*;
pub use self::relations::{
    antisymmetries, calculation_meetings, calculation_terms, check_calculation_claims,
    check_define_names, check_substitute_rows, check_transitivity, cleared,
    combinations, finite_under, order_steps, rows_commuted, substitute_row_ends,
    transitivity_links,
};
pub use self::ring_words::check_ring_algebra_holds;
use self::rows::*;
pub use self::rows::{
    check_antisymmetry, check_inequalities_holds, check_inequality_rows,
    check_inspection_holds, check_membership_holds, check_requires_combined,
    check_requires_manipulations, commuted_by_lines, held_by_lines, inspected,
    members_shown,
};

mod clashes;
mod closures;
mod ends;
mod group_words;
mod identities;
mod letters;
mod partial;
mod relations;
mod ring_words;
mod rows;
