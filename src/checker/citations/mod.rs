//! A citation supplies what the item asks, and claims what it concludes.

use std::cell::OnceCell;
use std::collections::BTreeSet;
use std::sync::Arc;

use indexmap::{IndexMap, IndexSet};

use super::formulas::chain_links;
use super::library::{
    introduced, listed_seed, parts_in_scope, typed_in_scope, typed_seed, Known,
    SaidFrom, Search, SetPart,
};
use super::record::{
    AtMember, Cited, Condition, Exhibit, Facing, First, FirstAt, Guard, Instantiated,
    ItemLetter, JoinedPart, JoinedWhole, KindSaid, Narrowed, ObtainedPart, Restated,
    Supplied, SuppliedBy, Unfolded, WitnessIn,
};
use super::structure::letters_in_scope;
use super::Report;
use crate::citing::{
    asked, bound_in, claimed_member, codomain_reason, concludes, conjuncts, filled,
    finished, function_values, identities_unsaid, index_system, obtained, obtains,
    points_unplaced, range_system, readings, said_once, search, stood_for,
    substitution_unsaid, supply, taken, taken_ways, type_said_otherwise, with_parts,
    witnesses_unsaid, Cite, CodomainAsk, Concluded, FirstFact, Group, Introduced,
    Library, Parts, Sites, Supplying, Taken, Way, Ways,
};
use crate::corpus::proof::{chain_reasons, reason_as_step, ReadAs, Requires};
use crate::corpus::skeleton::Source;
use crate::corpus::{
    define_parts, DefineParts, FileScope, Head, Intro, Item, Method, Step, Theorem,
};
use crate::formula::page::{self, conjoined, Written};
use crate::formula::symbol::Symbol;
use crate::formula::{ByShape, Node, Sort};
use crate::matching::{
    alike, binding_sites, expand, match_tree, standard, substitute_apart, Binding,
    Context, FxIndexMap, FxIndexSet, Unfolds,
};
use crate::notations::{
    APPLICATION, BICONDITIONAL, CONDITIONAL, CONGRUENT_MOD, EQUALITY, FOR_ALL,
    FOR_ALL_SETS, FUNCTION_ON, FUNCTION_TYPE, IMPLICATION, IN, INTEGER_RANGE,
    LOGICAL_NOT, MAP, MEMBERSHIP, NUMBER_SYSTEMS, NUMERAL, ORDER, PLUS, POWERSET,
    PROPERTY_OF, SUBSET, THERE_IS, THERE_IS_SOME, WITHOUT,
};
use crate::outcome::{Built, Declined, Route};
use crate::rules::{self, System};
use crate::sorts::{types_a_function, TYPING};

use self::cited_facts::*;
pub use self::cited_facts::{
    at_member, cited, cited_requires, obtained_there, requires_cited, restated_by,
    restated_sentences, restatements,
};
pub(super) use self::cited_facts::{
    define_facing, facing_of, fact_at, fact_in_requires, lines_read_as_steps, placed,
};
use self::defined::*;
pub use self::defined::{
    bound_read_outs, check_cited_domains, check_define_domains, check_defined_types,
    check_read_out_domains, check_stated_domains, check_statement_domains,
    conclusion_domains, domains_read, function_types, functions_put, read_outs,
    recursion_steps, symbol_steps, SymbolStepRead,
};
pub(super) use self::defined::{
    defined_functions, domains_unsaid, letters_bound, read_out_unplaced_at, Defined,
    RecordedReads,
};
use self::exhibits::*;
pub use self::exhibits::{
    check_exhibited, check_instance_claimed, check_instantiated, exhibit_values,
    instantiations,
};
use self::joins::*;
pub use self::joins::{
    check_function_types, check_joins, check_recursions_cited, check_subjects,
    join_claim_parts, join_places, join_wholes,
};
use self::kinds::*;
pub use self::kinds::{check_groups_cited, check_kinds, check_requires};
pub(super) use self::kinds::{domains_asked, DomainsAsked};
pub(super) use self::repeated::membership_said_once;
pub use self::repeated::{
    check_from_lines, check_item_restates, check_repeated, check_surplus,
};
pub use self::substitutes::{
    check_obtained, check_obtained_claims, check_substitutes, obtained_parts,
    row_substitutions, rows_met, sentence_substitutions, substitute_cases,
    substitute_values, substitutions,
};
use self::suppliers::*;
pub use self::suppliers::{
    bound_there, check_conclusion, check_hypotheses, map_domains_unsaid, searched,
};
pub use self::within::check_requires_within;

mod cited_facts;
mod defined;
mod exhibits;
mod joins;
mod kinds;
mod repeated;
mod substitutes;
mod suppliers;
mod within;
