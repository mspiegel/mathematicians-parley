//! A tree the checker read, written as a Lean term.
//!
//! Each letter keeps its own type. Each number is computed in the least of
//! ℤ, ℚ, ℝ and ℂ that holds every letter and operation of the formula it is
//! part of, never in ℕ, whose subtraction stops at 0; the two sides of a
//! relation are computed in one type, and a narrower letter is cast up. A
//! hole a notation always reads at one type, the integers `divides` takes,
//! is computed there, and a term that does not fit it is declined rather
//! than cast down (`LEAN.md`, "Number types").

use std::cell::RefCell;
use std::iter;
use std::rc::Rc;

use indexmap::IndexMap;

use super::doc::LeanType;
use super::templates::{Num, Scalars, Slot, Template, Templates};
use crate::checker::record::{CommutingMeaning, SymbolRecursion};
use crate::checker::shapes::Shapes;
use crate::citing::bounds::{self, PartBounds, SaidBounds};
use crate::formula::symbol::Symbol;
use crate::formula::{Grammar, Node};
use crate::matching::{self, Binding, Context, FxIndexSet};
use crate::methods::membership;
use crate::methods::terms::Targets;
use crate::notations::{
    CARDINALITY, EMPTY_SET, EQUALITY, EQUALS, FOR_ALL, INTEGER_RANGE, LOGICAL_NOT,
    MEMBERSHIP, NAME, NUMBER_SYSTEMS, NUMERAL, ORDER, PRODUCT_OVER, SUM_OVER, THERE_IS,
};
use crate::outcome::Route;

use crate::citing::finite::{is_finite, FiniteSets};
use crate::citing::number_sets::Between;
use crate::citing::things::{ThingTypes, Things};
use crate::citing::Introduced;
use crate::formula::node::{ByShape, Whole};
use crate::notations::{
    MATRIX_SIGMA, PRODUCT, REAL_POWER, SQUARE_ROOT, SUM, SUM_OVER_CONDITION,
};
use crate::rules::System as S;
use crate::{citing, rules};
pub use formulas::{pair_coordinates, pair_type};
use indexmap::IndexSet;
pub use matrices::{entries_of, letter_type_of, transposed, EntrywiseMap, SizeRead};
pub use pointwise::Pointwise;

mod arguments;
mod formulas;
mod graphs;
mod matrices;
mod operators;
mod permutations;
mod pointwise;

/// What a letter is in Lean.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LetterType {
    /// A number of this type.
    Number(Num),
    /// A function of numbers to numbers: of one argument, `f : ℝ → ℝ`, or
    /// of several, taken one at a time, `V : ℝ → ℝ → ℝ → ℝ`. `from` holds
    /// the type of each argument, in order.
    Function { from: Vec<Num>, to: Num },
    /// A statement, the P of "if P then Q" in a rule of reasoning.
    Statement,
    /// A set whose members are these, `A : Set α`.
    Set(Members),
    /// A member of a set whose members are these, `t : α`.
    Member(Members),
    /// A function from members of one kind to members of another, `f : α
    /// → α`, or of several arguments taken one at a time, `c : ℤ → α →
    /// ℤ`; where it maps one set into another is a fact beside it. `from`
    /// holds the kind of each argument, in order.
    Map { from: Vec<Members>, to: Members },
    /// A group, `{G : Type*} [Group G]`: its elements are a type, and as a
    /// set it is all of them.
    Group,
    /// The identity of the group named, `(1 : G)`.
    Identity(String),
    /// A subgroup of the group named, `H : Subgroup G`.
    Subgroup(String),
    /// A property of members of these, `P : α → Prop`; P(t) is `P t`.
    Property(Members),
    /// An undirected multigraph, the function sending each edge to its two
    /// ends, `G : β → Sym2 α`, as set.mm's iEdg does, with the bridge's
    /// `LeanBridges.Graphs.Multigraph V E G` beside it. `vertices` and
    /// `edges` are the page's letters of its parts; `vertex` and `edge`
    /// what each holds.
    Graph {
        vertices: String,
        edges: String,
        vertex: Members,
        edge: Members,
    },
    /// A matrix of the page's sizes, `Matrix (Finset.Icc 1 n) (Finset.Icc
    /// 1 m) ℝ` (`LEAN.md`, matrices): `rows` and `columns` are the two
    /// ranges, as Lean writes them. A vector is one of one column,
    /// `Finset.Icc 1 1`.
    Matrix {
        rows: Printed,
        columns: Printed,
        entries: Scalars,
    },
}

/// What the members of a set are in Lean: things of a type variable, as
/// set.mm's sets all hold sets; sets of those, 𝒫A's members; or numbers of
/// one type, {2n : n ∈ ℤ}'s.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Members {
    /// Things of the type variable numbered: a theorem's sets all hold
    /// things of one, `α`; an item's map takes things of one to things of
    /// another where nothing it says makes them one (`items::thing_types`),
    /// so that a citation may give it numbers of two types.
    Things(usize),
    Sets(Box<Members>),
    Numbers(Num),
    /// The elements of the group of this page name, of Lean type G.
    Elements(String),
    /// The elements of 𝔽₂[G], G the group of this page name.
    GroupRing(String),
    /// Functions on the set `on`, the members of the functions from X to
    /// Y: a page's function has values on X alone, and these are the Lean
    /// functions on X's whole type with one value everywhere off X
    /// (`Functions.functions_from`), so that they are the page's one for
    /// one. `from` is what X holds, `to` what Y does.
    Maps {
        on: Box<super::doc::Term>,
        from: Box<Members>,
        to: Box<Members>,
    },
    /// Pairs, the members of X × Y: `first` what X holds, `second` what Y
    /// does; Lean's `α × β`.
    Pairs {
        first: Box<Members>,
        second: Box<Members>,
    },
    /// Matrices or vectors of one size, the members of `the n × n
    /// matrices over ℂ`: their Lean type, `Matrix (Finset.Icc 1 n)
    /// (Finset.Icc 1 n) ℂ`.
    Matrices(Box<LeanType>),
}

/// The type variable a theorem's sets of things are sets of.
pub const THINGS: &str = "α";

/// The degree of the polynomial that gives a function, set.mm's deg
/// (`corpus/lean-bridges/Polynomials.lean`).
pub const DEGREE: &str = "LeanBridges.Polynomials.degree";

/// That a function from edges to their ends is an undirected multigraph on
/// its vertices and edges, set.mm's UMGraph (`corpus/lean-bridges/
/// Graphs.lean`).
pub const GRAPH_CLASS: &str = "LeanBridges.Graphs.Multigraph";

/// That a set of a group's elements is a subgroup
/// (`corpus/lean-bridges/Groups.lean`).
pub const IS_SUBGROUP: &str = "LeanBridges.Groups.IsSubgroup";

/// An element of a group as an element of its ring
/// (`corpus/lean-bridges/GroupRings.lean`).
pub const ELEMENT_OF_RING: &str = "LeanBridges.GroupRings.element";

/// The coefficient of an element of a group in one of its ring, a number
/// (`corpus/lean-bridges/GroupRings.lean`).
pub const COEFFICIENT_IN: &str = "LeanBridges.GroupRings.coefficient";

/// That a thing is one of ZF's sets, what "X exists" says
/// (`corpus/lean-bridges/ZF.lean`).
pub const IS_SET: &str = "LeanBridges.ZF.IsSet";

/// The class a type of things takes where a statement says a collection of
/// them exists: which of them are ZF's sets.
pub const ZF_SETS: &str = "LeanBridges.ZF.Sets";

/// The name of the type variable numbered: α, then β, γ, δ.
pub fn things_name(var: usize) -> String {
    match ["α", "β", "γ", "δ"].get(var) {
        Some(name) => name.to_string(),
        None => format!("α{var}"),
    }
}

impl Members {
    /// The members a set of this sort has; None for a sort no Lean type is
    /// written for yet, numbers among them.
    pub fn of_set(sort: &Whole) -> Option<Members> {
        match sort {
            Whole::Set(inner) => Members::of(inner),
            _ => None,
        }
    }

    /// Members of this sort, things of the first type variable: a pair's
    /// places each of its own, which `with_things_of` gives.
    pub fn of(sort: &Whole) -> Option<Members> {
        match sort {
            Whole::Open => Some(Members::Things(0)),
            Whole::Set(inner) => Members::of(inner).map(|m| Members::Sets(Box::new(m))),
            Whole::Pair(first, second) => Some(Members::Pairs {
                first: Box::new(Members::of(first)?),
                second: Box::new(Members::of(second)?),
            }),
            _ => None,
        }
    }

    /// A member's type in the document model.
    pub fn member_type(&self) -> super::doc::LeanType {
        match self {
            Members::Things(var) => LeanType::Things(*var),
            Members::Sets(m) => LeanType::Set(Box::new(m.member_type())),
            Members::Numbers(n) => LeanType::Num(*n),
            Members::Elements(g) => LeanType::Elements(g.clone()),
            Members::GroupRing(g) => LeanType::GroupRing(g.clone()),
            Members::Maps { from, to, .. } => LeanType::Fun {
                from: Box::new(from.member_type()),
                to: Box::new(to.member_type()),
            },
            Members::Pairs { first, second } => LeanType::Prod(
                Box::new(first.member_type()),
                Box::new(second.member_type()),
            ),
            Members::Matrices(ty) => (**ty).clone(),
        }
    }

    /// How Lean writes a member's type.
    pub fn lean(&self) -> String {
        self.member_type().text()
    }

    /// The type a letter that runs over such members has: a number of the
    /// type, or a member.
    pub fn letter(&self) -> LetterType {
        match self {
            Members::Numbers(n) => LetterType::Number(*n),
            Members::Matrices(ty) => {
                letter_type_of(ty).unwrap_or_else(|| LetterType::Member(self.clone()))
            }
            other => LetterType::Member(other.clone()),
        }
    }

    /// The type variables of the things they are, are sets of or are
    /// pairs of, so that a statement takes `{α β : Type*}`; none for
    /// numbers or a group's.
    fn things_vars(&self) -> Vec<usize> {
        match self {
            Members::Things(var) => vec![*var],
            Members::Sets(m) => m.things_vars(),
            Members::Maps { from, to, .. } => {
                let mut out = from.things_vars();
                out.extend(to.things_vars());
                out
            }
            Members::Pairs { first, second } => {
                let mut out = first.things_vars();
                out.extend(second.things_vars());
                out
            }
            Members::Numbers(_)
            | Members::Elements(_)
            | Members::GroupRing(_)
            | Members::Matrices(_) => Vec::new(),
        }
    }

    /// The same members, things of the type variable given.
    pub fn with_things(&self, var: usize) -> Members {
        match self {
            Members::Things(_) => Members::Things(var),
            Members::Sets(m) => Members::Sets(Box::new(m.with_things(var))),
            other => other.clone(),
        }
    }

    /// The same members, things of the type variables a letter's things
    /// take (`ThingTypes::things_of_letter`): pairs place by place, `α ×
    /// β` of S ⊆ X × Y.
    pub fn with_things_of(&self, things: &Things) -> Members {
        match (self, things) {
            (Members::Pairs { first, second }, Things::Pairs(a, b)) => Members::Pairs {
                first: Box::new(first.with_things_of(a)),
                second: Box::new(second.with_things_of(b)),
            },
            (Members::Sets(m), _) => Members::Sets(Box::new(m.with_things_of(things))),
            (_, Things::Var(var)) => self.with_things(*var),
            (other, Things::Pairs(..)) => other.clone(),
        }
    }
}

/// A type written with a space in it, bracketed to stand as an argument.
pub fn bracketed(ty: &str) -> String {
    if ty.contains(' ') {
        format!("({ty})")
    } else {
        ty.to_string()
    }
}

impl LetterType {
    /// A function of one argument, from numbers of one type to numbers of
    /// another.
    pub fn function(from: Num, to: Num) -> LetterType {
        LetterType::Function {
            from: vec![from],
            to,
        }
    }

    /// Of a function of one argument, the types it takes and gives; None of
    /// a function of several arguments and of any other letter.
    pub fn of_one(&self) -> Option<FunctionTypes> {
        match self {
            LetterType::Function { from, to } => match from.as_slice() {
                [from] => Some(FunctionTypes {
                    from: *from,
                    to: *to,
                }),
                _ => None,
            },
            _ => None,
        }
    }

    /// A map of one argument, `f : α → β`.
    pub fn map(from: Members, to: Members) -> LetterType {
        LetterType::Map {
            from: vec![from],
            to,
        }
    }

    /// Of a map of one argument, the kinds it takes and gives; None of a
    /// map of several arguments and of any other letter.
    pub fn map_of_one(&self) -> Option<MapTypes> {
        match self {
            LetterType::Map { from, to } => match from.as_slice() {
                [from] => Some(MapTypes {
                    from: from.clone(),
                    to: to.clone(),
                }),
                _ => None,
            },
            _ => None,
        }
    }

    /// How Lean writes the type.
    pub fn lean(&self) -> String {
        self.lean_type().text()
    }

    /// Whether it is made of matrices over an item's general type K: a
    /// matrix over K, or a map into matrices.
    pub fn over_general(&self) -> bool {
        match self {
            LetterType::Map {
                to: Members::Matrices(ty),
                ..
            } => ty.open(),
            LetterType::Matrix { entries, .. } => {
                matches!(entries, Scalars::General(_))
            }
            _ => false,
        }
    }

    /// The type in the document model.
    pub fn lean_type(&self) -> super::doc::LeanType {
        let fun = |from: LeanType, to: LeanType| LeanType::Fun {
            from: Box::new(from),
            to: Box::new(to),
        };
        match self {
            LetterType::Statement => LeanType::Prop,
            LetterType::Number(n) => LeanType::Num(*n),
            LetterType::Function { from, to } => from
                .iter()
                .rev()
                .fold(LeanType::Num(*to), |to, from| fun(LeanType::Num(*from), to)),
            LetterType::Set(m) => LeanType::Set(Box::new(m.member_type())),
            LetterType::Member(m) => m.member_type(),
            LetterType::Map { from, to } => from
                .iter()
                .rev()
                .fold(to.member_type(), |to, from| fun(from.member_type(), to)),
            LetterType::Group => LeanType::Universe,
            LetterType::Identity(g) => LeanType::Elements(g.clone()),
            LetterType::Subgroup(g) => LeanType::Subgroup(g.clone()),
            LetterType::Property(m) => fun(m.member_type(), LeanType::Prop),
            LetterType::Graph { vertex, edge, .. } => fun(
                edge.member_type(),
                LeanType::Sym2(Box::new(vertex.member_type())),
            ),
            LetterType::Matrix {
                rows,
                columns,
                entries,
            } => LeanType::Matrix {
                rows: Box::new(rows.clone()),
                columns: Box::new(columns.clone()),
                entries: *entries,
            },
        }
    }

    /// The type variables of the things the type holds, so that its
    /// statement takes `{α β : Type*}`.
    pub fn things_vars(&self) -> Vec<usize> {
        match self {
            LetterType::Set(m) | LetterType::Member(m) | LetterType::Property(m) => {
                m.things_vars()
            }
            LetterType::Map { from, to } => {
                let mut out: Vec<usize> =
                    from.iter().flat_map(Members::things_vars).collect();
                out.extend(to.things_vars());
                out
            }
            LetterType::Graph {
                vertex: from,
                edge: to,
                ..
            } => {
                let mut out = from.things_vars();
                out.extend(to.things_vars());
                out
            }
            _ => Vec::new(),
        }
    }
}

/// The type of each letter in scope, by its name.
pub type Letters = IndexMap<String, LetterType>;

/// A Lean term as the writer builds it (`doc::Term`).
pub type Printed = super::doc::Term;

/// The precedence of a term no operator can split: a letter, a numeral, a
/// bracketed term.
pub const MAX: u32 = 1024;
/// The precedence of a function applied to its arguments.
pub const APP: u32 = 1023;

/// Writes trees as Lean, with the letters in scope.
pub struct Writer<'a> {
    pub grammar: &'a Grammar,
    pub templates: &'a Templates,
    /// The universe of the groups a formula binds.
    pub level: super::doc::term::Level,
    /// The reading's notations and the targets, which the one membership
    /// rule reads a term by (`membership::shown`, `said_whole`), and every
    /// question of whether a tree is an "and" asks (`is_and`).
    pub ctx: &'a Context,
    pub targets: &'a Targets,
    /// How each phrase define with a `commutes` line meets itself swapped,
    /// as the checker recorded it (`LibraryReading::commuting`).
    pub commuting: &'a IndexMap<String, CommutingMeaning>,
    /// Each symbol a define gives by recursion, by its notation's name, as
    /// the checker read it (`LibraryReading::symbol_recursions`).
    pub symbols: &'a IndexMap<String, SymbolRecursion>,
    pub letters: Letters,
    /// The letters the page puts in ℕ or ℕ₀, each a Lean integer with its
    /// fact 0 < n or 0 ≤ n beside it, as set.mm's n ∈ ℕ is a fact about a
    /// number (`Writer::introduce`): what the said-once rule reads of them.
    pub wholes: IndexMap<String, System>,
    /// For an item's statement, the number type that stands for any ring
    /// of a kind, written `K` (`items`); None elsewhere.
    pub general: Option<Num>,
    /// Terms of a wider type that a hypothesis already stated says are
    /// integers, f(a) of `f(a) ∈ ℤ` with f into ℝ: each is the integer that
    /// hypothesis gives, where the page computes with it in ℤ.
    pub integers: Vec<SaidInteger>,
    /// The set each map letter is a map from, by the letter: the A of `f :
    /// A → B`, within which a preimage is taken and an inverse is found.
    pub domains: IndexMap<String, Printed>,
    /// Terms the theorem puts in a hole of type ℝ, A/B of ⌊A/B⌋: each is
    /// computed in ℝ wherever a term spelt alike is written.
    pub reals: Vec<Node>,
    /// The sets the checker records finite, by their trees
    /// (`CheckedTheorem::said_finite`): a count of one, or of a set made
    /// from them as `citing::finite::is_finite` says, is a natural number,
    /// `A.ncard`, and of any other set in ℕ∞ (`sets::count_term`). Each
    /// with why it is finite (`citing::finite::FiniteBy`).
    pub finite: FiniteSets,
    /// For each hypothesis that makes a set finite and may not vouch for
    /// itself, by its tree, the sets only it does (`Writer::without_line`).
    pub finite_only_by: IndexMap<ByShape, IndexSet<ByShape>>,
    /// Of each "if P then Q", the sets P makes finite within Q, by the
    /// sentence as a tree, as the checker records them
    /// (`CheckedTheorem::finite_under`): Q is written with them finite.
    pub finite_under: Rc<IndexMap<ByShape, FiniteSets>>,
    /// What ∅ holds where nothing in it says, as a count compared with the
    /// count of a set of those, |S| = |∅| (`relation_from`); None where it
    /// is a set of the theorem's things.
    pub empty_of: Option<Members>,
    /// What the lines in scope say terms are at least: a real power or
    /// square root of a term at least 0 is Mathlib's real one
    /// (`Writer::principal_is_real`).
    pub bounds: SaidBounds,
    /// What any line of the theorem says terms of the header's letters
    /// alone are at least (`theorem::header_bounds`), which hold in every
    /// step: what says an exponent is a whole number (`said_whole`), so
    /// that a term is spelt one way throughout the theorem, before the line
    /// that shows it as after.
    pub whole_bounds: SaidBounds,
    /// What any line of the theorem says terms are at least
    /// (`CheckedTheorem::page_bounds`): a square root or real power of a
    /// base the page shows at least 0 anywhere is Mathlib's real one in
    /// every line, so that it is written one way throughout the theorem. It
    /// chooses the form alone; a step proves nothing from it.
    pub page_bounds: Rc<SaidBounds>,
    /// Each real power or square root written so far in a theorem, by its
    /// tree, with the forms it was written in: Mathlib's real
    /// one, the principal one in ℂ, or both, which the theorem's writer
    /// reports (`Writer::roots_written_both_ways`). Shared by every writer
    /// made from this one.
    pub root_forms: Rc<RefCell<IndexMap<ByShape, RootForms>>>,
    /// Each size of a set of matrices a membership the record says a
    /// reason reads without an identity element, with the size as read
    /// (`CheckedTheorem::identities_dropped`): n + 0 of `A ∈ the (n + 0) × n
    /// matrices over ℝ` read as n (`Writer::sizes_as_read`).
    pub sizes_read: Rc<Vec<SizeRead>>,
    /// The systems of each function letter a line types between sets of
    /// numbers, as the checker records them (`CheckedTheorem::
    /// function_systems`, `GroupFacts::function_systems`).
    pub function_systems: Rc<IndexMap<String, Between>>,
    /// Which sets hold things of one type, by letter: a theorem's as the
    /// checker records them (`CheckedTheorem::thing_types`), an item's read
    /// of its sentences. A set letter's things take its type variable.
    pub things: Rc<ThingTypes>,
    /// The number system the checker records each letter in scope at the
    /// step in (`CheckedTheorem::introduced`), which the said-once walk
    /// reads it by (`page_systems`). Empty outside a step.
    pub recorded_systems: Rc<Introduced>,
    /// What the parts before a part of a formula bound below, as the checker
    /// records them (`CheckedTheorem::part_bounds`): a later part of "P and
    /// Q" or "if P then Q" is written knowing the earlier (`knowing`).
    pub part_bounds: Rc<PartBounds>,
    /// Each time a lookup in `part_bounds` found no entry for what it
    /// asked, what it asked: parts or a binder the checker read nowhere.
    /// Shared by every writer made from this one.
    pub part_misses: Rc<RefCell<Vec<String>>>,
    /// Each "and" the record's page holds that the page did not write, a
    /// phrase's meaning written out where the page wrote the phrase
    /// (`CheckedTheorem::page_as_read`): a sentence's parts are the page's,
    /// and it is not taken apart at one of these (`Nest::of`).
    pub meaning_ands: Rc<FxIndexSet<ByShape>>,
    /// Where this writer writes a sentence with a letter standing for one
    /// of its terms, the letter and that term: a substitution's motive, the
    /// line put into with a letter at the places the equation's side
    /// stands, or a sentence said of the whole number a term is, with its
    /// witness (`slot_witness`). The sentence is written in the forms the line
    /// is, so what its parts bound is looked up as the line's (`read_back`).
    pub motive: Option<Rc<Motive>>,
}

/// A letter and the term it stands for in a sentence the writer writes
/// (`Writer::motive`).
#[derive(Clone, Debug)]
pub struct Motive {
    pub letter: String,
    pub stands_for: Node,
}

/// The writer's view for the shared rule of what terms are at least
/// (`citing::bounds`): the lines in its scope, its letters' types, and how
/// it reads a sum.
impl bounds::BoundsAsk for Writer<'_> {
    fn bounds(&self) -> &SaidBounds {
        &self.bounds
    }

    fn same(&self, a: &Node, b: &Node) -> bool {
        a.spelt_alike(b)
    }

    fn natural_letter(&self, letter: &str) -> bool {
        match self.letters.get(letter) {
            Some(LetterType::Number(Num::Nat)) => true,
            Some(LetterType::Number(Num::Int)) => self.wholes.contains_key(letter),
            _ => false,
        }
    }

    fn summed_nonnegative(&self, node: &Node) -> bool {
        match self.summed(node) {
            Route::Built(s) => bounds::nonnegative(&s.inner, s.term),
            Route::Declined(_) => false,
        }
    }

    fn exponential(&self, node: &Node) -> bool {
        self.library_function(node).is_some()
            && node.children().first().is_some_and(|f| &*f.text() == "exp")
    }
}

/// A sum read for writing: the writer its term is read with, where its index
/// is an integer, and its parts.
struct Summed<'a, 'n> {
    inner: Writer<'a>,
    index: &'n Node,
    over: Over<'n>,
    term: &'n Node,
}

/// What a function applied takes and gives.
struct Applied {
    /// What its argument is a member of.
    takes: Members,
    /// The number type of its value.
    gives: Num,
}

/// What a sum or product runs over.
enum Over<'n> {
    /// The integers from one end to the other.
    Range { from: &'n Node, to: &'n Node },
    /// The members of a set, Σ(x ∈ S) t.
    Set(&'n Node),
    /// The members of a set that meet a condition, Σ(d ∈ ℕ : d divides n)
    /// d: the sum over the set {d ∈ ℕ : d divides n}.
    Where { set: &'n Node, condition: &'n Node },
}

/// How Lean writes a term where a natural number is wanted, a power's
/// exponent or a library function's argument (`Writer::natural_form`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NaturalForm {
    /// A natural number Lean computes in ℕ, written as it stands: a count,
    /// a numeral.
    AsItIs,
    /// An integer the page says is at least 0, written as its `toNat`.
    ToNat,
    /// An integer the page does not say is at least 0: a power to it is
    /// Lean's integer power, in a field.
    Integer,
}

/// A term a line says is an integer or a rational: the term as the page's
/// tree, the line's Lean name, `∃ m : ℤ, (m : ℝ) = f a`, and the type it
/// says the term is in.
#[derive(Clone, Debug)]
pub struct SaidInteger {
    pub term: Node,
    pub proof: Printed,
    pub ty: Num,
    /// The whole number written out, where a step names it so, 2 ^ ((p :
    /// ℤ) − 1).toNat of 2^(p − 1) from the line p − 1 ∈ ℕ₀, `proof` then
    /// naming its equation with the term; None where the number is the
    /// line's witness, `Classical.choose proof`.
    pub value: Option<Printed>,
    /// Whether the number stands for the term only where a whole number is
    /// asked, as a step names one (`theorem::name_wholes`): elsewhere the
    /// term keeps its own form. A line saying the term is an integer gives
    /// one that stands for it everywhere after.
    pub slot_only: bool,
    /// Of a number named as an integer's `toNat` by a line saying the
    /// integer is at least 0, the proof that it cast back is the integer,
    /// `Int.toNat_of_nonneg h : ((t.toNat : ℕ) : ℤ) = t`; None otherwise.
    pub back: Option<Printed>,
}

/// Whether the node is a sum or a product over a range, Σ(k = a to b) t or
/// ∏(k = a to b) t, which the writer reads alike; or one over a set that is
/// a range, ∏(k ∈ {1, …, n}) t, which is the same product.
fn is_big_operator(node: &Node) -> bool {
    matches!(node.notation(), SUM | PRODUCT | MATRIX_SIGMA)
        || matches!(
            node.notation(),
            SUM_OVER | PRODUCT_OVER | SUM_OVER_CONDITION
        )
}

/// A sum or product over a set that is a range, Σ(k ∈ {a, …, b}) t: its
/// index, the range's ends, and its term.
fn over_range(node: &Node) -> Option<[&Node; 4]> {
    if !matches!(node.notation(), SUM_OVER | PRODUCT_OVER) {
        return None;
    }
    let [index, set, term] = node.children() else {
        return None;
    };
    let [from, to] = set.children() else {
        return None;
    };
    (set.notation() == INTEGER_RANGE).then_some([index, from, to, term])
}

/// The big operators over a set that is a range a formula has, which Lean
/// writes over `Finset.Icc` (`over_range`), where an item over a set of
/// numbers writes `∏ᶠ x ∈ X` of the set.
pub struct RangedOperators {
    pub sum: bool,
    pub product: bool,
}

impl RangedOperators {
    pub fn of(formula: &Node) -> RangedOperators {
        let mut out = RangedOperators {
            sum: false,
            product: false,
        };
        for node in formula.walk() {
            if over_range(&node).is_some() {
                match node.notation() {
                    PRODUCT_OVER => out.product = true,
                    _ => out.sum = true,
                }
            }
        }
        out
    }
}

/// The node with each part of the shape of `from` put as `to`.
pub(super) fn put_for(node: &Node, from: &Node, to: &Node) -> Node {
    if node.spelt_alike(from) {
        return to.clone();
    }
    node.with_children(
        node.children()
            .iter()
            .map(|c| put_for(c, from, to))
            .collect(),
    )
}

/// Whether a big operator is a product, ∏(k = a to b) or ∏(k ∈ {a, …, b}).
fn is_product(node: &Node) -> bool {
    node.notation() == PRODUCT || node.notation() == PRODUCT_OVER
}

/// The type variable an item's general letters range over.
pub const GENERAL: &str = "K";

impl<'a> Writer<'a> {
    /// A number type as this writer writes it: `K` for the general one.
    pub fn type_name(&self, n: Num) -> String {
        if self.general == Some(n) {
            GENERAL.to_string()
        } else {
            n.lean().to_string()
        }
    }

    /// A matrix's entries of the number type `n` as this writer writes
    /// them: the general type K where `n` is an item's general type.
    pub fn scalars(&self, n: Num) -> Scalars {
        match self.general == Some(n) {
            true => Scalars::General(n),
            false => Scalars::Of(n),
        }
    }

    /// A number type in the document model as this writer writes it: the
    /// general one for an item's general type.
    pub fn num_type(&self, n: Num) -> super::doc::LeanType {
        if self.general == Some(n) {
            super::doc::LeanType::General
        } else {
            super::doc::LeanType::Num(n)
        }
    }

    /// A term cast to a number type.
    fn cast(&self, term: &Printed, to: Num) -> Printed {
        Printed::cast(term.clone(), self.num_type(to))
    }

    /// Whether `node` is an "and" of two sides, in any notation the reading
    /// takes as one, `A and B` and `A, and B`
    /// (`matching::Context::conjunctions`).
    pub fn is_and(&self, node: &Node) -> bool {
        self.ctx.conjunctions.contains(&node.notation()) && node.children().len() == 2
    }

    /// The two sides of `node` where it is an "and" (`is_and`); None of
    /// anything else.
    pub fn and_sides<'n>(&self, node: &'n Node) -> Option<AndSides<&'n Node>> {
        match (self.is_and(node), node.children()) {
            (true, [l, r]) => Some(AndSides { left: l, right: r }),
            _ => None,
        }
    }

    /// The two sides of `node` where it is an "and" the page writes
    /// (`and_sides`); None of an "and" a phrase's meaning writes
    /// (`meaning_ands`), which is one part of what the page says.
    pub fn page_and_sides<'n>(&self, node: &'n Node) -> Option<AndSides<&'n Node>> {
        if self.meaning_ands.contains(&ByShape(node.clone())) {
            return None;
        }
        self.and_sides(node)
    }

    /// A writer with the same grammar and notations, and these letters.
    /// A writer with no letters yet.
    pub fn new(
        grammar: &'a Grammar,
        templates: &'a Templates,
        ctx: &'a Context,
        targets: &'a Targets,
        commuting: &'a IndexMap<String, CommutingMeaning>,
        symbols: &'a IndexMap<String, SymbolRecursion>,
    ) -> Writer<'a> {
        Writer {
            grammar,
            templates,
            ctx,
            targets,
            commuting,
            symbols,
            letters: IndexMap::new(),
            wholes: IndexMap::new(),
            general: None,
            integers: Vec::new(),
            domains: IndexMap::new(),
            reals: Vec::new(),
            finite: FiniteSets::new(),
            finite_only_by: IndexMap::new(),
            finite_under: Rc::default(),
            empty_of: None,
            bounds: SaidBounds::default(),
            whole_bounds: SaidBounds::default(),
            page_bounds: Default::default(),
            root_forms: Default::default(),
            sizes_read: Default::default(),
            function_systems: Default::default(),
            things: Default::default(),
            recorded_systems: Default::default(),
            part_bounds: Default::default(),
            part_misses: Default::default(),
            meaning_ands: Default::default(),
            motive: None,
            level: super::doc::term::Level::Any,
        }
    }

    pub fn with_letters(&self, letters: Letters) -> Writer<'a> {
        Writer {
            grammar: self.grammar,
            templates: self.templates,
            ctx: self.ctx,
            targets: self.targets,
            commuting: self.commuting,
            symbols: self.symbols,
            letters,
            wholes: self.wholes.clone(),
            general: self.general,
            integers: self.integers.clone(),
            domains: self.domains.clone(),
            reals: self.reals.clone(),
            finite: self.finite.clone(),
            finite_only_by: self.finite_only_by.clone(),
            finite_under: self.finite_under.clone(),
            empty_of: self.empty_of.clone(),
            bounds: self.bounds.clone(),
            whole_bounds: self.whole_bounds.clone(),
            page_bounds: self.page_bounds.clone(),
            root_forms: self.root_forms.clone(),
            sizes_read: self.sizes_read.clone(),
            function_systems: self.function_systems.clone(),
            things: self.things.clone(),
            recorded_systems: self.recorded_systems.clone(),
            part_bounds: self.part_bounds.clone(),
            part_misses: self.part_misses.clone(),
            meaning_ands: self.meaning_ands.clone(),
            motive: self.motive.clone(),
            level: self.level,
        }
    }

    /// Brings a group and its identity into scope.
    pub fn introduce_group(&mut self, group: &Node, identity: &Node) {
        let name = group.text().to_string();
        self.letters.insert(
            identity.text().to_string(),
            LetterType::Identity(name.clone()),
        );
        self.letters.insert(name, LetterType::Group);
    }

    /// What Lean asks of a group given for the letter of a "for all groups"
    /// or a "there is a group": its type, and the group on it, which Lean
    /// has of every letter that is one.
    pub fn group_given(&self, group: &Node) -> Route<[Printed; 2]> {
        let name = group.text().to_string();
        if self.letters.get(&name) != Some(&LetterType::Group) {
            return Route::no(format!(
                "{name}, given as a group and not a letter of one"
            ));
        }
        let level = LeanType::Carrier(self.level);
        let on = LeanType::GroupOn(super::names::letter(&name));
        Route::Built([
            Printed::letter(super::names::letter(&name), level),
            Printed::constant("inferInstance", super::doc::Source::Core, on),
        ])
    }

    /// Give a letter the type its number system makes it: the page's ℕ and
    /// ℕ₀ are integers, kept in `wholes`, and any other system its own type.
    /// A letter a formula binds, or a cited item's, is that letter from
    /// here on, not the step's letter the record holds by the same name.
    pub fn introduce(&mut self, letter: &str, system: System) {
        if self.recorded_systems.contains_key(letter) {
            Rc::make_mut(&mut self.recorded_systems).shift_remove(letter);
        }
        self.letters
            .insert(letter.to_string(), LetterType::Number(letter_type(system)));
        match system.order() {
            Some(_) => {
                self.wholes.insert(letter.to_string(), system);
            }
            None => {
                self.wholes.shift_remove(letter);
            }
        }
    }

    /// The number system each number letter in scope is in, as the
    /// said-once rule reads them: a step's letter in the system the checker
    /// records it in (`recorded_systems`); a letter a formula binds or a
    /// cited item has, which no step's record holds, as the writer
    /// introduced it, of `wholes` in ℕ or ℕ₀, any other in its type's.
    pub fn page_systems(&self) -> Introduced {
        let mut systems: Introduced = self
            .letters
            .iter()
            .filter(|(name, _)| !self.recorded_systems.contains_key(*name))
            .filter_map(|(name, ty)| {
                let LetterType::Number(n) = ty else {
                    return None;
                };
                let system = match (self.wholes.get(name), n) {
                    (Some(System::Positive), Num::Int) => S::N,
                    (Some(System::NonNegative), Num::Int) | (_, Num::Nat) => S::N0,
                    (_, Num::Int) => S::Z,
                    (_, Num::Rat) => S::Q,
                    (_, Num::Real) => S::R,
                    (_, Num::Complex) => S::C,
                };
                Some((name.clone(), system))
            })
            .collect();
        for (name, system) in self.recorded_systems.iter() {
            // An integer a later line says is a natural number, `j ∈ ℕ` of
            // `let j = p − 1, an integer`.
            let system = match (system, self.wholes.get(name)) {
                (S::Z, Some(System::Positive)) => S::N,
                (S::Z, Some(System::NonNegative)) => S::N0,
                (s, _) => *s,
            };
            systems.insert(name.clone(), system);
        }
        systems
    }

    /// Whether the page says once that a term is in ℕ₀ (`citing::within`):
    /// n, k + 1 and 2k + 1 of letters in ℕ, as Metamath proves it from
    /// their introducing lines. Such a term goes where Lean wants a natural
    /// number as `(t).toNat`, and a power to it is a natural power.
    pub fn said_whole(&self, node: &Node) -> bool {
        let letters = self.page_systems();
        let given = self.said_once_given();
        let nonzero = |d: &Node| membership::nonzero(d, &given);
        // An integer by its letters and its build that a line of the
        // theorem says is at least 0, `p − 1` beside the hypothesis `p ≥ 1`
        // or the step `n − 1 ∈ ℕ₀`, as the check read the lines
        // (`whole_bounds`), is a whole number as surely as one its build
        // makes so, in every step alike.
        let integer = |t: &Node| membership::holds(t, rules::System::Z, &given);
        let bounded = |t: &Node, s: rules::System| {
            let least = match s {
                rules::System::N0 => 0,
                rules::System::N => 1,
                _ => return false,
            };
            integer(t)
                && self.whole_bounds.terms.iter().any(|b| {
                    b.least >= least && bounds::BoundsAsk::same(self, &b.term, t)
                })
        };
        // The count of a set known finite is a natural number.
        let counted = |t: &Node, s: rules::System| {
            rules::System::N0.within(s)
                && matches!((t.notation(), t.children()),
                    (CARDINALITY, [set]) if is_finite(&self.finite, set))
        };
        // What the one rule says over no lines, or what such a bound says.
        let said = |t: &Node, s: rules::System| {
            membership::holds(t, s, &given) || bounded(t, s) || counted(t, s)
        };
        citing::within(node, rules::System::N0, &letters, &nonzero, &said)
    }

    /// What the one membership rule reads over no lines (`membership::shown`):
    /// the letters the page puts in a number system once, as Lean holds
    /// them (`page_systems`).
    pub fn said_once_given(&self) -> membership::Facts<'a> {
        membership::Facts {
            facts: &[],
            letters: self.page_systems(),
            ranged: IndexMap::new(),
            typed: &[],
            in_sums: &[],
            // An entry is in ℝ or ℂ by the Lean type of its matrix; the rule
            // is asked here whether a term is whole or a divisor not zero,
            // which no entry is by its shape.
            shapes: Shapes::none(),
            targets: self.targets,
            ctx: self.ctx,
        }
    }

    /// What the set `a` counts holds, where `b` counts ∅: |S| beside |∅|.
    pub fn counted_beside_empty(&self, a: &Node, b: &Node) -> Option<Members> {
        let ([s], [e]) = (a.children(), b.children()) else {
            return None;
        };
        let counts = |n: &Node| n.notation() == CARDINALITY;
        if !counts(a) || !counts(b) || e.notation() != EMPTY_SET {
            return None;
        }
        self.set_members(s)
    }

    /// The line that says this term is an integer or a rational; None
    /// where none does.
    /// Whether a step names the term as a whole number, its `toNat` by a
    /// line saying it is at least 0 (`SaidInteger::back`), p − 1 from the
    /// requires line p − 1 ∈ ℕ₀.
    pub fn named_whole(&self, node: &Node) -> bool {
        self.whole_back(node).is_some()
    }

    /// Of a term a step names as a whole number by its `toNat`, the proof
    /// that its cast back is the term, `Int.toNat_of_nonneg h :
    /// ((t.toNat : ℕ) : ℤ) = t` (`SaidInteger::back`); None otherwise.
    pub fn whole_back(&self, node: &Node) -> Option<Printed> {
        self.said_integer(node).and_then(|s| s.back.clone())
    }

    fn said_integer(&self, node: &Node) -> Option<&SaidInteger> {
        if node.notation() == NUMERAL || self.integers.is_empty() {
            return None;
        }
        self.integers.iter().find(|s| s.term.spelt_alike(node))
    }

    /// This writer with `letter` bounded by the set it runs over, as a
    /// quantifier's letter is (`inside_binder`): the argument of a function
    /// the header lets, read in its domain.
    pub fn in_domain(&self, letter: &Node, set: &Node) -> Writer<'a> {
        let mut w = self.with_letters(self.letters.clone());
        w.bounds = self.inside_binder(letter, set);
        w
    }

    /// What is bound below inside a binder of `letter` over `set`: nothing
    /// of another letter by that name, and of the letter the least its set
    /// gives, as the checker recorded it (`PartBounds::binders`).
    pub fn inside_binder(&self, letter: &Node, set: &Node) -> SaidBounds {
        let key = bounds::binder_key(letter, &self.read_back(set));
        let least = match self.part_bounds.binders.get(&key) {
            Some(least) => *least,
            None => {
                self.missed(format!("the binder {letter:?} over {set:?}"));
                None
            }
        };
        bounds::inside_binder(&self.bounds, letter, least)
    }

    /// This writer knowing what `before`, the parts before a part of a
    /// formula, bound below, as the checker recorded it
    /// (`CheckedTheorem::part_bounds`); nothing more where it recorded
    /// nothing of them.
    pub fn knowing(&self, before: &[Node]) -> Writer<'a> {
        let mut w = self.with_letters(self.letters.clone());
        // No parts before the first, which bound nothing.
        if before.is_empty() {
            return w;
        }
        let asked: Vec<Node> = before.iter().map(|n| self.read_back(n)).collect();
        match self.part_bounds.before.get(&bounds::parts_key(&asked)) {
            Some(added) => w.bounds = self.bounds.with(&self.motive_bounds(added)),
            None => self.missed(format!("the parts before {before:?}")),
        }
        w
    }

    /// `node` as the line a substitution's motive is written from has it:
    /// the motive's letter read back as the side it stands for (`motive`);
    /// the node itself outside a motive.
    fn read_back(&self, node: &Node) -> Node {
        let Some(m) = &self.motive else {
            return node.clone();
        };
        // A part the letter is not in is the line's own, its bound letters as
        // the line writes them.
        if !node.names().contains(m.letter.as_str()) {
            return node.clone();
        }
        let put = Binding::from([(Symbol::of(&m.letter), m.stands_for.clone())]);
        matching::substitute_apart_by(node, &put, &self.grammar.binders())
    }

    /// What the line's parts bound, said of the motive's letter where they
    /// say it of the side it stands for (`motive`).
    fn motive_bounds(&self, said: &SaidBounds) -> SaidBounds {
        let Some(m) = &self.motive else {
            return said.clone();
        };
        let mut out = said.clone();
        for b in &mut out.terms {
            if b.term.spelt_alike(&m.stands_for) {
                b.term = Node::name(m.stands_for.sort().clone(), &m.letter);
            }
        }
        out
    }

    /// A lookup in `part_bounds` that found no entry for `what`, kept in
    /// `part_misses`.
    fn missed(&self, what: String) {
        self.part_misses.borrow_mut().push(what);
    }

    /// The greatest whole number the term is shown to be at least: by a
    /// line in scope, or by its form, a whole numeral, a natural number
    /// letter at 0, n! at 1, a sum of bounded terms at the sum of their
    /// bounds, a − c at a's bound less the numeral c, a product of terms at
    /// least 0 at the product, a power of a base at least 1 at 1. None where
    /// nothing bounds it.
    pub fn least(&self, node: &Node) -> Option<i64> {
        bounds::least(self, node)
    }

    /// Whether the term is at least 0 by the lines in scope or its form
    /// (`citing::bounds::nonnegative`).
    pub fn nonnegative(&self, node: &Node) -> bool {
        bounds::nonnegative(self, node)
    }

    /// Whether a real power or square root is Mathlib's real one: its base
    /// is at least 0, where Mathlib's `x ^ y` and `Real.sqrt x` are set.mm's
    /// principal value. Of any other base the principal value is complex,
    /// (−4)^(1/2) = 2i where Mathlib's real power gives 0, and the node is
    /// written in ℂ. True of every other node.
    pub fn principal_is_real(&self, node: &Node) -> bool {
        if bounds::principal_is_real(self, node) {
            return true;
        }
        // A base some line of the page shows at least 0 (`page_bounds`).
        node.children().first().is_some_and(|base| {
            self.page_bounds
                .terms
                .iter()
                .any(|b| b.least >= 0 && bounds::BoundsAsk::same(self, &b.term, base))
        })
    }

    /// Note the form a real power or square root is written in, where it is
    /// written (`Writer::number`), for `roots_written_both_ways`: not where
    /// a type is only asked of it, before the lines its step stands on are
    /// in scope.
    fn note_root_form(&self, node: &Node) {
        if !matches!(node.notation(), REAL_POWER | SQUARE_ROOT) {
            return;
        }
        let real = self.principal_is_real(node);
        let mut forms = self.root_forms.borrow_mut();
        let seen = forms.entry(node.by_shape()).or_default();
        match real {
            true => seen.real = true,
            false => seen.complex = true,
        }
    }

    /// A real power or square root this writer and those made from it wrote
    /// both as Mathlib's real one and as the principal one in ℂ, √(y − 3)
    /// before and after the line y − 3 ≥ 0: one term in two forms, which a
    /// step joining them would have to convert between. None where none
    /// was.
    pub fn roots_written_both_ways(&self) -> Option<String> {
        self.root_forms
            .borrow()
            .iter()
            .find(|(_, forms)| forms.real && forms.complex)
            .map(|(term, _)| self.grammar.print(&term.0))
    }
}

/// The two sides of an "and", as a page tree (`Writer::and_sides`) or as
/// Lean writes it: of several sentences, which group to the right, the
/// first and the rest.
#[derive(Clone, Copy, Debug)]
pub struct AndSides<T> {
    /// What stands before the "and".
    pub left: T,
    /// What stands after it.
    pub right: T,
}

/// The forms one real power or square root has been written in
/// (`Writer::root_forms`).
#[derive(Clone, Copy, Debug, Default)]
pub struct RootForms {
    /// Written as Mathlib's real one.
    pub real: bool,
    /// Written as the principal one in ℂ.
    pub complex: bool,
}

/// The term bracketed as an argument is, unless it binds as tightly:
/// `(Set.Icc a b)`, `A`.
pub fn as_argument(term: Printed) -> Printed {
    match term.prec() < MAX {
        true => super::tactics::bracket(term),
        false => term,
    }
}

/// The integers from a to b as a finite set: `Finset.Icc a b`.
pub fn icc(from: Printed, to: Printed) -> Printed {
    Printed::applied(
        "Finset.Icc",
        super::doc::Source::Mathlib,
        vec![from, to],
        LeanType::Set(Box::new(LeanType::Num(Num::Int))),
    )
}

/// ∅ told its type, `(∅ : Set α)`, which nothing else gives Lean.
pub fn empty_of_type(ty: LeanType) -> Printed {
    let empty = Printed::constant("∅", super::doc::Source::Core, ty.clone());
    Printed::cast(empty, ty)
}

/// A term in brackets that no precedence asks for, as Lean is given a
/// function value: `(g ∘ f)`.
fn paren(term: Printed) -> Printed {
    let ty = term.ty.clone();
    Printed {
        kind: super::doc::TermKind::Paren(Box::new(term)),
        ty,
    }
}

/// `∃ m : T, g ∧ said`: a witness of a type, with a condition on it where
/// there is one.
pub fn witnessed(
    m: String,
    ty: LeanType,
    guard: Option<Printed>,
    said: Printed,
) -> Printed {
    Printed::of(
        super::doc::TermKind::Quantified {
            quant: super::doc::Quant::Exists,
            letter: m,
            letter_ty: ty,
            guard: guard.map(Box::new),
            body: Box::new(said),
            bounded: false,
        },
        LeanType::Prop,
    )
}

/// An anonymous constructor, `⟨a, b⟩`: an "and" of proofs, or a witness and
/// its proof.
pub fn anonymous(parts: Vec<Printed>) -> Printed {
    Printed::of(
        super::doc::TermKind::Listed {
            brackets: super::doc::Brackets::Angle,
            items: parts,
        },
        LeanType::Prop,
    )
}

/// A set listed by its members, `{a, b}`.
pub fn listed_set(members: Vec<Printed>, ty: LeanType) -> Printed {
    Printed::of(
        super::doc::TermKind::Listed {
            brackets: super::doc::Brackets::Brace,
            items: members,
        },
        ty,
    )
}

/// The parts joined by `op`, which groups to the right, `a ∧ b ∧ c`: each
/// bracketed where it binds more loosely than `need`. None of no parts.
pub fn joined(op: super::doc::Op, parts: Vec<Printed>, need: u32) -> Option<Printed> {
    let wrap = |p: Printed| match p.prec() < need {
        true => super::tactics::bracket(p),
        false => p,
    };
    let mut parts = parts.into_iter().rev();
    let last = wrap(parts.next()?);
    Some(parts.fold(last, |rest, p| {
        Printed::infix(op, wrap(p), rest, LeanType::Prop)
    }))
}

/// Two propositions joined by "and".
pub fn conjunction(a: Printed, b: Printed) -> Route<Printed> {
    relation_of("∧", a, b)
}

/// A relation between two terms, `l op r`; declined for a symbol that is
/// no Lean relation.
pub fn relation_of(op: &str, l: Printed, r: Printed) -> Route<Printed> {
    match super::doc::Op::of(op) {
        Some(op) => Route::Built(Printed::infix(op, l, r, super::doc::LeanType::Prop)),
        None => Route::no(format!("the relation {op}")),
    }
}

/// A template's tree with each hole filled by the term for it; declined
/// where a hole has no argument.
fn fill(template: &Template, children: &[Printed]) -> Route<Printed> {
    match template.skeleton.instantiate(children) {
        Some(tree) => Route::Built(tree),
        None => Route::no("a template with a hole no argument fills"),
    }
}

/// The functions from one set to another, as Lean takes them
/// (`Writer::functions_from`).
struct FunctionsFrom {
    /// The type of such a function.
    ty: LetterType,
    /// The set it maps from, as Lean writes it.
    from: Printed,
    /// The set it maps into, as Lean writes it.
    to: Printed,
}

/// `Set.MapsTo f from to`: f takes each member of `from` into `to`.
fn maps_to(f: Printed, from: Printed, to: Printed) -> Printed {
    Printed::applied(
        "Set.MapsTo",
        super::doc::Source::Mathlib,
        vec![f, from, to],
        super::doc::LeanType::Prop,
    )
}

/// The letter a membership in a number system names its witness by, `∃ m :
/// ℕ, (m : ℚ) = x`: m, or where x has a letter m, as m/p does, the first of
/// m₀, m₁, … it has none of.
pub fn witness_letter(x: &Node) -> String {
    let used: Vec<String> = x
        .walk()
        .iter()
        .filter(|n| n.is_name())
        .map(|n| super::names::letter(&n.text()))
        .collect();
    let subscripts = ['₀', '₁', '₂', '₃', '₄', '₅', '₆', '₇', '₈', '₉'];
    iter::once("m".to_string())
        .chain(subscripts.iter().map(|s| format!("m{s}")))
        .chain((10..).map(|i| format!("m_{i}")))
        .find(|l| !used.contains(l))
        .expect("the letters m_10, m_11, … do not run out")
}

/// What a number system is to a letter in Lean.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum System {
    /// The page's ℕ, from 1: a natural number above 0.
    Positive,
    /// ℕ₀: a natural number.
    NonNegative,
    /// ℤ, ℚ, ℝ or ℂ: the type itself.
    Type(Num),
}

/// How Lean states that a number is in a number system, t ∈ S
/// (`Writer::member_form`): what the printer writes, and what a proof of
/// the membership proves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemberForm {
    /// By t's type alone, `True`: t of S's type or a narrower one, or a
    /// letter Lean holds in ℕ said to be in ℕ₀.
    Typed,
    /// The order the page's ℕ or ℕ₀ says of an integer t, `0 < t` or `0 ≤
    /// t`, with t at `at`: ℕ for a letter Lean holds in ℕ, ℤ otherwise.
    Ordered { order: &'static str, at: Num },
    /// The number of S's type that t, of a wider type, is: `∃ m : ℤ, ↑m =
    /// t`, and of ℕ and ℕ₀ with the order beside it, `∃ m : ℤ, 0 < m ∧ ↑m =
    /// t`.
    Witness(System),
}

/// The number system a `number-systems` node names, read by the one table
/// of signs (`rules::System::of_sign`), as Lean holds it.
pub fn system_of(set: &Node) -> Option<System> {
    S::of_sign(&set.text()).map(System::recorded)
}

/// Whether `set` is a number system Lean's type holds whole, ℤ, ℚ, ℝ or ℂ,
/// so that being in it is the type of what is in it and no fact: a letter
/// bound over it has no guard beside it, `∃ n : ℤ, …` where `∃ s ∈ S, …`
/// has one, a membership in it is no hypothesis, and a map into it needs no
/// `Set.MapsTo`.
pub fn whole_type(set: &Node) -> bool {
    matches!(system_of(set), Some(System::Type(_)))
}

impl System {
    /// The order the page's ℕ and ℕ₀ say of an integer beside its type, as
    /// Lean's relation of 0 to it, `0 < n` or `0 ≤ n`; None of a system
    /// Lean's type holds whole.
    pub fn order(self) -> Option<&'static str> {
        match self {
            System::Positive => Some("<"),
            System::NonNegative => Some("≤"),
            System::Type(_) => None,
        }
    }

    /// What a number system the checker names (`rules::System`) is to a
    /// letter in Lean: ℕ and ℕ₀ are integers with a fact, and the others
    /// their own types (`recorded_set_type`).
    pub fn recorded(system: S) -> System {
        match system {
            S::N => System::Positive,
            S::N0 => System::NonNegative,
            other => System::Type(recorded_set_type(other)),
        }
    }
}

/// The Lean types of a function from one number system to another, `A → B`
/// of `f : A → B`. A function into ℕ, whose values are above 0, is not one
/// Lean's ℕ says, so it has none here; one from ℕ, ℕ₀ or a range is a
/// function on all of ℤ, of which the page's facts say only what they say
/// of the part it names.
pub fn function_systems(from: &Node, to: &Node) -> Option<FunctionTypes> {
    // A function on a range of integers, a sum's term t : {a, …, b} → ℝ, or
    // on ℕ or ℕ₀, is a function on all of ℤ, of which what is said uses the
    // part the page names: a sum's index is an integer, and a natural
    // argument is cast up.
    let takes = if from.notation() == INTEGER_RANGE {
        Num::Int
    } else {
        match system_of(from)? {
            System::Positive | System::NonNegative => Num::Int,
            System::Type(n) => n,
        }
    };
    let gives = system_of(to)?;
    if gives == System::Positive {
        return None;
    }
    Some(FunctionTypes {
        from: takes,
        to: letter_type(gives),
    })
}

/// A symbol a define gives by recursion as a term writes it, `f♯⁽ᵏ⁾`
/// (`Writer::symbol_applied`).
pub struct SymbolApplied<'n, 's> {
    /// The function in its slot, f.
    pub slot: &'n Node,
    /// Its index, k.
    pub index: &'n Node,
    /// The symbol as the checker read it.
    pub symbol: &'s SymbolRecursion,
}

/// The Lean types of a function, `A → B` of `f : A → B`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FunctionTypes {
    /// The type of what it takes, `A`.
    pub from: Num,
    /// The type of what it gives, `B`.
    pub to: Num,
}

/// The kinds a map of one argument takes and gives, `f : α → β`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MapTypes {
    /// The kind of what it takes, `α`.
    pub from: Members,
    /// The kind of what it gives, `β`.
    pub to: Members,
}

/// The system the index of a sum or product in `node` is in, where one runs
/// over the letter `letter`: ℕ from 1, ℕ₀ from 0 (`citing::index_system`),
/// ℤ from any other start. None where no sum in it has that index.
pub fn index_letter_system(node: &Node, letter: &str) -> Option<System> {
    node.walk().iter().find_map(|n| {
        if !is_big_operator(n) {
            return None;
        }
        let (index, from) = match (over_range(n), n.children()) {
            (Some([index, from, _, _]), _) => (index.clone(), from.clone()),
            (None, [index, from, _, _]) => (index.clone(), from.clone()),
            _ => return None,
        };
        if !index.is_name() || &*index.text() != letter {
            return None;
        }
        Some(match citing::index_system(&from) {
            Some(rules::System::N) => System::Positive,
            Some(rules::System::N0) => System::NonNegative,
            _ => System::Type(Num::Int),
        })
    })
}

/// The system a letter running over a range is in, said once by the range
/// (`citing::range_system`): ℕ from 1, ℕ₀ from 0, ℤ from any other start.
pub fn range_letter_system(range: &Node) -> System {
    match citing::range_system(range) {
        Some(rules::System::N) => System::Positive,
        Some(rules::System::N0) => System::NonNegative,
        _ => System::Type(Num::Int),
    }
}

/// The Lean type of the members of a set of numbers in a system the checker
/// records (`CheckedTheorem::set_systems`): integers for ℕ, ℕ₀ and ℤ, as
/// `set_type` gives them.
pub fn recorded_set_type(system: rules::System) -> Num {
    match system {
        rules::System::N | rules::System::N0 | rules::System::Z => Num::Int,
        rules::System::Q => Num::Rat,
        rules::System::R => Num::Real,
        rules::System::C => Num::Complex,
    }
}

/// The Lean type a letter introduced in a number system takes: the page's ℕ
/// and ℕ₀ are integers, as set.mm's are complex numbers with a fact.
pub fn letter_type(system: System) -> Num {
    match system {
        System::Positive | System::NonNegative => Num::Int,
        System::Type(n) => n,
    }
}

/// The type of what a number system holds where it stands as a set: the
/// page's ℕ and ℕ₀ are sets of integers (`sets::set_term`), any other
/// system a set of its own type.
pub fn set_type(system: System) -> Num {
    match system {
        System::Positive | System::NonNegative => Num::Int,
        System::Type(n) => n,
    }
}

#[cfg(test)]
mod tests {
    use std::slice;

    use super::*;

    /// `a + b` of two letters, integers.
    fn sum_of_letters(a: &str, b: &str) -> Printed {
        let int = LeanType::Num(Num::Int);
        Printed::infix(
            super::super::doc::Op::PLUS,
            Printed::letter(a, int.clone()),
            Printed::letter(b, int.clone()),
            int,
        )
    }

    #[test]
    fn an_infix_template_brackets_by_lean_precedence() {
        let minus = Template::read("α, α → α: _1 - _2").expect("it reads");
        let sum = sum_of_letters("a", "b");
        // a + b − (a + b): the right side of a left-chaining operator is
        // bracketed at its own level, the left is not.
        let Route::Built(out) = fill(&minus, &[sum.clone(), sum]) else {
            panic!("the template fills");
        };
        assert_eq!(out.text(), "a + b - (a + b)");
    }

    #[test]
    fn an_argument_is_bracketed_unless_a_bracket_encloses_it() {
        let factorial = Template::read("ℕ → ℕ: Nat.factorial _1").expect("it reads");
        let n1 = Printed::infix(
            super::super::doc::Op::PLUS,
            Printed::letter("n", LeanType::Num(Num::Nat)),
            Printed::numeral("1", LeanType::Num(Num::Nat)),
            LeanType::Num(Num::Nat),
        );
        let Route::Built(applied) = fill(&factorial, slice::from_ref(&n1)) else {
            panic!("the template fills");
        };
        assert_eq!(applied.text(), "Nat.factorial (n + 1)");
        let floor = Template::read("ℝ → ℤ: ⌊_1⌋").expect("it reads");
        let Route::Built(enclosed) = fill(&floor, &[n1]) else {
            panic!("the template fills");
        };
        assert_eq!(enclosed.text(), "⌊n + 1⌋");
    }
}
