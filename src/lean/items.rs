//! The library's items in Lean: each sentence an item concludes is a
//! theorem whose statement is printed from the record, as the checker read
//! it, and whose proof is the record's `lean` entry for that sentence.
//!
//! A citation then applies a theorem that says exactly what the page reads,
//! and `lake build` checks each mapped record against Mathlib, as a
//! citation's test checks it against set.mm in the Metamath build.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::{iter, ptr};

use indexmap::IndexMap;
use rustc_hash::FxBuildHasher;

use super::doc::file::{Binder as Doc, DeclProof, Declaration};
use super::expr::{FunctionTypes, LetterType, Writer, GENERAL};
use super::names::{module_of, snake};
use super::sets::set_type_in;
use super::statement::{binders, Asked, Binder, MapDomain, StatedAt};
use super::templates::Num;
use crate::checker::record::SymbolRecursion;
use crate::checker::{written, CheckedCorpus};
use crate::citing::things::ThingTypes;
use crate::citing::{finite, number_sets, Group, HypothesisAt, Want};
use crate::corpus::define::{KindSaid, SlotKind, Thing};
use crate::corpus::{Called, ItemKind, Record};
use crate::formula::notation_id::NotationId;
use crate::formula::symbol::Symbol;
use crate::formula::{Binds, Node, Sort, Sorts, Whole};
use crate::notations::{
    ABSOLUTE_VALUE, ADDITIVE, APPLICATION, BICONDITIONAL, CARDINALITY, CLOSED_INTERVAL,
    COMMA_CONJUNCTION, CONDITIONAL, CONJUNCTION, DISJUNCTION, DIVIDED, DOMAIN,
    EMPTY_SET, EQUALITY, FINITE, FLOOR, FOR_ALL, FUNCTIONS_FROM, FUNCTION_TYPE,
    IMPLICATION, INCIDENT, INTEGER_RANGE, JOINS, LISTED_FOUR, LISTED_THREE, LISTED_TWO,
    LOGICAL_NOT, MEMBERSHIP, MULTIPLICATIVE, NAME, NUMBER_SYSTEMS, NUMERAL, ONE_TO_ONE,
    ONE_TO_ONE_ONTO, ONTO, OPEN_INTERVAL, ORDER, PERMUTATIONS, POWER, POWERSET,
    PRODUCT, PRODUCT_OVER, SET_OPERATIONS, SINGLETON, SUBSET, SUM, SUM_OVER, THERE_ARE,
    THERE_ARE_TWO, THERE_IS, UNARY_MINUS,
};
use crate::notations::{
    ADJUGATE, COLUMN_REPLACED, COMPLEX_MATRICES, COMPLEX_VECTORS, DETERMINANT,
    DOT_PRODUCT, IDENTITY_MATRIX, MATRIX_DIFFERENCE, MATRIX_ENTRY, MATRIX_INVERSE,
    MATRIX_NEGATION, MATRIX_OVER_NUMBER, MATRIX_POWER, MATRIX_PRODUCT, MATRIX_SIGMA,
    MATRIX_SUM, MINOR, ONE_BY_ONE_PRODUCT, SCALAR_TIMES_MATRIX, SIGN, TRACE, TRANSPOSE,
    VECTOR_ENTRY, ZERO_MATRIX, ZERO_VECTOR,
};
use crate::outcome::Route;
use crate::sorts::introduction::{Form, Introduction};

/// One sentence an item concludes, as Lean has it.
#[derive(Clone, Debug)]
pub struct Sentence {
    /// The theorem's full Lean name.
    pub decl: String,
    pub binders: Vec<Binder>,
    /// The sentence, as the checker read it.
    pub says: Node,
    /// The sentence in Lean.
    pub prop: super::expr::Printed,
    /// Where the item is a corpus theorem whose statement holds several
    /// sentences joined, the fields that take this one, `["2", "1"]` for
    /// `.2.1`.
    pub part: Vec<&'static str>,
    /// The arithmetic the page writes in the whole of the declaration's
    /// statement, what it asks included, which the gate's read-back
    /// compares with what Lean elaborated (`readback`).
    pub arithmetic: BTreeMap<String, usize>,
    /// What its general letters range over; None where it has none.
    pub general: Option<General>,
    /// The domain each of its maps is on, by the map's letter: the X of `f
    /// : X → W`, which a citation that gives f a value and X none takes
    /// from that value's domain.
    pub domains: IndexMap<String, super::expr::Printed>,
}

/// An item of the library in Lean: its sentences, counted across its
/// groups in order, as a citation counts them.
#[derive(Clone, Debug)]
pub struct Item {
    pub module: String,
    pub sentences: Vec<Sentence>,
    /// The record's `lean` entry for each sentence; empty for a corpus
    /// theorem, which its own file proves.
    pub proofs: Vec<String>,
}

/// What an item's general letters range over: the number type the record
/// puts them in, and the kind of ring a statement of that type needs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct General {
    /// ℂ or ℝ, as the record says.
    pub num: Num,
    /// Whether the statement divides, so that it holds in a field.
    pub field: bool,
    /// Whether it orders, so that it holds in an ordered ring.
    pub ordered: bool,
    /// Whether it takes a floor, so that it holds in a ring with one.
    pub floor: bool,
    /// Whether it casts a number system into the type, so that it holds in
    /// a ring of characteristic 0.
    pub cast: bool,
}

impl General {
    /// The Lean binders of the type and its class.
    pub fn binders(&self) -> String {
        // A domain, so that a statement that cancels a factor, or says a
        // product is 0 only where a factor is, holds; ℤ, ℚ, ℝ and ℂ are
        // all domains, and a field is one already.
        let ring = if self.field {
            format!("[Field {GENERAL}]")
        } else {
            format!("[CommRing {GENERAL}] [IsDomain {GENERAL}]")
        };
        let order = if self.ordered {
            format!(" [LinearOrder {GENERAL}] [IsStrictOrderedRing {GENERAL}]")
        } else {
            String::new()
        };
        let floor = if self.floor {
            format!(" [FloorRing {GENERAL}]")
        } else {
            String::new()
        };
        let cast = if self.cast {
            format!(" [CharZero {GENERAL}]")
        } else {
            String::new()
        };
        format!("{{{GENERAL} : Type*}} {ring}{order}{floor}{cast}")
    }
}

/// The notations a statement may use and hold in any ring of a kind: its
/// arithmetic, order, floor and connectives. A statement using any other, √
/// or π, is about ℝ or ℂ themselves.
const ALGEBRAIC: &[NotationId] = &[
    NAME,
    NUMERAL,
    ADDITIVE,
    MULTIPLICATIVE,
    POWER,
    UNARY_MINUS,
    EQUALITY,
    ORDER,
    ABSOLUTE_VALUE,
    FLOOR,
    CONJUNCTION,
    COMMA_CONJUNCTION,
    DISJUNCTION,
    LOGICAL_NOT,
    BICONDITIONAL,
    CONDITIONAL,
    IMPLICATION,
    MEMBERSHIP,
    NUMBER_SYSTEMS,
    SUM,
    PRODUCT,
    // Sums and products over a set, and what is said of the set, of things
    // or of numbers: these ask nothing of the ring the values are in.
    SUM_OVER,
    PRODUCT_OVER,
    FINITE,
    CARDINALITY,
    SUBSET,
    SET_OPERATIONS,
    EMPTY_SET,
    SINGLETON,
    LISTED_TWO,
    LISTED_THREE,
    LISTED_FOUR,
    POWERSET,
    FUNCTION_TYPE,
    ONE_TO_ONE,
    ONTO,
    ONE_TO_ONE_ONTO,
    FOR_ALL,
    THERE_IS,
    THERE_ARE,
    THERE_ARE_TWO,
    INTEGER_RANGE,
];

/// The matrices an item has: the sets its matrix and vector letters are
/// in, and those its maps into matrices give values in.
struct ItemMatrices<'n> {
    /// `the n × m matrices over ℂ` of each letter's or map's line.
    sets: Vec<&'n Node>,
    /// The letters of its maps into matrices, B of `B : {0, …, d} → the n ×
    /// n matrices over ℂ`, which it applies.
    maps: Vec<String>,
}

/// The matrix notations an item over K may use: each is Mathlib's or a
/// bridge's over any field (`corpus/lean-bridges/Matrices.lean`), and the
/// sets of matrices and vectors over ℂ, which K stands for. Those over ℝ
/// are not among them (`general_kind`).
const MATRIX_ALGEBRA: &[NotationId] = &[
    MATRIX_ENTRY,
    VECTOR_ENTRY,
    MATRIX_PRODUCT,
    ONE_BY_ONE_PRODUCT,
    DOT_PRODUCT,
    MATRIX_SUM,
    MATRIX_DIFFERENCE,
    MATRIX_NEGATION,
    SCALAR_TIMES_MATRIX,
    MATRIX_OVER_NUMBER,
    MATRIX_POWER,
    MATRIX_SIGMA,
    IDENTITY_MATRIX,
    ZERO_MATRIX,
    ZERO_VECTOR,
    COLUMN_REPLACED,
    MINOR,
    DETERMINANT,
    ADJUGATE,
    TRANSPOSE,
    MATRIX_INVERSE,
    TRACE,
    COMPLEX_MATRICES,
    COMPLEX_VECTORS,
    // A determinant's sum over the permutations, each signed: the
    // permutations of a set of integers and their signs, integers too.
    PERMUTATIONS,
    SIGN,
];

/// Whether an item's sentence holds of any ring of a kind, and which: where
/// the record puts a letter in ℂ or ℝ and the sentence uses only arithmetic,
/// order and connectives, it is said of any commutative ring, a field where
/// it divides, ordered where it orders, as Mathlib states such facts. A
/// citation then applies it in the citing claim's own type. So with
/// matrices over ℂ and what the bridges say of matrices over any field, a
/// product or a determinant: a real matrix cites it at ℝ.
fn general_kind(
    w: &Writer,
    group: &Group,
    says: &Node,
    functions: &[Node],
    free: &[FreeLetter],
    matrices: &ItemMatrices<'_>,
) -> Option<General> {
    // A letter a notation reads at ℝ itself holds the item to ℝ.
    if free.iter().any(|f| f.fixed) {
        return None;
    }
    // So do real matrices: a record over them may say what holds of ℝ
    // alone, that a characteristic polynomial's coefficients are real.
    let matrix_nums: Vec<Num> = matrices
        .sets
        .iter()
        .filter_map(|s| super::expr::entries_of(s))
        .collect();
    if matrix_nums.contains(&Num::Real) {
        return None;
    }
    let nodes: Vec<&Node> = group.asked().chain(iter::once(says)).collect();
    // What the letters are numbers of, and what its functions give: a sum's
    // term t : {a, …, b} → ℝ is a function into any ring of the kind.
    let given = functions
        .iter()
        .filter_map(|n| function_gives(w, n))
        .map(|(_, to)| to);
    let systems: Vec<Num> = nodes
        .iter()
        .filter_map(|n| super::statement::introduces(n))
        .map(|(_, s)| super::expr::letter_type(s))
        .chain(given)
        .chain(free.iter().map(|f| f.num))
        .chain(matrix_nums)
        .collect();
    let num = if systems.contains(&Num::Complex) {
        Num::Complex
    } else if systems.contains(&Num::Real) {
        Num::Real
    } else {
        return None;
    };
    // The item's own function letters may be applied; a library function,
    // cos, is about ℝ itself.
    // Its maps between sets of things, g of `g : Y → Z be one-to-one`, are
    // its own as well.
    let maps = nodes
        .iter()
        .copied()
        .chain(functions.iter())
        .filter_map(|n| {
            let mapping = matches!(
                n.notation(),
                FUNCTION_TYPE | ONE_TO_ONE | ONTO | ONE_TO_ONE_ONTO
            );
            match n.children().first() {
                Some(f) if mapping && f.is_name() => Some(f.text().to_string()),
                _ => None,
            }
        });
    // So is a letter a sum or a product runs over the permutations of a
    // set of integers, σ of a determinant's terms: what it gives is an
    // integer.
    let permutations = nodes.iter().flat_map(|n| n.walk()).filter_map(|p| {
        match (p.notation(), p.children()) {
            (SUM_OVER | PRODUCT_OVER, [x, set, _])
                if x.is_name() && set.notation() == PERMUTATIONS =>
            {
                Some(x.text().to_string())
            }
            _ => None,
        }
    });
    let own: Vec<String> = functions
        .iter()
        .filter_map(|n| function_gives(w, n))
        .map(|(f, _)| f)
        .chain(maps)
        .chain(matrices.maps.iter().cloned())
        .chain(permutations)
        .collect();
    let applies_own = |p: &Node| {
        p.notation() == APPLICATION
            && p.children()
                .first()
                .is_some_and(|f| own.iter().any(|o| *o == *f.text()))
    };
    let parts: Vec<Node> = nodes.iter().flat_map(|n| n.walk()).collect();
    if !parts.iter().all(|p| {
        ALGEBRAIC.contains(&p.notation())
            || MATRIX_ALGEBRA.contains(&p.notation())
            || applies_own(p)
    }) {
        return None;
    }
    // A quotient asks a field, and so does a power to an integer letter or
    // a negative exponent, which Lean takes only where there are inverses.
    let integers: Vec<String> = nodes
        .iter()
        .filter_map(|n| super::statement::introduces(n))
        .filter(|(_, s)| *s == super::expr::System::Type(Num::Int))
        .map(|(letter, _)| letter)
        .chain(
            free.iter()
                .filter(|f| f.num == Num::Int)
                .map(|f| f.name.clone()),
        )
        .collect();
    let integer_power = |p: &Node| {
        p.notation() == POWER
            && p.children().get(1).is_some_and(|e| {
                e.walk().iter().any(|n| {
                    integers.iter().any(|i| n.is_name() && *i == *n.text())
                        || n.notation() == UNARY_MINUS
                })
            })
    };
    // A number system named, x ∈ ℚ, is a cast into the type, which asks it
    // to have characteristic 0; a cast from ℚ asks a field.
    let systems_named: Vec<&Node> = parts
        .iter()
        .filter(|p| p.notation() == NUMBER_SYSTEMS)
        .collect();
    let cast = !systems_named.is_empty();
    // So do matrices: the bridges state their laws over a field.
    let field = parts
        .iter()
        .any(|p| p.spelling() == DIVIDED || integer_power(p))
        || systems_named.iter().any(|s| &*s.text() == "ℚ")
        || !matrices.sets.is_empty();
    let floor = parts.iter().any(|p| p.notation() == FLOOR);
    // An order between integers, b + 1 ≥ a of a range's ends, is an order
    // of ℤ and asks nothing of the ring. A letter in ℕ or ℕ₀ is an integer
    // in Lean, so n ≥ 2 of a size is one too.
    let whole: Vec<String> = nodes
        .iter()
        .filter_map(|n| super::statement::introduces(n))
        .filter(|(_, s)| {
            matches!(
                s,
                super::expr::System::Positive | super::expr::System::NonNegative
            )
        })
        .map(|(letter, _)| letter)
        .chain(integers.iter().cloned())
        .collect();
    let ordered = floor
        || parts.iter().any(|p| {
            p.notation() == ABSOLUTE_VALUE
                || (p.notation() == ORDER && !order_of_integers(p, &whole))
        });
    if num == Num::Complex && ordered {
        return None;
    }
    // A "there is" beside an order may say what holds of ℝ itself and not
    // of every ordered field: a natural number above any x, which a field
    // that is not Archimedean lacks.
    let exists = parts
        .iter()
        .any(|p| matches!(p.notation(), THERE_IS | THERE_ARE | THERE_ARE_TWO));
    if exists && ordered {
        return None;
    }
    Some(General {
        num,
        field,
        ordered,
        floor,
        cast,
    })
}

/// What a phrase's definition record says of its slots, which
/// `slot_binder` reads.
struct SlotSaid<'r> {
    record: &'r Record,
    /// The sorts the checker read the record's lines to give its letters.
    sorts: Option<&'r Sorts>,
    /// The set each condition of the define's `for` part puts its slot in,
    /// ℝ of `h ∈ ℝ` (`LibraryReading::slot_sets`).
    sets: Option<&'r IndexMap<String, Node>>,
    /// The item's sentences, which may take a function slot's domain, `x ∈
    /// the domain of f`.
    said: &'r [&'r Node],
    /// Whether the item compares numbers by order or integrates over
    /// reals, which puts a function of numbers among the reals.
    ordered: bool,
    /// Each symbol a define gives by recursion, by its notation's name
    /// (`LibraryReading::symbol_recursions`): f⁽ⁿ⁾ is a function of the
    /// type of the f in its slot.
    symbols: &'r IndexMap<String, SymbolRecursion>,
}

/// The Lean binder of a slot of a phrase's define, and of the set beside it
/// where it has one.
struct SlotBinder {
    ty: LetterType,
    /// The numbers of the function's companion domain set, `(D_f : Set
    /// ℝ)`, where the slot has one (`domain_sets`).
    domain: Option<Num>,
    /// The page's ℕ or ℕ₀ its `for` part puts it in, where it does: the
    /// slot is an integer, with its order beside it, `0 ≤ n`, as a
    /// theorem's letter of either is (`Writer::introduce`).
    whole: Option<super::expr::System>,
}

/// A slot of a phrase's define its `for` part puts in ℕ or ℕ₀
/// (`SlotBinder::whole`).
struct WholeSlot {
    name: String,
    system: super::expr::System,
}

impl WholeSlot {
    /// The slot's order beside its integer, `(hn : 0 ≤ n)`, as a theorem's
    /// `let n ∈ ℕ₀` states it (`statement::binders`). No line of the record
    /// states it: the `for` part is no hypothesis the groups ask.
    fn order_fact(&self) -> Route<Binder> {
        let Some(order) = self.system.order() else {
            return Route::no("an order of a slot in no whole numbers");
        };
        let name = super::names::letter(&self.name);
        let int = super::doc::LeanType::Num(Num::Int);
        super::expr::relation_of(
            order,
            super::expr::Printed::numeral("0", int.clone()),
            super::expr::Printed::letter(name.clone(), int),
        )
        .map(|says| Binder::Fact {
            name: format!("h{name}"),
            says,
            at: None,
        })
    }
}

/// The Lean binder a slot of a phrase's define takes, from what the record
/// says of it, in this order:
/// - a function its `for` or `where` part says it is: `f a function from
///   reals to reals` is `f : ℝ → ℝ`; `a is a function from numbers to
///   numbers` takes and gives reals where the item orders numbers, as its
///   sets of numbers do, and complex numbers where it does not;
/// - a function of numbers its sorts make it, typed as `numbers` is, the
///   f of `x ∈ the domain of f` alone, whose values nothing sorts, as well;
/// - a number its `for` part puts in ℤ, ℚ, ℝ or ℂ, `h ∈ ℝ`, of that type,
///   which holds the membership whole (`whole_type`); one it puts in ℕ or
///   ℕ₀, `n ∈ ℕ₀`, an integer with its order beside it.
///
/// A function's Lean type is total, so one whose domain the item's
/// sentences take, `the domain of f`, has a set of the numbers it takes
/// beside it, which stands for that domain.
///
/// None where the record says none of these, and the slot is typed as any
/// other letter of an item is.
fn slot_binder(said: &SlotSaid<'_>, slot: &str) -> Option<SlotBinder> {
    let numbers = match said.ordered {
        true => Num::Real,
        false => Num::Complex,
    };
    let num_of = |thing: Thing| match thing {
        Thing::Reals => Some(Num::Real),
        Thing::Numbers => Some(numbers),
        Thing::Points => None,
    };
    // The slot's domain is named by `the domain of f`, and by a symbol given
    // by recursion with f in its slot, f⁽ᵏ⁾, whose Lean function takes the
    // domain of the function in its slot (`lean::theorem::symbols`).
    let domain_named = said.said.iter().flat_map(|n| n.walk()).any(|n| {
        let names_domain = n.notation() == DOMAIN
            || said.symbols.contains_key(n.notation_name().as_ref());
        names_domain
            && n.children()
                .first()
                .is_some_and(|g| g.is_name() && *g.text() == *slot)
    });
    let function = |from: Num, to: Num| SlotBinder {
        ty: LetterType::function(from, to),
        domain: domain_named.then_some(from),
        whole: None,
    };
    let kind = said.record.slot_kinds.iter().find(|k| k.slot == slot);
    if let Some(SlotKind {
        kind: KindSaid::Function { from, to },
        ..
    }) = kind
    {
        return Some(function(num_of(*from)?, num_of(*to)?));
    }
    let of_function = |s: &Sort| {
        matches!(s.full(), Some(Whole::Function(from, to))
            if matches!(**from, Whole::Number)
                && matches!(**to, Whole::Number | Whole::Open))
    };
    if said
        .sorts
        .and_then(|s| s.get(slot))
        .is_some_and(of_function)
    {
        return Some(function(numbers, numbers));
    }
    let set = said.sets.and_then(|s| s.get(slot))?;
    // A slot in the domain of a function is a number of the type the
    // function takes: c of `c ∈ the domain of f⁽ⁿ⁾`, of f a function from
    // reals to reals, is a real.
    if let (DOMAIN, [g]) = (set.notation(), set.children()) {
        let function = match said.symbols.get(g.notation_name().as_ref()) {
            Some(_) => g.children().first()?,
            None => g,
        };
        if !function.is_name() || *function.text() == *slot {
            return None;
        }
        let FunctionTypes { from, .. } =
            slot_binder(said, &function.text())?.ty.of_one()?;
        return Some(SlotBinder {
            ty: LetterType::Number(from),
            domain: None,
            whole: None,
        });
    }
    let system = super::expr::system_of(set)?;
    Some(SlotBinder {
        ty: LetterType::Number(super::expr::letter_type(system)),
        domain: None,
        whole: system.order().map(|_| system),
    })
}

/// The Lean type of slot `slot` of the phrase define whose record is
/// `record`, read from the whole record as an item of it types the slot
/// (`slot_binder`): what a define's other Lean declarations, a symbol's
/// function among them, take the slot as. None where the record says
/// nothing of it, or where the slot has an order beside it, which such a
/// declaration does not take. A function slot's companion domain set is
/// the declaration's own to give, as a symbol's function takes one
/// (`lean::theorem::symbols`).
pub fn slot_type(
    checked: &CheckedCorpus,
    record: &Record,
    slot: &str,
) -> Option<LetterType> {
    let full = format!("{}/{}", record.module(), record.name);
    // What the record's groups ask and give, each phrase written out as its
    // meaning, as its item reads them (`item`).
    let phrases =
        written::library_phrases(&checked.corpus.records, &checked.library.groups);
    let graph = written::graph_letters(&record.hypotheses, &record.path);
    let groups: Vec<Group> = checked
        .library
        .groups
        .get(&full)
        .and_then(Option::as_ref)?
        .iter()
        .map(|g| {
            written::group_written(
                g,
                &phrases,
                &checked.grammar,
                graph.as_ref(),
                checked
                    .library
                    .function_types
                    .get(&full)
                    .map_or(&[][..], Vec::as_slice),
            )
        })
        .collect();
    let said: Vec<&Node> = groups
        .iter()
        .flat_map(|g| g.asked().chain(g.gives.iter()))
        .collect();
    let said = said.as_slice();
    let sorts = checked
        .corpus
        .records
        .iter()
        .position(|r| ptr::eq(r, record))
        .and_then(|i| checked.library.record_sorts.get(&i));
    let ordered = said
        .iter()
        .flat_map(|n| n.walk())
        .any(|n| n.notation() == ORDER);
    let said_of = SlotSaid {
        record,
        sorts,
        sets: checked.library.slot_sets.get(&full),
        said,
        ordered,
        symbols: &checked.library.symbol_recursions,
    };
    match slot_binder(&said_of, slot)? {
        SlotBinder {
            ty, whole: None, ..
        } => Some(ty),
        SlotBinder { .. } => None,
    }
}

/// The letter of a line `f : D → X` from a set of numbers into a set of
/// things, and its map type; None for any other line, or a letter already
/// typed.
fn map_into_things(w: &Writer, node: &Node) -> Option<(String, LetterType)> {
    let [f, from, to] = node.children() else {
        return None;
    };
    if node.notation() != FUNCTION_TYPE
        || !f.is_name()
        || w.letters.contains_key(f.text().as_str())
    {
        return None;
    }
    match (w.set_members(from)?, w.set_members(to)?) {
        (
            from @ super::expr::Members::Numbers(_),
            to @ super::expr::Members::Things(_),
        ) => Some((f.text().to_string(), LetterType::map(from, to))),
        _ => None,
    }
}

/// A letter an item lets in a set of maps, typed once the numbers the set
/// is made of are (`holds_maps`).
struct MapMember {
    name: String,
    set: Node,
}

/// Whether the set's members are maps: the permutations of a set, or the
/// functions from one set to another.
fn holds_maps(set: &Node) -> bool {
    matches!(set.notation(), PERMUTATIONS | FUNCTIONS_FROM)
}

/// The letter of a line `X : D → the n × m matrices over ℂ`, a map into a
/// set of matrices; None for any other line. The line is typed with the
/// hypotheses, after the numbers the sizes are made of
/// (`statement::introduces_in_set`).
fn map_into_matrices(w: &Writer, node: &Node) -> Option<Symbol> {
    match (node.notation(), node.children()) {
        (FUNCTION_TYPE, [f, _, to]) if f.is_name() && w.matrix_letter(to).is_some() => {
            Some(f.text())
        }
        _ => None,
    }
}

/// The letters the lines put where a graph's words put an edge or a vertex,
/// each with what it is a member of: the edge of "a joins u and w" or "x is
/// incident with a" a member of the edges, the others of the vertices.
fn graph_word_letters(
    said: &[Node],
    vertex: &super::expr::Members,
    edge: &super::expr::Members,
) -> Vec<(String, super::expr::Members)> {
    let mut out: Vec<(String, super::expr::Members)> = Vec::new();
    for n in said.iter().flat_map(|n| n.walk()) {
        let places: Vec<(&Node, &super::expr::Members)> =
            match (n.notation(), n.children()) {
                (JOINS, [a, u, w]) => {
                    vec![(a, edge), (u, vertex), (w, vertex)]
                }
                (INCIDENT, [x, a]) => vec![(x, vertex), (a, edge)],
                _ => Vec::new(),
            };
        for (letter, members) in places {
            if letter.is_name() && !out.iter().any(|(l, _)| *l == *letter.text()) {
                out.push((letter.text().to_string(), members.clone()));
            }
        }
    }
    out
}

/// What a graph's vertex or edge set holds, the set given its binder where
/// the item has not typed it already: things of the type the item's sorts
/// give it.
fn graph_part(
    w: &mut Writer,
    statements: &mut Vec<Binder>,
    things: &ThingTypes,
    name: &str,
) -> super::expr::Members {
    if let Some(LetterType::Set(m)) = w.letters.get(name) {
        return m.clone();
    }
    let m = super::expr::Members::Things(things.of_letter(name));
    let ty = LetterType::Set(m.clone());
    w.letters.insert(name.to_string(), ty.clone());
    statements.push(Binder::Letter {
        name: super::names::letter(name),
        page: name.to_string(),
        ty,
        general: false,
    });
    m
}

/// The function letter of a function line into a number system and the
/// type of its values: t : {a, …, b} → ℝ between number systems, or t : X
/// → ℝ from a set of things. None for any other line.
fn function_gives(w: &Writer, node: &Node) -> Option<(String, Num)> {
    if let Some((f, LetterType::Function { to, .. })) =
        super::statement::introduces_function(w, node)
    {
        return Some((f, to));
    }
    let [f, _, to] = node.children() else {
        return None;
    };
    match super::expr::system_of(to) {
        Some(super::expr::System::Type(n))
            if node.notation() == FUNCTION_TYPE && f.is_name() =>
        {
            Some((f.text().to_string(), n))
        }
        _ => None,
    }
}

/// Whether an order is between integers only: every letter in it one of
/// the integer letters given, and at least one letter.
fn order_of_integers(order: &Node, integers: &[String]) -> bool {
    let walked = order.walk();
    walked.iter().any(|n| n.is_name())
        && walked
            .iter()
            .all(|n| !n.is_name() || integers.iter().any(|i| *i == *n.text()))
}

/// A letter of an item no line introduces, the x of "x ∈ ℚ ↔ …".
pub struct FreeLetter {
    pub name: String,
    /// What it is a number of: ℂ, set.mm's widest; ℝ where the statement
    /// orders it, since ℂ has no order; or ℤ where it puts it in a range.
    pub num: Num,
    /// Whether a notation reads it at ℝ itself, "x is irrational", which
    /// holds it there.
    pub fixed: bool,
}

/// The group's letters no fact it asks and no function type of the item's
/// introduces, and what each is a number of.
fn free_letters(
    group: &Group,
    says: &Node,
    functions: &[Node],
    points: &[String],
    w: &Writer,
    binders: &IndexMap<NotationId, Binds, FxBuildHasher>,
) -> Vec<FreeLetter> {
    let stated: Vec<Node> = group
        .asked()
        .cloned()
        .chain(iter::once(says.clone()))
        .collect();
    let statements = statement_letters(&stated, w);
    let ordered: BTreeSet<String> = stated
        .iter()
        .flat_map(|n| n.walk())
        .filter(|n| n.notation() == ORDER)
        .flat_map(|n| n.names())
        .collect();
    // A range's member is an integer, and so is a letter that stands as a
    // range's end, the k of {1, …, k}: set.mm's ranges are of integers.
    // A letter a count is compared with, n of "n ≤ |W|", is a natural
    // number: a count is one, or ∞ (`sets::count_term`), and Lean compares
    // the two in ℕ∞, which holds the naturals.
    let beside_count: BTreeSet<String> = stated
        .iter()
        .flat_map(|n| n.walk())
        .filter(|n| matches!(n.notation(), EQUALITY | ORDER))
        .flat_map(|n| match n.children() {
            [a, b] if w.counts(b) && a.is_name() => vec![a.text().to_string()],
            [a, b] if w.counts(a) && b.is_name() => vec![b.text().to_string()],
            _ => Vec::new(),
        })
        .collect();
    let in_range: BTreeSet<String> = stated
        .iter()
        .flat_map(|n| n.walk())
        .flat_map(|n| {
            let ends: Vec<String> = match n.notation() {
                INTEGER_RANGE => n
                    .children()
                    .iter()
                    .filter(|c| c.is_name())
                    .map(|c| c.text().to_string())
                    .collect(),
                _ => Vec::new(),
            };
            super::statement::range_letter(&n).into_iter().chain(ends)
        })
        .collect();
    // A power's exponent the statement puts in ℕ, ℕ₀ or ℤ, the n of "n ∈ ℕ
    // and z^n = w", is an integer: Lean raises to integers only, and of any
    // other n the statement is false. A letter put in ℕ that is no exponent,
    // the n of a triangular number, may be cited at a real, and keeps ℂ.
    let said_integer: BTreeSet<String> = stated
        .iter()
        .flat_map(|n| n.walk())
        .filter_map(|n| super::statement::introduces(&n))
        .filter(|(_, s)| super::expr::letter_type(*s) == Num::Int)
        .map(|(letter, _)| letter)
        .collect();
    let exponents: BTreeSet<String> = stated
        .iter()
        .flat_map(|n| n.walk())
        .filter(|n| n.notation() == POWER)
        .filter_map(|n| {
            n.children()
                .get(1)
                .filter(|e| e.is_name())
                .map(|e| e.text().to_string())
        })
        .collect();
    // An interval's ends are real, as `sets` writes them.
    let mut fixed: BTreeSet<String> = stated
        .iter()
        .flat_map(|n| n.walk())
        .filter(|n| matches!(n.notation(), CLOSED_INTERVAL | OPEN_INTERVAL))
        .flat_map(|n| n.children().to_vec())
        .filter(|end| end.is_name())
        .map(|end| end.text().to_string())
        .collect();
    for n in stated.iter().flat_map(|n| n.walk()) {
        let Route::Built(t) = w.template(&n) else {
            continue;
        };
        for (slot, child) in t.holes.iter().zip(n.children()) {
            if matches!(slot, super::templates::Slot::Fixed(Num::Real))
                && child.is_name()
            {
                fixed.insert(child.text().to_string());
            }
        }
    }
    // A letter the statement itself puts in ℝ, the x of "x is irrational
    // means x ∈ ℝ and x ∉ ℚ", is held there as a notation's ℝ slot holds
    // it: a general field has no ℝ inside it to say the membership in.
    fixed.extend(
        stated
            .iter()
            .flat_map(|n| n.walk())
            .filter_map(|n| super::statement::introduces(&n))
            .filter(|(_, s)| super::expr::letter_type(*s) == Num::Real)
            .map(|(letter, _)| letter),
    );
    let introduced: Vec<String> = group
        .asked()
        .chain(functions)
        .filter_map(|n| {
            super::statement::range_letter(n)
                .or_else(|| function_gives(w, n).map(|(l, _)| l))
                .or_else(|| super::statement::introduces(n).map(|(l, _)| l))
        })
        .collect();
    group
        .free_names(binders)
        .into_iter()
        .filter(|name| {
            !group.functions.contains(name)
                && !group.identities.contains(name)
                && !statements.contains(name)
                && !introduced.contains(name)
        })
        .map(|name| {
            let real = ordered.contains(&name) || fixed.contains(&name);
            // A member of a range the item names, the k of "k ∈ {1, …, n}
            // ↔ k ∈ ℕ and k ≤ n", is an integer, as a range letter is in a
            // theorem: of any other k both sides are false.
            let num = if points.contains(&name) {
                Num::Complex
            } else if beside_count.contains(&name) {
                Num::Nat
            } else if in_range.contains(&name)
                || (said_integer.contains(&name) && exponents.contains(&name))
            {
                Num::Int
            } else if real {
                Num::Real
            } else {
                Num::Complex
            };
            FreeLetter {
                num,
                fixed: fixed.contains(&name) || points.contains(&name),
                name,
            }
        })
        .collect()
}

/// The function letter of a function into numbers and its type, alone or
/// one-to-one or onto: of `f : D → ℝ` between sets of numbers that are
/// not both number systems, a
/// function of the numbers' types; of `t : X → ℝ` from a set of things, a
/// map from those into the numbers. None for any other node.
fn function_into_numbers(
    w: &super::expr::Writer,
    node: &Node,
) -> Option<(String, LetterType)> {
    let [f, from, to] = node.children() else {
        return None;
    };
    let typed = matches!(
        node.notation(),
        FUNCTION_TYPE | ONE_TO_ONE | ONTO | ONE_TO_ONE_ONTO
    );
    if !typed || !f.is_name() {
        return None;
    }
    match (w.set_members(from)?, w.set_members(to)?) {
        (super::expr::Members::Numbers(a), super::expr::Members::Numbers(b)) => {
            Some((f.text().to_string(), LetterType::function(a, b)))
        }
        (from, to @ super::expr::Members::Numbers(_)) => {
            Some((f.text().to_string(), LetterType::map(from, to)))
        }
        _ => None,
    }
}

/// A set letter named in a function's type that has no type yet, given the
/// one its sort makes and a binder for it.
fn type_named_set(
    w: &mut Writer,
    statements: &mut Vec<Binder>,
    sorts: Option<&Sorts>,
    things: &ThingTypes,
    set: &Node,
) {
    let unbound = set.is_name() && !w.letters.contains_key(set.text().as_str());
    if let Some(ty) = unbound
        .then(|| set_type_in(sorts, things, &set.text()))
        .flatten()
    {
        w.letters.insert(set.text().to_string(), ty.clone());
        statements.push(Binder::Letter {
            name: super::names::letter(&set.text()),
            page: set.text().to_string(),
            ty,
            general: false,
        });
    }
}

/// The letters that stand where a statement stands: a whole sentence, or a
/// part an "and", "or", "not", "if" or "↔" joins, the P and Q of a rule of
/// reasoning.
fn statement_letters(sentences: &[Node], w: &Writer) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for s in sentences {
        if s.is_name() {
            out.insert(s.text().to_string());
        }
        for n in s.walk() {
            let joins = w.is_and(&n)
                || matches!(
                    n.notation(),
                    BICONDITIONAL
                        | CONDITIONAL
                        | DISJUNCTION
                        | IMPLICATION
                        | LOGICAL_NOT
                );
            if joins {
                out.extend(
                    n.children()
                        .iter()
                        .filter(|c| c.is_name())
                        .map(|c| c.text().to_string()),
                );
            }
        }
    }
    out
}

/// The prefix a citation writes before an item of this kind.
pub fn prefix(record: &Record) -> &'static str {
    ItemKind::of_record(record).prefix()
}

/// The module that holds a record's items: `Parley.Items.Stdlib.Divisibility`
/// for the records of `corpus/stdlib/divisibility.records`.
pub fn items_module(record: &Record) -> String {
    items_module_of(record.module())
}

/// The Lean module holding the items of the records of a module of the
/// library, `Parley.Items.Tests.…`.
pub fn items_module_of(module: &str) -> String {
    module_of(&format!("items/{module}"))
}

/// The record of an item, by its full name.
pub fn record_of<'c>(records: &'c [Record], full: &str) -> Option<&'c Record> {
    records
        .iter()
        .find(|r| format!("{}/{}", r.module(), r.name) == full)
}

/// The item a record states, in Lean; declined where a sentence of it does
/// not print. The record's `lean-proof` field holds one proof for each sentence,
/// set apart by ` ; `.
/// A record's line letting a group, `let G be a group with operation · and
/// identity e`: the group's name, its identity's, and the line's text, by
/// which its reading is told among what the item asks.
struct GroupLine {
    group: String,
    identity: String,
    text: String,
}

/// Each line of the record that lets a group.
fn group_lines(record: &Record) -> Vec<GroupLine> {
    record
        .hypotheses
        .iter()
        .filter_map(|h| {
            let body = h.body(&record.path);
            match Introduction::read(body.clone()).form {
                Form::Group {
                    group, identity, ..
                } => Some(GroupLine {
                    group,
                    identity,
                    text: body.text().to_string(),
                }),
                _ => None,
            }
        })
        .collect()
}

/// The letters the record's lines let as points, `let P be a point`: each
/// is a complex number, whatever an order or an arithmetic around it asks.
fn point_letters(record: &Record) -> Vec<String> {
    record
        .hypotheses
        .iter()
        .filter_map(|h| match Introduction::read(h.body(&record.path)).form {
            Form::Point(name) => Some(name),
            _ => None,
        })
        .collect()
}

/// A letter the record's lines let as a matrix or a vector, with what its
/// line says of it, `A ∈ the n × n matrices over ℝ`.
struct ShapedLetter {
    name: String,
    member: Node,
    /// The record's hypothesis that lets it.
    line: usize,
}

/// The letters the record's lines let as matrices and vectors
/// (`ShapedLetter`), as the checker read them (`LibraryReading::shapes`).
fn shaped_letters(said: &[Want]) -> Vec<ShapedLetter> {
    said.iter()
        .filter_map(|want| match (want.tree.notation(), want.tree.children()) {
            (MEMBERSHIP, [x, _]) if x.is_name() => Some(ShapedLetter {
                name: x.text().to_string(),
                member: want.tree.clone(),
                line: want.at.line,
            }),
            _ => None,
        })
        .collect()
}

/// A function slot of a phrase's define that `slot_binder` gives a
/// companion domain set, with the numbers the set holds.
struct UntypedFunction {
    name: String,
    num: Num,
}

/// The set a define's function takes for its domain where no line types
/// it, `(D_f : Set ℝ)` beside `(f : ℝ → ℝ)`: the Lean function is total,
/// and the meaning speaks of the points f is defined at.
struct DomainSet {
    /// The function's letter on the page.
    function: String,
    /// The set's Lean name.
    name: String,
    ty: LetterType,
}

/// A set of its own for each function `slot_binder` gives one, held as
/// that function's domain in `w`, so that `the domain of f` is the set. Its
/// name is `D_` and the function's, primed until no letter of the item has
/// it.
fn domain_sets(
    w: &mut Writer,
    untyped: &[UntypedFunction],
    free: &[FreeLetter],
) -> Vec<DomainSet> {
    let mut out: Vec<DomainSet> = Vec::new();
    for f in untyped {
        let taken = |name: &str| {
            free.iter().any(|l| super::names::letter(&l.name) == name)
                || w.letters.keys().any(|l| super::names::letter(l) == name)
                || out.iter().any(|d| d.name == name)
        };
        let mut name = format!("D_{}", super::names::letter(&f.name));
        while taken(&name) {
            name.push('\'');
        }
        let ty = LetterType::Set(super::expr::Members::Numbers(f.num));
        w.domains.insert(
            f.name.clone(),
            super::expr::Printed::letter(name.clone(), ty.lean_type()),
        );
        out.push(DomainSet {
            function: f.name.clone(),
            name,
            ty,
        });
    }
    out
}

pub fn item(writer: &Writer, checked: &CheckedCorpus, record: &Record) -> Route<Item> {
    let full = format!("{}/{}", record.module(), record.name);
    let Some(Some(groups)) = checked.library.groups.get(&full) else {
        return Route::no(format!("{full} has no reading as an item"));
    };
    let module = items_module(record);
    let base = format!("{}_{}", prefix(record), snake(&record.name));
    let total: usize = groups.iter().map(|g| g.gives.len()).sum();
    let mut sentences = Vec::new();
    let groups_let = group_lines(record);
    let points = point_letters(record);
    // A phrase a define gives is written out as its meaning, as a theorem's
    // page is (`checker::written`).
    let phrases =
        written::library_phrases(&checked.corpus.records, &checked.library.groups);
    let facts = checked.library.item_facts.get(&full);
    let graph = written::graph_letters(&record.hypotheses, &record.path);
    let groups: Vec<Group> = groups
        .iter()
        .map(|g| {
            written::group_written(
                g,
                &phrases,
                writer.grammar,
                graph.as_ref(),
                checked
                    .library
                    .function_types
                    .get(&full)
                    .map_or(&[][..], Vec::as_slice),
            )
        })
        .collect();
    for (gi, group) in groups.iter().enumerate() {
        // What the checker read the group's lines to say of its terms
        // (`LibraryReading::item_facts`).
        let Some(read) = facts.and_then(|f| f.get(gi)) else {
            return Route::no("an item group the checker read no facts of");
        };
        for (si, says) in group.gives.iter().enumerate() {
            let mut w = Writer::new(
                writer.grammar,
                writer.templates,
                writer.ctx,
                writer.targets,
                writer.commuting,
                writer.symbols,
            );
            for g in &groups_let {
                w.letters.insert(g.group.clone(), LetterType::Group);
                w.letters
                    .insert(g.identity.clone(), LetterType::Identity(g.group.clone()));
            }
            w.bounds = read.bounds.clone();
            w.part_bounds = Rc::new(read.part_bounds.clone());
            w.function_systems = Rc::new(read.function_systems.clone());
            let typed: &[Want] = checked
                .library
                .function_types
                .get(&full)
                .map_or(&[], Vec::as_slice);
            let function_trees: Vec<Node> =
                typed.iter().map(|t| t.tree.clone()).collect();
            let functions = function_trees.as_slice();
            let free = free_letters(
                group,
                says,
                functions,
                &points,
                &w,
                &writer.grammar.binders(),
            );
            // A letter the record's sorts make a set, a member of one or a
            // map between sets, `let Y be a set`: of Lean's `Set α`, and no
            // number the item's general type is chosen for.
            let sorts = checked
                .corpus
                .records
                .iter()
                .position(|r| ptr::eq(r, record))
                .and_then(|i| checked.library.record_sorts.get(&i));
            let lines: Vec<&Node> = functions
                .iter()
                .chain(group.asked())
                .chain(iter::once(says))
                .collect();
            let graph_sets: Vec<String> = graph
                .iter()
                .flat_map(|g| [g.vertices.clone(), g.edges.clone()])
                .collect();
            let things = ThingTypes::read(&graph_sets, &lines, sorts);
            w.things = Rc::new(things.clone());
            // A set the item's hypotheses say is finite is counted as a
            // natural number; one only its conclusion says is, X of "if
            // |X| = m then X is finite", is not, as the count comes first.
            w.finite_from(&read.finite);
            // Within the "then" of an "if" in the item, the sets its "if"
            // makes finite, as the checker records them of a theorem's own
            // sentences (`citing::finite::finite_under`).
            w.finite_under = Rc::new(finite::finite_under(lines.iter().copied()));
            let mut sets: Vec<(String, LetterType)> = free
                .iter()
                .filter_map(|f| {
                    set_type_in(sorts, &things, &f.name).map(|ty| (f.name.clone(), ty))
                })
                .collect();
            for (name, ty) in &sets {
                w.letters.insert(name.clone(), ty.clone());
            }
            // A property of numbers, `P be a property of the elements of ℕ`,
            // is of the numbers of the set the checker read it to be of.
            let domains = checked.library.property_domains.get(&full);
            for (name, domain) in domains.into_iter().flatten() {
                if w.letters.contains_key(name) || !free.iter().any(|f| f.name == *name)
                {
                    continue;
                }
                if let Some(m @ super::expr::Members::Numbers(_)) =
                    w.set_members(domain)
                {
                    let ty = LetterType::Property(m);
                    w.letters.insert(name.clone(), ty.clone());
                    sets.push((name.clone(), ty));
                }
            }
            // A letter the sorts leave out that stands as a member of a set,
            // the u of "u ∈ Y ∖ Z", is a member of that set's kind.
            let said: Vec<&Node> = group.asked().chain(iter::once(says)).collect();
            // A set of numbers, which its sort does not say the type of, is
            // of the numbers the item puts it among: D of D ⊆ ℝ, D ∈ 𝒫ℝ.
            // Or of the numbers of a set it is joined with or taken from:
            // c of {1, …, i} ∖ c is a set of integers.
            let systems = read.set_systems.get(si).cloned().unwrap_or_default();
            for (name, system) in systems {
                let ty = LetterType::Set(super::expr::Members::Numbers(
                    super::expr::recorded_set_type(system),
                ));
                let free_letter = free.iter().any(|f| f.name == name);
                if free_letter && !w.letters.contains_key(&name) {
                    w.letters.insert(name.clone(), ty.clone());
                    sets.push((name, ty));
                }
            }
            // A function a line the item asks says is one-to-one or onto,
            // `f : X → X be one-to-one` of X ⊆ ℤ, takes its type from the
            // sets that line names, once those have theirs.
            for node in &said {
                if let Some((name, ty)) = function_into_numbers(&w, node) {
                    let free_letter = free.iter().any(|f| f.name == name);
                    if free_letter && !w.letters.contains_key(&name) {
                        w.letters.insert(name.clone(), ty.clone());
                        sets.push((name, ty));
                    }
                }
            }
            // Any other set of numbers is of reals where the item compares
            // numbers by order, and of complex
            // numbers where it does neither, as its number letters are
            // (`free_letters`).
            let ordered = said
                .iter()
                .flat_map(|n| n.walk())
                .any(|n| n.notation() == ORDER);
            let of_numbers = |s: &Sort| {
                matches!(s.full(), Some(Whole::Set(m))
                    if matches!(**m, Whole::Number))
            };
            // A set named only in a function's type, the X of `f : X → ℝ`,
            // is one of them too.
            let in_types = functions
                .iter()
                .flat_map(|n| n.children().iter().skip(1))
                .filter(|s| s.is_name())
                .map(|s| s.text().to_string());
            let names: Vec<String> = free
                .iter()
                .map(|f| f.name.clone())
                .chain(in_types)
                .collect();
            for name in names {
                let sorted = sorts.and_then(|s| s.get(name.as_str()));
                if w.letters.contains_key(&name) || !sorted.is_some_and(of_numbers) {
                    continue;
                }
                // The set a function maps from, where the item applies the
                // function only at members of a range, t(k) of k ∈ {a, …,
                // b}, is a set of integers.
                let at_integers =
                    number_sets::domain_at_integers(&name, functions, &said);
                let num = match (at_integers, ordered) {
                    (true, _) => Num::Int,
                    (false, true) => Num::Real,
                    (false, false) => Num::Complex,
                };
                let ty = LetterType::Set(super::expr::Members::Numbers(num));
                w.letters.insert(name.clone(), ty.clone());
                sets.push((name, ty));
            }
            // Each slot of a phrase's define, typed by what the record says
            // of it, and a function's companion domain set beside it
            // (`slot_binder`).
            let typed_by_line = |name: &str| {
                functions.iter().chain(said.iter().copied()).any(|n| {
                    n.notation() == FUNCTION_TYPE
                        && n.children().first().is_some_and(|f| *f.text() == *name)
                })
            };
            let mut untyped: Vec<UntypedFunction> = Vec::new();
            let mut whole_slots: Vec<WholeSlot> = Vec::new();
            for f in free.iter().filter(|_| record.phrase.is_some()) {
                if w.letters.contains_key(&f.name) || typed_by_line(&f.name) {
                    continue;
                }
                let said_of = SlotSaid {
                    record,
                    sorts,
                    sets: checked.library.slot_sets.get(&full),
                    said: &said,
                    ordered,
                    symbols: &checked.library.symbol_recursions,
                };
                let Some(binder) = slot_binder(&said_of, &f.name) else {
                    continue;
                };
                w.letters.insert(f.name.clone(), binder.ty.clone());
                if let Some(system) = binder.whole {
                    w.introduce(&f.name, system);
                    whole_slots.push(WholeSlot {
                        name: f.name.clone(),
                        system,
                    });
                }
                sets.push((f.name.clone(), binder.ty));
                if let Some(num) = binder.domain {
                    untyped.push(UntypedFunction {
                        name: f.name.clone(),
                        num,
                    });
                }
            }
            let domain_sets = domain_sets(&mut w, &untyped, &free);
            let listed = |n: &Node| {
                matches!(
                    n.notation(),
                    SINGLETON | LISTED_TWO | LISTED_THREE | LISTED_FOUR
                )
            };
            let of_no_number = |n: &Node| {
                n.is_name()
                    && free.iter().any(|f| *f.name == *n.text())
                    && !n.sort().is("number")
            };
            // {u, w} where no letter of it has a number's sort, a pair of
            // elements of any sort, wherever it stands: each is a thing, and
            // the statement holds of numbers as of any other type. Ahead of
            // the memberships below, so that x of x ∈ {u, w} is one too.
            for n in said.iter().flat_map(|n| n.walk()) {
                if listed(&n) && n.children().iter().all(of_no_number) {
                    for t in n.children() {
                        if !sets.iter().any(|(s, _)| *s == *t.text()) {
                            let ty = LetterType::Member(super::expr::Members::Things(
                                things.of_letter(&t.text()),
                            ));
                            w.letters.insert(t.text().to_string(), ty.clone());
                            sets.push((t.text().to_string(), ty));
                        }
                    }
                }
            }
            // A member of a set of maps whose set is made of numbers no line
            // has typed yet, σ of `σ ∈ the permutations of {1, …, n}`, is a
            // map and never a number: it is typed once the numbers are.
            let mut of_maps: Vec<MapMember> = Vec::new();
            for n in said.iter().flat_map(|n| n.walk()) {
                let [x, set] = n.children() else {
                    continue;
                };
                let member = n.notation() == MEMBERSHIP
                    && x.is_name()
                    && free.iter().any(|f| *f.name == *x.text())
                    && !sets.iter().any(|(s, _)| *s == *x.text());
                // Typed as it is met, so that a later set made of it, the gH
                // of u ∈ gH after g ∈ G, has a type too.
                match member.then(|| w.members_of(set)) {
                    Some(Some(m)) => {
                        w.letters.insert(x.text().to_string(), m.letter());
                        sets.push((x.text().to_string(), m.letter()));
                    }
                    Some(None) if holds_maps(set) => of_maps.push(MapMember {
                        name: x.text().to_string(),
                        set: set.clone(),
                    }),
                    _ => {}
                }
            }
            // The letters left are numbers. A group's own, its name and its
            // identity, are typed by its line; its subgroups and elements by
            // the lines that let them, `H is a subgroup of G`, `a ∈ G`.
            let of_group = |name: &str| {
                let sort = sorts.and_then(|s| s.get(name)).and_then(|s| s.full());
                matches!(sort, Some(Whole::GroupElement))
                    || matches!(sort, Some(Whole::Set(m))
                        if matches!(**m, Whole::GroupElement))
            };
            // A matrix or a vector is typed after the numbers its sizes are.
            let shaped = shaped_letters(
                checked.library.shapes.get(&full).map_or(&[], Vec::as_slice),
            );
            // So is a map from numbers into a set of matrices, X : {a, …, b}
            // → the n × n matrices over ℂ.
            let into_matrices: Vec<&Want> = typed
                .iter()
                .filter(|t| map_into_matrices(&w, &t.tree).is_some())
                .collect();
            let free: Vec<FreeLetter> = free
                .into_iter()
                .filter(|f| !sets.iter().any(|(s, _)| *s == f.name))
                .filter(|f| !shaped.iter().any(|s| s.name == f.name))
                .filter(|f| !of_maps.iter().any(|m| m.name == f.name))
                .filter(|f| {
                    !into_matrices.iter().any(|t| {
                        map_into_matrices(&w, &t.tree)
                            .is_some_and(|m| m.as_str() == f.name)
                    })
                })
                .filter(|f| !w.letters.contains_key(&f.name) && !of_group(&f.name))
                .collect();
            let matrices = ItemMatrices {
                sets: shaped
                    .iter()
                    .filter_map(|s| s.member.children().get(1))
                    .chain(
                        into_matrices
                            .iter()
                            .filter_map(|t| t.tree.children().get(2)),
                    )
                    .collect(),
                maps: into_matrices
                    .iter()
                    .filter_map(|t| map_into_matrices(&w, &t.tree))
                    .map(|m| m.to_string())
                    .collect(),
            };
            let kind = general_kind(&w, group, says, functions, &free, &matrices);
            w.general = kind.map(|k| k.num);
            // A group line is the group's binder, not a fact asked
            // (`group_lines`).
            let mut asked: Vec<Asked> = group
                .wants
                .iter()
                .enumerate()
                .filter(|(_, want)| !groups_let.iter().any(|g| g.text == want.text))
                .map(|(i, want)| Asked {
                    node: &want.tree,
                    name: format!("h{}", i + 1),
                    at: want.at,
                })
                .collect();
            // A matrix's or a vector's `let`, which the groups leave out as
            // a citation supplies nothing for it, introduces its letter at
            // its own line, as a theorem's `let` of one does
            // (`statement::introduces_in_set`).
            for s in &shaped {
                asked.push(Asked {
                    node: &s.member,
                    name: format!("h{}", s.line + 1),
                    at: HypothesisAt {
                        line: s.line,
                        sentence: 0,
                    },
                });
            }
            // So does a map into a set of matrices, and the line is the fact
            // that it maps the one set into the other, named for the map as
            // the other maps' facts are, since the asked facts' numbers
            // count the group's wants and not the record's lines.
            for t in &into_matrices {
                let Some(map) = map_into_matrices(&w, &t.tree) else {
                    continue;
                };
                asked.push(Asked {
                    node: &t.tree,
                    name: format!("h{}", super::names::letter(&map)),
                    at: t.at,
                });
            }
            asked.sort_by_key(|a| (a.at.line, a.at.sentence));
            // A letter of the item that stands for a statement, the P of
            // "P or Q", is a proposition it is stated for.
            let mut statements: Vec<Binder> = groups_let
                .iter()
                .map(|g| Binder::Letter {
                    name: super::names::letter(&g.group),
                    page: g.group.clone(),
                    general: false,
                    ty: LetterType::Group,
                })
                .collect();
            let stated: Vec<Node> = group
                .asked()
                .cloned()
                .chain(iter::once(says.clone()))
                .collect();
            let said = statement_letters(&stated, writer);
            for name in group.free_names(&writer.grammar.binders()) {
                if said.contains(&name) {
                    w.letters.insert(name.clone(), LetterType::Statement);
                    statements.push(Binder::Letter {
                        name: super::names::letter(&name),
                        page: name,
                        ty: LetterType::Statement,
                        general: false,
                    });
                }
            }
            // A function the item has, `t : {a, …, b} → ℝ`, which its
            // groups leave out because a citation supplies nothing for it.
            for node in functions {
                // The X of `t : X → ℝ`, named only in the type, has its
                // own first, so that t takes its members.
                if let [_, from, _] = node.children() {
                    type_named_set(&mut w, &mut statements, sorts, &things, from);
                }
                if let Some((letter, ty)) =
                    super::statement::introduces_function(&w, node)
                        .or_else(|| function_into_numbers(&w, node))
                {
                    // A function into the item's general type gives K, and
                    // so does a map of things into it.
                    let general = match &ty {
                        LetterType::Function { to, .. } => w.general == Some(*to),
                        LetterType::Map {
                            to: super::expr::Members::Numbers(to),
                            ..
                        } => w.general == Some(*to),
                        _ => false,
                    };
                    w.letters.insert(letter.clone(), ty.clone());
                    statements.push(Binder::Letter {
                        name: super::names::letter(&letter),
                        page: letter,
                        ty,
                        general,
                    });
                }
            }
            for (name, ty) in &sets {
                w.letters.insert(name.clone(), ty.clone());
                // A set of the item's general type's numbers is a `Set K`.
                let general = matches!(ty, LetterType::Set(super::expr::Members::Numbers(n))
                    if w.general == Some(*n));
                statements.push(Binder::Letter {
                    name: super::names::letter(name),
                    page: name.clone(),
                    ty: ty.clone(),
                    general,
                });
                for s in whole_slots.iter().filter(|s| s.name == *name) {
                    match s.order_fact() {
                        Route::Built(fact) => statements.push(fact),
                        Route::Declined(d) => return Route::Declined(d),
                    }
                }
                for d in domain_sets.iter().filter(|d| d.function == *name) {
                    statements.push(Binder::Letter {
                        name: d.name.clone(),
                        page: d.name.clone(),
                        ty: d.ty.clone(),
                        general: false,
                    });
                }
            }
            // A graph the item lets is the function sending each edge to its
            // ends, after its vertices and edges, which it is a graph on
            // even where the statement names neither (`LetterType::Graph`).
            if let Some(g) = &graph {
                let vertex = graph_part(&mut w, &mut statements, &things, &g.vertices);
                let edge = graph_part(&mut w, &mut statements, &things, &g.edges);
                let ty = LetterType::Graph {
                    vertices: g.vertices.clone(),
                    edges: g.edges.clone(),
                    vertex: vertex.clone(),
                    edge: edge.clone(),
                };
                w.letters.insert(g.graph.clone(), ty.clone());
                statements.push(Binder::Letter {
                    name: super::names::letter(&g.graph),
                    page: g.graph.clone(),
                    ty,
                    general: false,
                });
                // A letter no line lets that stands where a graph's word puts
                // an edge or a vertex, the a, u and w of "a joins u and w",
                // is a member of the edges or the vertices.
                let free_names = group.free_names(&writer.grammar.binders());
                for (name, members) in graph_word_letters(&stated, &vertex, &edge) {
                    if w.letters.contains_key(&name) || !free_names.contains(&name) {
                        continue;
                    }
                    let ty = LetterType::Member(members);
                    w.letters.insert(name.clone(), ty.clone());
                    statements.push(Binder::Letter {
                        name: super::names::letter(&name),
                        page: name,
                        ty,
                        general: false,
                    });
                }
            }
            // A map from numbers into things, a walk's e : {1, …, n} → E,
            // takes the numbers' type and gives the things', as a theorem's
            // `let` of one does (`statement::introduces_in_set`).
            for typed in typed {
                if let Some((name, ty)) = map_into_things(&w, &typed.tree) {
                    w.letters.insert(name.clone(), ty.clone());
                    statements.push(Binder::Letter {
                        name: super::names::letter(&name),
                        page: name,
                        ty,
                        general: false,
                    });
                }
            }
            // A map the item has, `f : D → E`, maps the one set into the
            // other, which its groups leave out as they leave out its type.
            // The fact is written once every letter has its type, after the
            // binders, since D may be made of letters a line lets, [a, b].
            let mut maps: Vec<&Want> = Vec::new();
            for typed in typed {
                let node = &typed.tree;
                let [f, from, to] = node.children() else {
                    continue;
                };
                // A map of things, or a function of numbers whose domain is
                // a set and not a number system, f : D → ℝ.
                let of_numbers = function_into_numbers(&w, node).is_some()
                    && super::expr::function_systems(from, to).is_none();
                if !of_numbers
                    && !matches!(
                        w.letters.get(f.text().as_str()),
                        Some(LetterType::Map { .. })
                    )
                {
                    continue;
                }
                // A set named only in the map's type, the W of `f : X → W`,
                // is a letter of the item all the same.
                for set in [from, to] {
                    type_named_set(&mut w, &mut statements, sorts, &things, set);
                }
                maps.push(typed);
            }
            for letter in &free {
                if w.letters.contains_key(&letter.name) {
                    continue;
                }
                let ty = LetterType::Number(letter.num);
                w.letters.insert(letter.name.clone(), ty.clone());
                statements.push(Binder::Letter {
                    name: super::names::letter(&letter.name),
                    page: letter.name.clone(),
                    ty,
                    general: !letter.fixed && w.general == Some(letter.num),
                });
            }
            // A member of a set of maps, now that the numbers its set is
            // made of have their types.
            for m in &of_maps {
                let Some(members) = w.members_of(&m.set) else {
                    continue;
                };
                let ty = members.letter();
                w.letters.insert(m.name.clone(), ty.clone());
                statements.push(Binder::Letter {
                    name: super::names::letter(&m.name),
                    page: m.name.clone(),
                    ty,
                    general: false,
                });
            }
            let domains: Vec<MapDomain> = maps
                .iter()
                .filter_map(|m| match m.tree.children() {
                    [f, from, _] => Some(MapDomain { map: f, from }),
                    _ => None,
                })
                .collect();
            let mut binders: Vec<Binder> = match binders(&mut w, &asked, &domains) {
                Route::Built(b) => statements.into_iter().chain(b).collect(),
                Route::Declined(d) => return Route::Declined(d),
            };
            // The types written as a guard beside the function, which the
            // statement's arithmetic counts.
            let mut guarded: Vec<Node> = Vec::new();
            for typed in maps {
                let [f, from, to] = typed.tree.children() else {
                    continue;
                };
                let name = super::names::letter(&f.text());
                // Into all of a number type, t : X → ℝ, its Lean type says
                // where it maps, and K's where the item is general.
                if super::expr::whole_type(to) {
                    let Route::Built(a) = w.set_term(from) else {
                        return Route::no(format!(
                            "{} maps from a set with no Lean form",
                            f.text()
                        ));
                    };
                    w.domains.insert(f.text().to_string(), a);
                    continue;
                }
                let (Route::Built(a), Route::Built(b)) =
                    (w.set_term(from), w.set_term(to))
                else {
                    return Route::no(format!(
                        "{} maps between sets with no Lean form",
                        f.text()
                    ));
                };
                let map = super::expr::Printed {
                    kind: super::doc::TermKind::Letter(name.clone()),
                    ty: w.letters.get(f.text().as_str()).map(LetterType::lean_type),
                };
                binders.push(Binder::Fact {
                    name: format!("h{name}"),
                    says: super::expr::Printed::applied(
                        "Set.MapsTo",
                        super::doc::Source::Mathlib,
                        vec![map, a.clone(), b],
                        super::doc::LeanType::Prop,
                    ),
                    at: Some(StatedAt::Hypothesis(typed.at)),
                });
                w.domains.insert(f.text().to_string(), a);
                guarded.push(typed.tree.clone());
            }
            let prop = match w.formula(says) {
                Route::Built(p) => p,
                Route::Declined(d) => return Route::Declined(d),
            };
            // Every bound inside its sentences is the record's
            // (`GroupFacts::part_bounds`).
            if let Some(what) = w.part_misses.borrow().first() {
                return Route::no(format!(
                    "the writer asked what {what} bound, which the checker read nowhere"
                ));
            }
            let lets = super::statement::let_letters(&record.hypotheses, &record.path);
            let binders = super::statement::with_sethoods(binders, &lets, &[&prop]);
            let name = if total == 1 {
                base.clone()
            } else {
                format!("{base}_{}", sentences.len() + 1)
            };
            // What the statement writes: the group's facts, each map's guard,
            // and a map into a set of matrices, whose line is its fact.
            let mut stated: Vec<Node> = group.asked().cloned().collect();
            stated.extend(guarded);
            stated.extend(into_matrices.iter().map(|t| t.tree.clone()));
            stated.push(says.clone());
            let arithmetic = super::readback::page_arithmetic(&w, &stated);
            sentences.push(Sentence {
                decl: format!("{module}.{name}"),
                binders,
                says: says.clone(),
                prop,
                part: Vec::new(),
                arithmetic,
                general: kind,
                domains: w.domains.clone(),
            });
        }
    }
    let entries: Vec<&str> = record
        .lean_target()
        .map(|f| f.split(" ; ").map(str::trim).collect())
        .unwrap_or_default();
    if entries.len() != sentences.len() {
        return Route::no(format!(
            "{full} concludes {} sentences and its lean-proof field gives {} proofs",
            sentences.len(),
            entries.len()
        ));
    }
    let mut proofs = Vec::new();
    for (entry, sentence) in entries.iter().zip(&sentences) {
        match proof_of(entry, sentence) {
            Route::Built(proof) => proofs.push(proof),
            Route::Declined(d) => return Route::Declined(d),
        }
    }
    Route::Built(Item {
        module,
        sentences,
        proofs,
    })
}

/// One `lean-proof` entry as Lean text. A bridge, named in full,
/// `lean-bridges/counting/pascal`, states the item as the build writes it,
/// so it is applied to the item's letters and hypotheses in order; any
/// other entry is Mathlib's proof, written in Lean already.
fn proof_of(entry: &str, sentence: &Sentence) -> Route<String> {
    if !entry.starts_with(super::names::LEAN_BRIDGES) {
        return Route::Built(entry.to_string());
    }
    let bridge = match super::names::bridge_of(entry) {
        Route::Built(bridge) => bridge,
        Route::Declined(d) => return Route::Declined(d),
    };
    // A group binds its type implicitly, `{G : Type*} [Group G]`, which Lean
    // fills from the arguments after it.
    let mut applied = vec![bridge];
    applied.extend(
        sentence
            .binders
            .iter()
            .filter(|b| {
                !matches!(
                    b,
                    Binder::Letter {
                        ty: LetterType::Group,
                        ..
                    }
                )
            })
            .map(|b| b.name().to_string()),
    );
    Route::Built(applied.join(" "))
}

/// A Lean theorem's declaration for one sentence of `record`, its name
/// taken from its full name. A lemma is declared `lemma`, and every other
/// item, an axiom or a definition the library proves in Lean included,
/// `theorem`.
pub fn declaration(
    record: &Record,
    sentence: &Sentence,
    proof: &str,
    modules: BTreeSet<String>,
) -> super::doc::file::Declaration {
    let short = sentence.decl.rsplit('.').next().unwrap_or(&sentence.decl);
    let mut binders: Vec<Doc> = sentence
        .general
        .iter()
        .map(|g| Doc::Typed {
            text: g.binders(),
            sample: g.binders(),
            ty: None,
        })
        .collect();
    binders.extend(super::statement::things_binder(
        &sentence.binders,
        &[&sentence.prop],
    ));
    binders.extend(sentence.binders.iter().map(Binder::doc));
    Declaration {
        called: Called::of(record.kind).unwrap_or(Called::Theorem),
        name: short.to_string(),
        binders,
        says: sentence.prop.clone(),
        proof: DeclProof::Verbatim {
            text: proof.to_string(),
            modules,
        },
    }
}
