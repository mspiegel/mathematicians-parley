//! What each partial operation asks of its holes to have a value: the
//! `condition` field of its notation or function record (`DATABASE.md`),
//! read once for the run as a formula over the holes `_1`, `_2`, ….

use indexmap::IndexMap;

use crate::corpus::records::CONDITION;
use crate::corpus::{Record, RecordKind};
use crate::formula::notation_id::Spelling;
use crate::formula::page::{self, Written};
use crate::formula::symbol::Symbol;
use crate::formula::{Grammar, Node, Sort, Sorts};
use crate::matching::free_names;
use crate::notations::{
    AND, AT_LEAST, EQUALITY, GREATER, INTEGERS, LOGICAL_NOT, MEMBERSHIP, NATURALS,
    NATURALS0, NUMERAL, OR,
};
use crate::outcome::Problem;

/// The entry of a pattern that asks nothing of its holes.
const NONE: &str = "none";

/// Each partial operation's condition, a formula whose free names are the
/// operation's holes, `_1` for the first.
#[derive(Clone, Debug, Default)]
pub struct Conditions {
    /// By the spelling of the pattern that writes the operation: `/` of
    /// the multiplicative notation, and not its `·`.
    pub operations: IndexMap<Spelling, Condition>,
    /// By the library function's name: `ln`.
    pub functions: IndexMap<String, Condition>,
}

/// One operation's condition, as its record writes it and as the checker
/// asks it.
#[derive(Clone, Debug)]
pub struct Condition {
    /// The formula over the holes, `_2 ≠ 0`.
    pub formula: Node,
    pub ask: Ask,
}

/// What a condition asks of a hole, by the shapes the short list reads
/// (`SYNTAX.md`): each by the hole's place among the operation's inputs,
/// 0 for `_1`.
#[derive(Clone, Debug)]
pub enum Ask {
    /// `_k ≠ 0`.
    NotZero(usize),
    /// `t ≠ 0` of a term built from the holes, `det(_1) ≠ 0`; `t` is as
    /// the record writes it, its holes not filled.
    NotZeroOf(Node),
    /// `_k > 0`.
    Positive(usize),
    /// `_k ≥ 0`.
    AtLeastZero(usize),
    /// `t ≥ k` of a term built from the holes and a number other than 0,
    /// `@rows1 ≥ 2` of a minor; the formula is as the record writes it,
    /// its holes not filled.
    AtLeastOf(Node),
    /// `_k ∈ ℕ₀`.
    Whole(usize),
    /// `_k ∈ ℤ`: the exponent of a group element's power.
    Integer(usize),
    /// `_k ∈ ℕ`: a size of a matrix or a vector, which is at least 1.
    Natural(usize),
    /// `_k` in any other set, `_2 ∈ {1, …, @rows1}`; `set` is as the
    /// record writes it, its holes not filled.
    Member { hole: usize, set: Node },
    /// Either of two, `_2 ∈ ℕ₀ or _1 ≠ 0`.
    Either(Box<Ask>, Box<Ask>),
    /// Both of two, `_1 ≥ 0 and _2 > 0`.
    Both(Box<Ask>, Box<Ask>),
    /// Any other formula, `_1 is odd`: shown only where numerals alone
    /// decide it, its holes filled.
    Closed(Node),
}

impl Ask {
    /// The condition's shape, read off its tree.
    pub fn of(formula: &Node) -> Ask {
        let kids = formula.children();
        let zero = |n: &Node| n.notation() == NUMERAL && n.text() == "0";
        let shaped = match (formula.notation(), formula.spelling(), kids) {
            (_, OR, [a, b]) => {
                return Ask::Either(Box::new(Ask::of(a)), Box::new(Ask::of(b)))
            }
            (_, AND, [a, b]) => {
                return Ask::Both(Box::new(Ask::of(a)), Box::new(Ask::of(b)))
            }
            (LOGICAL_NOT, _, [inner]) => match (inner.notation(), inner.children()) {
                (EQUALITY, [h, z]) if zero(z) => Some(
                    hole(h).map_or_else(|| Ask::NotZeroOf(h.clone()), Ask::NotZero),
                ),
                _ => None,
            },
            (_, GREATER, [h, z]) if zero(z) => hole(h).map(Ask::Positive),
            (_, AT_LEAST, [h, z]) if zero(z) => hole(h).map(Ask::AtLeastZero),
            (_, AT_LEAST, [t, _]) if hole(t).is_none() => {
                Some(Ask::AtLeastOf(formula.clone()))
            }
            (MEMBERSHIP, _, [h, set]) if set.spelling() == NATURALS0 => {
                hole(h).map(Ask::Whole)
            }
            (MEMBERSHIP, _, [h, set]) if set.spelling() == NATURALS => {
                hole(h).map(Ask::Natural)
            }
            (MEMBERSHIP, _, [h, set]) if set.spelling() == INTEGERS => {
                hole(h).map(Ask::Integer)
            }
            (MEMBERSHIP, _, [h, set]) => hole(h).map(|hole| Ask::Member {
                hole,
                set: set.clone(),
            }),
            _ => None,
        };
        shaped.unwrap_or_else(|| Ask::Closed(formula.clone()))
    }
}

/// One part of a condition that is asked beside the others, and the fact it
/// asks where the operation is applied, its names filled.
pub struct PartAsked<'c> {
    pub ask: &'c Ask,
    pub fact: Node,
}

impl Condition {
    /// The parts of the condition joined by "and", each asked once where the
    /// operation is applied: a part whose fact is spelt as an earlier one's
    /// is that fact, so the minor of a square matrix, `@rows1 ≥ 2 and @cols1
    /// ≥ 2`, asks n ≥ 2 once. `fill` writes a part's names in.
    pub fn parts_once(&self, fill: impl Fn(&Node) -> Node) -> Vec<PartAsked<'_>> {
        let mut out: Vec<PartAsked<'_>> = Vec::new();
        for (ask, formula) in both_parts(&self.ask, &self.formula) {
            let fact = fill(formula);
            if !out.iter().any(|p| p.fact.spelt_alike(&fact)) {
                out.push(PartAsked { ask, fact });
            }
        }
        out
    }
}

/// The parts of an `Ask::Both` and of the "and" it is read from, side by
/// side; the whole, where it is no "and".
fn both_parts<'c>(ask: &'c Ask, formula: &'c Node) -> Vec<(&'c Ask, &'c Node)> {
    match (ask, formula.children()) {
        (Ask::Both(one, other), [a, b]) if formula.spelling() == AND => {
            let mut out = both_parts(one, a);
            out.extend(both_parts(other, b));
            out
        }
        _ => vec![(ask, formula)],
    }
}

/// The place of the hole a name is, 0 for `_1`; None for any other term.
fn hole(name: &Node) -> Option<usize> {
    if !name.is_name() {
        return None;
    }
    let digits = name.text().as_str().strip_prefix('_')?;
    digits.parse::<usize>().ok()?.checked_sub(1)
}

/// The conditions the records state, and a problem for each that does not
/// read: an entry count other than the record's pattern count, a formula
/// that does not read, or one writing a name that is not a hole of its
/// operation.
pub fn read(records: &[Record], g: &Grammar) -> (Conditions, Vec<Problem>) {
    let mut out = Conditions::default();
    let mut problems = Vec::new();
    for r in records {
        let Some(said) = r.field(CONDITION) else {
            continue;
        };
        let line = r.lines.get(CONDITION).copied().unwrap_or(r.line);
        let holes = hole_sorts(r);
        match r.kind {
            RecordKind::Notation => {
                let entries = entries_of(said);
                let patterns: Vec<Spelling> = g
                    .notations
                    .iter()
                    .filter(|n| n.name == r.name)
                    .map(|n| Spelling::new(n.key_id, n.literal_id))
                    .collect();
                if entries.len() != patterns.len() {
                    problems.push(Problem::new(
                        &r.path,
                        line,
                        format!(
                            "notation {} gives {} conditions and has {} patterns",
                            r.name,
                            entries.len(),
                            patterns.len()
                        ),
                    ));
                    continue;
                }
                for (entry, spelling) in entries.into_iter().zip(patterns) {
                    if entry.trim() == NONE {
                        continue;
                    }
                    match one(r, entry, line, &holes, g) {
                        Ok(node) => {
                            out.operations.insert(spelling, node);
                        }
                        Err(p) => problems.push(p),
                    }
                }
            }
            RecordKind::Definition if r.is_function() => {
                match one(r, said, line, &holes, g) {
                    Ok(node) => {
                        out.functions.insert(r.name.clone(), node);
                    }
                    Err(p) => problems.push(p),
                }
            }
            _ => problems.push(Problem::new(
                &r.path,
                line,
                format!(
                    "{} is not an operation, and only an operation's record states a condition",
                    r.name
                ),
            )),
        }
    }
    (out, problems)
}

/// The entries of a `condition` field, one per pattern: its parts between
/// the commas outside every bracket, as a formula's own commas, `{1, …,
/// n}` or `[0, 1)`, stand inside one. A bracket of either kind opens or
/// closes, so a half-open interval counts as one.
fn entries_of(value: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut start = 0;
    for (at, c) in value.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                out.push(value[start..at].trim());
                start = at + c.len_utf8();
            }
            _ => {}
        }
    }
    out.push(value[start..].trim());
    out.retain(|p| !p.is_empty());
    out
}

/// Each hole's name and sort, by the record's `sort` field: `number,
/// number → number` gives `_1` and `_2` numbers. A matrix in hole k gives
/// its sizes as numbers too, `@rowsk` and `@colsk`, a vector its length,
/// `@rowsk`, and a map the set it permutes, `@setk`
/// (`targets::shape_part`).
fn hole_sorts(r: &Record) -> Sorts {
    let Some(sort) = r.field("sort") else {
        return Sorts::new();
    };
    let taken = sort.split_once('→').map_or(sort, |(taken, _)| taken);
    let mut out = Sorts::new();
    // Split outside brackets, as a matrix's sides stand inside one,
    // `matrix(α, β)`.
    let holes = entries_of(taken)
        .into_iter()
        .map(str::trim)
        .filter(|s| !s.is_empty());
    for (i, s) in holes.enumerate() {
        let k = i + 1;
        // A map's category is a function's, whatever it maps between, and a
        // vector's a matrix's, whatever its sides.
        let matrix = s.starts_with("matrix") || s == "vector";
        let category = match (s.starts_with("function from"), matrix) {
            (true, _) => "function",
            (_, true) => "matrix",
            _ => s,
        };
        out.insert(Symbol::of(&format!("_{k}")), Sort::of(category));
        let sizes: &[&str] = match matrix {
            true => &["rows", "cols"],
            false => &[],
        };
        for size in sizes {
            out.insert(Symbol::of(&format!("@{size}{k}")), Sort::of("number"));
        }
        // A map of a set to itself in hole k, σ of sgn(σ): the set it
        // permutes, `@setk`, which the facts where it is written name.
        if s.starts_with("function from") {
            out.insert(Symbol::of(&format!("@set{k}")), Sort::of("set"));
        }
    }
    out
}

/// One entry read, with every name it writes a hole of the operation.
fn one(
    r: &Record,
    entry: &str,
    line: usize,
    holes: &Sorts,
    g: &Grammar,
) -> Result<Condition, Problem> {
    let written = Written::new(entry.trim(), &r.path, line);
    let node = page::condition(&written, g, holes)?;
    let strays: Vec<String> = free_names(&node, &g.binders())
        .into_iter()
        .filter(|name| !holes.contains_key(name.as_str()))
        .collect();
    if !strays.is_empty() {
        return Err(Problem::new(
            &r.path,
            line,
            format!(
                "{}'s condition {:?} writes {}, which is not one of its holes",
                r.name,
                entry.trim(),
                strays.join(", ")
            ),
        ));
    }
    Ok(Condition {
        ask: Ask::of(&node),
        formula: node,
    })
}
