//! Whether a `membership` step holds of a set of matrices (`METHODS.md`,
//! membership): a term is in `the n × n matrices over ℂ` because the
//! matrices it is built from are, as a sum of integers is an integer. A
//! sum, a difference, a product, a number of the entries' system times a
//! matrix, a power and an adjugate are in the set where their parts are,
//! and the identity and the zero matrix of its size always. A letter is
//! there by its `let` line, said once; a function's value by a line typing
//! the function into the set, its argument in the domain; a term by cases
//! where each value is, the first under its condition; and any term where
//! a cited line says so, or a cited equation puts it beside one that is.

use super::membership::{holds, in_domain, same, Facts};
use crate::formula::Node;
use crate::notations::{
    ADJUGATE, APPLICATION, BY_CASES, COMPLEX_MATRICES, EQUALITY, FOR_ALL,
    FUNCTION_TYPE, IDENTITY_MATRIX, MATRIX_DIFFERENCE, MATRIX_POWER, MATRIX_PRODUCT,
    MATRIX_SUM, MEMBERSHIP, REAL_MATRICES, SCALAR_TIMES_MATRIX, ZERO_MATRIX,
};
use crate::rules::System;
use crate::sorts::introduction::Entries;

/// How many cited equations may carry a term on to another, so that two
/// lines saying t = u and u = t end.
const CARRIED: usize = 3;

/// A set of square matrices, `the n × n matrices over ℂ`: its size and the
/// system of its entries.
struct MatrixSet<'n> {
    set: &'n Node,
    size: &'n Node,
    entries: Entries,
}

impl<'n> MatrixSet<'n> {
    /// The set `set` writes, where it is one of square matrices; None for
    /// any other.
    fn of(set: &'n Node) -> Option<MatrixSet<'n>> {
        let entries = match set.notation() {
            REAL_MATRICES => Entries::Real,
            COMPLEX_MATRICES => Entries::Complex,
            _ => return None,
        };
        let [rows, columns] = set.children() else {
            return None;
        };
        rows.spelt_alike(columns).then_some(MatrixSet {
            set,
            size: rows,
            entries,
        })
    }

    /// The number system its entries are in.
    fn system(&self) -> System {
        match self.entries {
            Entries::Real => System::R,
            Entries::Complex => System::C,
        }
    }
}

/// Whether `set` is a set of square matrices `membership` decides a term
/// is in.
pub fn decides(set: &Node) -> bool {
    MatrixSet::of(set).is_some()
}

/// Whether the facts show `term` is in `set`, a set of square matrices.
pub fn holds_in(term: &Node, set: &Node, facts: &Facts) -> bool {
    MatrixSet::of(set).is_some_and(|set| member(term, &set, facts, CARRIED))
}

/// `holds_in`, as far as `carry` lets a cited equation carry a term on.
fn member(term: &Node, set: &MatrixSet, facts: &Facts, carry: usize) -> bool {
    stated(term, set, facts)
        || built(term, set, facts, carry)
        || (carry > 0 && beside(term, set, facts, carry - 1))
}

/// A cited line saying `term` is in the set.
fn stated(term: &Node, set: &MatrixSet, facts: &Facts) -> bool {
    facts.facts.iter().any(|f| {
        matches!((f.notation(), f.children()), (MEMBERSHIP, [held, into])
            if same(held, term, facts.ctx) && same(into, set.set, facts.ctx))
    })
}

/// `term` in the set by what it is built from.
fn built(term: &Node, set: &MatrixSet, facts: &Facts, carry: usize) -> bool {
    let both = |a: &Node, b: &Node| {
        member(a, set, facts, carry) && member(b, set, facts, carry)
    };
    match (term.notation(), term.children()) {
        (MATRIX_SUM | MATRIX_DIFFERENCE | MATRIX_PRODUCT, [a, b]) => both(a, b),
        (SCALAR_TIMES_MATRIX, [c, a]) => {
            holds(c, set.system(), facts) && member(a, set, facts, carry)
        }
        (MATRIX_POWER, [a, e]) => {
            holds(e, System::N0, facts) && member(a, set, facts, carry)
        }
        (ADJUGATE, [a]) => member(a, set, facts, carry),
        (IDENTITY_MATRIX | ZERO_MATRIX, [rows, columns]) => {
            same(rows, set.size, facts.ctx) && same(columns, set.size, facts.ctx)
        }
        (BY_CASES, [value, condition, otherwise]) => {
            let mut under: Vec<Node> = facts.facts.to_vec();
            under.push(condition.clone());
            let given = Facts {
                facts: &under,
                letters: facts.letters.clone(),
                ranged: facts.ranged.clone(),
                typed: facts.typed,
                in_sums: facts.in_sums,
                shapes: facts.shapes,
                targets: facts.targets,
                ctx: facts.ctx,
            };
            member(value, set, &given, carry) && member(otherwise, set, facts, carry)
        }
        (APPLICATION, [f, x]) => valued(f, x, set, facts),
        _ if term.is_name() => said_once(term, set, facts),
        _ => false,
    }
}

/// A letter a `let` line makes a matrix of the set's size, its entries in
/// the set's system: a real matrix is a complex one too.
fn said_once(letter: &Node, set: &MatrixSet, facts: &Facts) -> bool {
    facts
        .shapes
        .letters
        .get(letter.text().as_str())
        .is_some_and(|shape| {
            within(shape.entries(), set.entries)
                && same(shape.rows(), set.size, facts.ctx)
                && shape
                    .columns()
                    .is_some_and(|columns| same(columns, set.size, facts.ctx))
        })
}

/// Whether entries in `own` are in `set`'s system: real entries are
/// complex, and complex ones are not real.
fn within(own: Entries, set: Entries) -> bool {
    own == set || (own == Entries::Real && set == Entries::Complex)
}

/// f(x) where a cited line types f into the set over a domain holding x:
/// `f : D → the n × n matrices over ℂ`, or `for all k ∈ D, f(k) ∈ the n ×
/// n matrices over ℂ`.
fn valued(f: &Node, x: &Node, set: &MatrixSet, facts: &Facts) -> bool {
    facts.facts.iter().any(|fact| {
        let Some(domain) = typed_into(fact, f, set, facts) else {
            return false;
        };
        in_domain(x, domain, facts)
    })
}

/// The domain `fact` types `f` over into the set; None where it types no
/// such thing.
fn typed_into<'f>(
    fact: &'f Node,
    f: &Node,
    set: &MatrixSet,
    facts: &Facts,
) -> Option<&'f Node> {
    match (fact.notation(), fact.children()) {
        (FUNCTION_TYPE, [g, domain, codomain])
            if same(g, f, facts.ctx) && same(codomain, set.set, facts.ctx) =>
        {
            Some(domain)
        }
        (FOR_ALL, [bound, domain, body]) => {
            let (MEMBERSHIP, [value, into]) = (body.notation(), body.children()) else {
                return None;
            };
            let (APPLICATION, [g, at]) = (value.notation(), value.children()) else {
                return None;
            };
            (same(g, f, facts.ctx)
                && at.spelt_alike(bound)
                && same(into, set.set, facts.ctx))
            .then_some(domain)
        }
        _ => None,
    }
}

/// `term` in the set beside the other side of a cited equation that is.
fn beside(term: &Node, set: &MatrixSet, facts: &Facts, carry: usize) -> bool {
    facts.facts.iter().any(|f| {
        let (EQUALITY, [left, right]) = (f.notation(), f.children()) else {
            return false;
        };
        let other = if same(left, term, facts.ctx) {
            right
        } else if same(right, term, facts.ctx) {
            left
        } else {
            return false;
        };
        member(other, set, facts, carry)
    })
}
