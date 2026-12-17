//! Whether a `membership` step holds of a set of matrices (`METHODS.md`,
//! membership): a term is in `the n × m matrices over ℂ` because the
//! matrices it is built from are, as a sum of integers is an integer. The
//! rule works out the term's size, its rows and its columns, and the term
//! is in the set where that size is the set's and its entries are in the
//! set's system. A sum and a difference are of their parts' one size; a
//! product of an n × k and a k × m matrix is n × m; a number of the
//! entries' system times a matrix is the matrix's size; a power with an
//! exponent in ℕ₀ and an adjugate are of the size of their square base;
//! the identity and the zero matrix are the size they write. A letter has
//! the size of its `let` line, said once; a function's value the size of a
//! set a line types the function into, its argument in the domain; a term
//! by cases the size each value has, the first under its condition; and
//! any term the size of a set a cited line puts it in, or the size of the
//! other side of a cited equation.

use super::membership::{holds, in_domain, same, Facts, Range, UsedBare};
use crate::checker::shapes::{less_one, Shape};
use crate::citing::index_system;
use crate::formula::Node;
use crate::matching;
use crate::notations::{
    ADJUGATE, APPLICATION, BY_CASES, COMPLEX_MATRICES, EQUALITY, FOR_ALL,
    FUNCTION_TYPE, IDENTITY_MATRIX, MAP_OF_SEVERAL, MATRIX_DIFFERENCE, MATRIX_INVERSE,
    MATRIX_POWER, MATRIX_PRODUCT, MATRIX_SIGMA, MATRIX_SUM, MEMBERSHIP, MINOR,
    REAL_MATRICES, SCALAR_TIMES_MATRIX, TRANSPOSE, ZERO_MATRIX,
};
use crate::rules::System;
use crate::sorts::introduction::Entries;

/// How many cited equations may carry a term on to another, so that two
/// lines saying t = u and u = t end.
const CARRIED: usize = 3;

/// A set of matrices, `the n × m matrices over ℂ`: its size and the system
/// of its entries.
struct MatrixSet<'n> {
    size: Size,
    entries: Entries,
    set: &'n Node,
}

impl<'n> MatrixSet<'n> {
    /// The set `set` writes, where it is one of matrices; None for any
    /// other.
    fn of(set: &'n Node) -> Option<MatrixSet<'n>> {
        let entries = match set.notation() {
            REAL_MATRICES => Entries::Real,
            COMPLEX_MATRICES => Entries::Complex,
            _ => return None,
        };
        let [rows, columns] = set.children() else {
            return None;
        };
        Some(MatrixSet {
            size: Size {
                rows: rows.clone(),
                columns: columns.clone(),
            },
            entries,
            set,
        })
    }
}

/// A matrix's size: how many rows, and how many columns.
#[derive(Clone)]
struct Size {
    rows: Node,
    columns: Node,
}

impl Size {
    /// The size a shape the page gives says, read with its identity
    /// elements dropped as the facts, the term and the set are
    /// (`SYNTAX.md`, "An identity element goes without saying"): an (n + 0)
    /// × n matrix is n × n.
    fn of_shape(rows: &Node, columns: &Node, facts: &Facts) -> Size {
        Size {
            rows: matching::bare(rows, facts.ctx),
            columns: matching::bare(columns, facts.ctx),
        }
    }

    fn alike(&self, other: &Size, facts: &Facts) -> bool {
        same(&self.rows, &other.rows, facts.ctx)
            && same(&self.columns, &other.columns, facts.ctx)
    }

    fn square(&self, facts: &Facts) -> bool {
        same(&self.rows, &self.columns, facts.ctx)
    }
}

/// What the rule asks of every matrix a term is built from: that its
/// entries are in `entries`' system, a real matrix being a complex one too.
#[derive(Clone, Copy)]
struct Within {
    entries: Entries,
}

impl Within {
    /// The number system a number times a matrix is in.
    fn system(self) -> System {
        match self.entries {
            Entries::Real => System::R,
            Entries::Complex => System::C,
        }
    }

    /// Whether entries in `own` are in this system: real entries are
    /// complex, and complex ones are not real.
    fn holds(self, own: Entries) -> bool {
        own == self.entries
            || (own == Entries::Real && self.entries == Entries::Complex)
    }
}

/// Whether `set` is a set of matrices `membership` decides a term is in.
pub fn decides(set: &Node) -> bool {
    MatrixSet::of(set).is_some()
}

/// Whether the facts show `term` is in `set`, a set of matrices. The two
/// are read with their identity elements dropped, as `membership::shown`
/// reads a term.
pub fn holds_in(term: &Node, set: &Node, facts: &Facts) -> bool {
    let term = &matching::bare(term, facts.ctx);
    let set = &matching::bare(set, facts.ctx);
    let Some(set) = MatrixSet::of(set) else {
        return false;
    };
    let within = Within {
        entries: set.entries,
    };
    stated_in(term, set.set, facts)
        || size_of(term, within, facts, CARRIED)
            .is_some_and(|s| s.alike(&set.size, facts))
}

/// Whether the facts show `value`, a function's value, is a matrix of the
/// shape the function's values have (`Shapes::values`): F(k − 1) of `let
/// F(k) = B(k) if …, O otherwise` an n × n matrix, by a line the step names
/// putting it there or typing F at the point. A function's value outside
/// a sum is not said once (`READERS.md`); a term that is no such value, or
/// whose function's values are no matrices, holds. A sum of matrices asks
/// it of each value its term writes, its index in the sum's range, by the
/// lines the step names: a value inside it is said once only by a type an
/// introducing line gives, as a sum of numbers' is.
pub fn value_held(value: &Node, facts: &Facts) -> bool {
    if let (MATRIX_SIGMA, [index, from, to, term]) =
        (value.notation(), value.children())
    {
        let mut ranged = facts.ranged.clone();
        ranged.insert(
            index.text().to_string(),
            Range {
                start: from.clone(),
                end: to.clone(),
            },
        );
        // The index is in the system its range's start puts it in, k ∈ ℕ₀
        // of Σ(k = 0 to n), as a sum of numbers' index is.
        let mut letters = facts.letters.clone();
        if let Some(system) = index_system(from) {
            letters.insert(index.text().to_string(), system);
        }
        let mut under: Vec<Node> = facts.facts.to_vec();
        under.extend(facts.in_sums.iter().cloned());
        let inside = Facts {
            facts: &under,
            letters,
            ranged,
            typed: facts.typed,
            in_sums: facts.in_sums,
            shapes: facts.shapes,
            targets: facts.targets,
            ctx: facts.ctx,
        };
        return term
            .walk()
            .into_iter()
            .filter(|n| n.notation() == APPLICATION)
            .all(|n| value_held(&n, &inside));
    }
    let (APPLICATION, [f, _]) = (value.notation(), value.children()) else {
        return true;
    };
    let Some(Shape {
        rows,
        columns,
        entries,
    }) = facts.shapes.values.get(f.text().as_str())
    else {
        return true;
    };
    let wanted = Size::of_shape(rows, columns, facts);
    let within = Within { entries: *entries };
    size_of(value, within, facts, CARRIED).is_some_and(|s| s.alike(&wanted, facts))
}

/// A cited line saying `term` is in `set` as written.
fn stated_in(term: &Node, set: &Node, facts: &Facts) -> bool {
    facts.facts.iter().any(|f| {
        matches!((f.notation(), f.children()), (MEMBERSHIP, [held, into])
            if same(held, term, facts.ctx) && same(into, set, facts.ctx))
    })
}

/// The size of `term`, a matrix whose entries are `within`'s system, as far
/// as `carry` lets a cited equation carry it on; None where the facts do
/// not show it is such a matrix.
fn size_of(term: &Node, within: Within, facts: &Facts, carry: usize) -> Option<Size> {
    stated(term, within, facts)
        .or_else(|| built(term, within, facts, carry))
        .or_else(|| match carry {
            0 => None,
            _ => beside(term, within, facts, carry - 1),
        })
}

/// The size of a set of matrices a cited line puts `term` in.
fn stated(term: &Node, within: Within, facts: &Facts) -> Option<Size> {
    facts.facts.iter().find_map(|f| {
        let (MEMBERSHIP, [held, into]) = (f.notation(), f.children()) else {
            return None;
        };
        let set = MatrixSet::of(into)?;
        (same(held, term, facts.ctx) && within.holds(set.entries)).then_some(set.size)
    })
}

/// The size of `term` by what it is built from.
fn built(term: &Node, within: Within, facts: &Facts, carry: usize) -> Option<Size> {
    let size = |a: &Node| size_of(a, within, facts, carry);
    match (term.notation(), term.children()) {
        (MATRIX_SUM | MATRIX_DIFFERENCE, [a, b]) => {
            let (a, b) = (size(a)?, size(b)?);
            a.alike(&b, facts).then_some(a)
        }
        (MATRIX_PRODUCT, [a, b]) => {
            let (a, b) = (size(a)?, size(b)?);
            same(&a.columns, &b.rows, facts.ctx).then_some(Size {
                rows: a.rows,
                columns: b.columns,
            })
        }
        (SCALAR_TIMES_MATRIX, [c, a]) => {
            if !holds(c, within.system(), facts) {
                return None;
            }
            size(a)
        }
        (MATRIX_POWER, [a, e]) => {
            if !holds(e, System::N0, facts) {
                return None;
            }
            size(a).filter(|a| a.square(facts))
        }
        (ADJUGATE | MATRIX_INVERSE, [a]) => size(a).filter(|a| a.square(facts)),
        (TRANSPOSE, [a]) => size(a).map(|a| Size {
            rows: a.columns,
            columns: a.rows,
        }),
        // A row and a column removed; that they are in range is the
        // minor's condition, asked where it is written.
        (MINOR, [a, _, _]) => size(a).map(|a| Size {
            rows: less_one(&a.rows),
            columns: less_one(&a.columns),
        }),
        (IDENTITY_MATRIX | ZERO_MATRIX, [rows, columns]) => Some(Size {
            rows: rows.clone(),
            columns: columns.clone(),
        }),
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
            let value = size_of(value, within, &given, carry)?;
            let otherwise = size(otherwise)?;
            value.alike(&otherwise, facts).then_some(value)
        }
        (MAP_OF_SEVERAL, [row, rows, column, columns, value]) => {
            mapped(row, rows, column, columns, value, within, facts)
        }
        (APPLICATION, [f, x]) => valued(f, x, within, facts),
        _ if term.is_name() => said_once(term, within, facts),
        _ => None,
    }
}

/// The size of a map of two arguments on {1, …, n} and {1, …, m}, `the map
/// sending x ∈ {1, …, n}, y ∈ {1, …, m} to v`, which is an n × m matrix
/// (`SYNTAX.md`): what a matrix's define reads out as. Its entries are in the
/// system asked where v is, with x and y in their ranges.
fn mapped(
    row: &Node,
    rows: &Node,
    column: &Node,
    columns: &Node,
    value: &Node,
    within: Within,
    facts: &Facts,
) -> Option<Size> {
    let size = matching::matrix_domains(&[rows, columns])?;
    let mut ranged = facts.ranged.clone();
    for (letter, range) in [(row, rows), (column, columns)] {
        let [start, end] = range.children() else {
            return None;
        };
        ranged.insert(
            letter.text().to_string(),
            Range {
                start: start.clone(),
                end: end.clone(),
            },
        );
    }
    let inside = Facts {
        facts: facts.facts,
        letters: facts.letters.clone(),
        ranged,
        typed: facts.typed,
        in_sums: facts.in_sums,
        shapes: facts.shapes,
        targets: facts.targets,
        ctx: facts.ctx,
    };
    holds(value, within.system(), &inside).then_some(Size {
        rows: size.rows,
        columns: size.columns,
    })
}

/// The size a letter's `let` line gives it, where its entries are within
/// the system asked; none for a matrix a define writes entry by entry, which
/// a step cites (`Shapes::entrywise`).
fn said_once(letter: &Node, within: Within, facts: &Facts) -> Option<Size> {
    if facts.shapes.entrywise.contains(letter.text().as_str()) {
        return None;
    }
    let shape = facts.shapes.letters.get(letter.text().as_str())?;
    if !within.holds(shape.entries()) {
        return None;
    }
    if facts.shapes.as_written.contains(letter.text().as_str()) {
        return Some(Size {
            rows: shape.rows().clone(),
            columns: shape.columns().clone(),
        });
    }
    Some(Size::of_shape(shape.rows(), shape.columns(), facts))
}

/// Of a membership `term ∈ set` the facts show (`holds_in`), what each
/// letter's `let` line says that it was shown from with an identity element
/// dropped from the letter's size, an (n + 0) × n matrix read as n × n:
/// each such fact it no longer holds without, as the page writes it, with
/// the elements dropped, for the walk to ask what each leaves
/// (`Known::used_bare`), as `BaredFacts::held` hands back the facts.
pub fn shapes_used(term: &Node, set: &Node, facts: &Facts) -> Vec<UsedBare> {
    let mut used = Vec::new();
    for (letter, said) in &facts.shapes.said {
        let drops = matching::bared(said, facts.ctx).drops;
        if drops.is_empty() {
            continue;
        }
        let mut shapes = facts.shapes.clone();
        shapes.as_written.insert(letter.clone());
        let written = Facts {
            facts: facts.facts,
            letters: facts.letters.clone(),
            ranged: facts.ranged.clone(),
            typed: facts.typed,
            in_sums: facts.in_sums,
            shapes: &shapes,
            targets: facts.targets,
            ctx: facts.ctx,
        };
        if !holds_in(term, set, &written) {
            used.push(UsedBare {
                fact: said.clone(),
                drops,
            });
        }
    }
    used
}

/// The size of f(x) where a cited line types f into a set of matrices over
/// a domain holding x: `f : D → the n × m matrices over ℂ`, or `for all k ∈
/// D, f(k) ∈ the n × m matrices over ℂ`.
fn valued(f: &Node, x: &Node, within: Within, facts: &Facts) -> Option<Size> {
    facts.facts.iter().find_map(|fact| {
        let (domain, set) = typed_into(fact, f, facts)?;
        let set = MatrixSet::of(set)?;
        (within.holds(set.entries) && in_domain(x, domain, facts)).then_some(set.size)
    })
}

/// The domain `fact` types `f` over, and the set it types f into; None
/// where it types no such thing.
fn typed_into<'f>(
    fact: &'f Node,
    f: &Node,
    facts: &Facts,
) -> Option<(&'f Node, &'f Node)> {
    match (fact.notation(), fact.children()) {
        (FUNCTION_TYPE, [g, domain, codomain]) if same(g, f, facts.ctx) => {
            Some((domain, codomain))
        }
        (FOR_ALL, [bound, domain, body]) => {
            let (MEMBERSHIP, [value, into]) = (body.notation(), body.children()) else {
                return None;
            };
            let (APPLICATION, [g, at]) = (value.notation(), value.children()) else {
                return None;
            };
            (same(g, f, facts.ctx) && at.spelt_alike(bound)).then_some((domain, into))
        }
        _ => None,
    }
}

/// The size of `term` beside the other side of a cited equation.
fn beside(term: &Node, within: Within, facts: &Facts, carry: usize) -> Option<Size> {
    facts.facts.iter().find_map(|f| {
        let (EQUALITY, [left, right]) = (f.notation(), f.children()) else {
            return None;
        };
        let other = if same(left, term, facts.ctx) {
            right
        } else if same(right, term, facts.ctx) {
            left
        } else {
            return None;
        };
        size_of(other, within, facts, carry)
    })
}
