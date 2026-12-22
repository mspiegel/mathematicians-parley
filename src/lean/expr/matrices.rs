//! Matrices and vectors (`LEAN.md`, matrices). A matrix is a Mathlib
//! `Matrix` whose rows and columns are the page's own numbers,
//! `Finset.Icc 1 n` and `Finset.Icc 1 m`, and a vector an n × 1 matrix,
//! its one column `Finset.Icc 1 1`, as the page reads it. An entry A(i, j)
//! is the bridges' `entry A i j`, 0 off the matrix, and x(i) is `entry x i
//! 1`: that i and j are in range is the entry's condition, which the
//! checker asks where the entry is written (`CheckedTheorem::conditions`).
//! A product is Mathlib's `*`, a 1 × 1 product the number `entry (xᵀ * y) 1
//! 1` in it, the identity `1` at the matrix type, and det `Matrix.det`.

use super::*;
use crate::formula::notation_id::NotationId;
use crate::lean::doc::bridges::BridgeModule;
use crate::lean::doc::{Arg, Op, PostfixMark, Proof, Quant, Source, TermKind};
use crate::lean::names;
use crate::lean::sets::decided_cases;
use crate::lean::tactics as t;
use crate::matching::matrix_domains;
use crate::notations::{
    ADJUGATE, APPLICATION, BY_CASES, COLUMN_REPLACED, COMPLEX_MATRICES,
    COMPLEX_VECTORS, DETERMINANT, DOT_PRODUCT, IDENTITY_MATRIX, MAP_OF_SEVERAL,
    MATRIX_DIFFERENCE, MATRIX_ENTRY, MATRIX_INVERSE, MATRIX_NEGATION,
    MATRIX_OVER_NUMBER, MATRIX_POWER, MATRIX_PRODUCT, MATRIX_SIGMA, MATRIX_SUM, MINOR,
    ONE_BY_ONE_PRODUCT, REAL_MATRICES, REAL_VECTORS, SCALAR_TIMES_MATRIX, TRACE,
    TRANSPOSE, VECTOR_ENTRY, ZERO_MATRIX, ZERO_VECTOR,
};

/// Where the bridges' matrix definitions are.
const BRIDGE: Source = Source::Bridge(BridgeModule::Matrices);

/// The range of a minor's rows or columns, `Finset.Icc 1 (n - 1)` of the
/// whole matrix's `Finset.Icc 1 n`, as the bridges' `minor` types it. None
/// for a range written otherwise.
fn less_one_range(range: &Printed) -> Option<Printed> {
    let TermKind::App { args, .. } = &range.kind else {
        return None;
    };
    let [Arg::Explicit(from), Arg::Explicit(to)] = args.as_slice() else {
        return None;
    };
    let int = LeanType::Num(Num::Int);
    let less = Printed::infix(
        Op::MINUS,
        to.clone(),
        Printed::numeral("1", int.clone()),
        int,
    );
    Some(icc(from.clone(), less))
}

/// A define of a matrix entry by entry, as the page reads it: `let E(x, y)
/// = value, for x ∈ {1, …, rows}, y ∈ {1, …, columns}`.
pub struct EntrywiseMap<'n> {
    /// The letter of a row, x.
    pub row: &'n str,
    /// The number of rows, the end of x's range.
    pub rows: &'n Node,
    /// The letter of a column, y.
    pub column: &'n str,
    /// The number of columns, the end of y's range.
    pub columns: &'n Node,
    /// The entry at row x and column y.
    pub value: &'n Node,
}

/// How a number takes a matrix (`Writer::multiple`).
#[derive(Clone, Copy)]
enum Multiple {
    /// c·A, `c • A`.
    Times,
    /// A/c, `c⁻¹ • A`.
    Over,
}

/// The number type of entries over ℝ or over ℂ.
pub fn entries_of(set: &Node) -> Option<Num> {
    match set.notation() {
        REAL_MATRICES | REAL_VECTORS => Some(Num::Real),
        COMPLEX_MATRICES | COMPLEX_VECTORS => Some(Num::Complex),
        _ => None,
    }
}

/// The letter type of a matrix's Lean type, or of a function's from numbers
/// to numbers, for a letter that names such a term. None for any other type.
pub fn letter_type_of(ty: &LeanType) -> Option<LetterType> {
    match ty {
        LeanType::Matrix {
            rows,
            columns,
            entries,
        } => Some(LetterType::Matrix {
            rows: (**rows).clone(),
            columns: (**columns).clone(),
            entries: *entries,
        }),
        LeanType::Fun { from, to } => match (&**from, &**to) {
            (LeanType::Num(from), LeanType::Num(to)) => {
                Some(LetterType::function(*from, *to))
            }
            _ => None,
        },
        _ => None,
    }
}

/// The type two matrices of one size meet at, in a sum or an equation:
/// each size as the simpler of its two spellings (`simpler`), with the
/// wider of their entries. None where either is no matrix.
fn widest(a: &Printed, b: &Printed) -> Option<LeanType> {
    match (a.ty.as_ref()?, b.ty.as_ref()?) {
        (
            LeanType::Matrix {
                rows,
                columns,
                entries: left,
            },
            LeanType::Matrix {
                rows: other_rows,
                columns: other_columns,
                entries: right,
            },
        ) => Some(LeanType::Matrix {
            rows: Box::new(simpler(rows, other_rows).clone()),
            columns: Box::new(simpler(columns, other_columns).clone()),
            entries: (*left).max(*right),
        }),
        _ => None,
    }
}

/// Of two spellings of one size, the one a matrix is moved to where the
/// two meet (`resized`): the one of fewer parts, and of two as large the
/// first in a fixed order. Which side of a sum or an equation a spelling
/// stands on does not choose it, so `B = M` and `M = B` are written alike
/// but turned.
fn simpler<'p>(a: &'p Printed, b: &'p Printed) -> &'p Printed {
    let key = |p: &Printed| (p.walk().len(), format!("{p:?}"));
    match key(b) < key(a) {
        true => b,
        false => a,
    }
}

/// Whether a matrix of type `have` is one of type `want`: the same sizes,
/// its entries in a type `want`'s entries hold, a real matrix being a
/// complex one as the page reads it. Any other type only where the two
/// are one.
fn within(have: &LeanType, want: &LeanType) -> bool {
    match (have, want) {
        (
            LeanType::Matrix {
                rows,
                columns,
                entries: own,
            },
            LeanType::Matrix {
                rows: wanted_rows,
                columns: wanted_columns,
                entries: wanted,
            },
        ) => {
            rows == wanted_rows
                && columns == wanted_columns
                && own.num() <= wanted.num()
        }
        _ => have == want,
    }
}

/// `m` as a matrix over `entries`: a real matrix where complex entries are
/// wanted is `complexOf m`, each entry cast, since Lean adds and multiplies
/// matrices only of one type (Metamath raises it by `gmcress`). Any other
/// term is kept as it is, a matrix of K among them, whose type the citation
/// gives.
fn raised(m: Printed, entries: Scalars) -> Printed {
    match m.ty.clone() {
        Some(LeanType::Matrix {
            rows,
            columns,
            entries: Scalars::Of(Num::Real),
        }) if entries == Scalars::Of(Num::Complex) => Printed::applied(
            "LeanBridges.Matrices.complexOf",
            BRIDGE,
            vec![m],
            LeanType::Matrix {
                rows,
                columns,
                entries,
            },
        ),
        _ => m,
    }
}

/// `m` at the sizes of the ranges `rows` and `columns`, which the checker
/// took as its own though written apart from them
/// (`CheckedTheorem::equal_by_algebra`): `(resized (by ring) (by ring) m :
/// Matrix rows columns R)`, since Lean types a matrix by its sizes. `m`
/// itself where its ranges are written as those, or where it is no matrix.
fn resized(m: Printed, rows: &Printed, columns: &Printed) -> Printed {
    let Some(LeanType::Matrix {
        rows: own_rows,
        columns: own_columns,
        entries,
    }) = m.ty.clone()
    else {
        return m;
    };
    if *own_rows == *rows && *own_columns == *columns {
        return m;
    }
    let by_ring = || t::by_term(Proof::By(t::call("ring", vec![])));
    let to = LeanType::Matrix {
        rows: Box::new(rows.clone()),
        columns: Box::new(columns.clone()),
        entries,
    };
    // The sizes moved to are said by the ascription alone, so that the
    // statement writes each size as often as the page does.
    Printed::cast(
        Printed::applied(
            "LeanBridges.Matrices.resized",
            BRIDGE,
            vec![by_ring(), by_ring(), m],
            to.clone(),
        ),
        to,
    )
}

/// `m` at the sizes of the matrix type `ty` (`resized`); `m` itself for a
/// type that is no matrix's.
fn at_sizes_of(m: Printed, ty: &LeanType) -> Printed {
    match ty {
        LeanType::Matrix { rows, columns, .. } => resized(m, rows, columns),
        _ => m,
    }
}

/// The type of the entries a matrix's Lean type holds.
fn entries_in(ty: &LeanType) -> Option<Scalars> {
    match ty {
        LeanType::Matrix { entries, .. } => Some(*entries),
        _ => None,
    }
}

/// `Matrix.transpose m`, its rows m's columns. Mathlib's `Aᵀ` is scoped to
/// the namespace, which no generated file opens. None where m is no
/// matrix.
pub fn transposed(m: Printed) -> Option<Printed> {
    let Some(LeanType::Matrix {
        rows,
        columns,
        entries,
    }) = m.ty.clone()
    else {
        return None;
    };
    let ty = LeanType::Matrix {
        rows: columns,
        columns: rows,
        entries,
    };
    Some(Printed::applied(
        "Matrix.transpose",
        Source::Mathlib,
        vec![m],
        ty,
    ))
}

/// `a * b` of two matrices whose sizes fit, A's columns and B's rows at
/// the spelling they meet at (`simpler`), each over the wider of their
/// entries. None where either is no matrix.
fn product(a: Printed, b: Printed) -> Option<Printed> {
    let (
        Some(LeanType::Matrix {
            rows,
            columns: left_between,
            entries: left,
        }),
        Some(LeanType::Matrix {
            rows: right_between,
            columns,
            entries: right,
        }),
    ) = (a.ty.clone(), b.ty.clone())
    else {
        return None;
    };
    let between = simpler(&left_between, &right_between).clone();
    let (a, b) = (resized(a, &rows, &between), resized(b, &between, &columns));
    let entries = left.max(right);
    let ty = LeanType::Matrix {
        rows,
        columns,
        entries,
    };
    let (a, b) = (raised(a, entries), raised(b, entries));
    Some(Printed::of(
        TermKind::Infix {
            op: Op::TIMES,
            lhs: Box::new(a),
            rhs: Box::new(b),
        },
        ty,
    ))
}

/// A size of a set of matrices as a membership's line writes it, and as a
/// reason reads it without its identity elements
/// (`Writer::sizes_read`).
#[derive(Clone, Debug)]
pub struct SizeRead {
    /// The size as written, n + 0.
    pub written: Node,
    /// The size as read, n.
    pub read: Node,
}

impl Writer<'_> {
    /// `ty` with each size of a matrix type as a reason reads it where the
    /// record says it reads it without an identity element
    /// (`Writer::sizes_read`): `Matrix (Finset.Icc 1 (n + 0)) …` as
    /// `Matrix (Finset.Icc 1 n) …`. Any other type as it stands.
    fn sizes_as_read(&self, ty: &LeanType) -> LeanType {
        let LeanType::Matrix {
            rows,
            columns,
            entries,
        } = ty
        else {
            return ty.clone();
        };
        let read = |range: &Printed| -> Printed {
            self.sizes_read
                .iter()
                .find_map(|s| {
                    let written = self.index_range(&s.written).built()?;
                    (written == *range)
                        .then(|| self.index_range(&s.read).built())
                        .flatten()
                })
                .unwrap_or_else(|| range.clone())
        };
        LeanType::Matrix {
            rows: Box::new(read(rows)),
            columns: Box::new(read(columns)),
            entries: *entries,
        }
    }

    /// The Lean type the set `set` gives a letter its `let` line puts in
    /// it: `the n × m matrices over ℝ` a matrix of those sizes, `the
    /// vectors of n real numbers` an n × 1 one. None for any other set.
    pub fn matrix_letter(&self, set: &Node) -> Option<Route<LetterType>> {
        let entries = self.scalars(entries_of(set)?);
        let one = Node::numeral("1");
        let (rows, columns) = match set.children() {
            [rows, columns] => (rows, columns),
            [length] => (length, &one),
            _ => {
                return Some(Route::no(
                    "a set of matrices of other than one or two sizes",
                ))
            }
        };
        Some(match (self.index_range(rows), self.index_range(columns)) {
            (Route::Built(rows), Route::Built(columns)) => {
                Route::Built(LetterType::Matrix {
                    rows,
                    columns,
                    entries,
                })
            }
            (Route::Declined(d), _) | (_, Route::Declined(d)) => Route::Declined(d),
        })
    }

    /// The entries of the identity and the zero matrix: their 0s and 1s
    /// are numbers of every field, and Lean multiplies and adds matrices
    /// only of one type, so they take the widest of the theorem's matrices,
    /// ℝ where it has none over ℂ, and K in an item over K.
    fn literal_entries(&self) -> Scalars {
        self.letters
            .values()
            .filter_map(|ty| match ty {
                LetterType::Matrix { entries, .. } => Some(*entries),
                // A map into a set of matrices, B of `B : {0, …, n} → the n
                // × n matrices over ℂ`, by what its values hold.
                LetterType::Map {
                    to: Members::Matrices(ty),
                    ..
                } => match &**ty {
                    LeanType::Matrix { entries, .. } => Some(*entries),
                    _ => None,
                },
                _ => None,
            })
            .fold(Scalars::Of(Num::Real), Scalars::max)
    }

    /// A matrix a define writes entry by entry, `let E(x, y) = value, for
    /// x ∈ {1, …, n}, y ∈ {1, …, m}` (`Shapes::entrywise`): the bridges'
    /// `ofEntries (fun x y => value)`, its two letters integers, as the
    /// page's indices are, at the type `Matrix (Finset.Icc 1 n)
    /// (Finset.Icc 1 m)` over `entries`.
    pub fn entrywise_matrix(
        &self,
        map: &EntrywiseMap<'_>,
        entries: Num,
    ) -> Route<Printed> {
        let (rows, columns) =
            match (self.index_range(map.rows), self.index_range(map.columns)) {
                (Route::Built(rows), Route::Built(columns)) => (rows, columns),
                (Route::Declined(d), _) | (_, Route::Declined(d)) => {
                    return Route::Declined(d)
                }
            };
        let int = LeanType::Num(Num::Int);
        let mut letters = self.letters.clone();
        letters.insert(map.row.to_string(), LetterType::Number(Num::Int));
        letters.insert(map.column.to_string(), LetterType::Number(Num::Int));
        let value = match self.with_letters(letters).number(map.value, entries) {
            Route::Built(v) => v,
            Route::Declined(d) => return Route::Declined(d),
        };
        let lambda = |letter: &str, body: Printed, to: LeanType| {
            Printed::of(
                TermKind::Quantified {
                    quant: Quant::Fun,
                    letter: names::letter(letter),
                    letter_ty: int.clone(),
                    guard: None,
                    body: Box::new(body),
                    bounded: false,
                },
                LeanType::Fun {
                    from: Box::new(int.clone()),
                    to: Box::new(to),
                },
            )
        };
        let inner = lambda(map.column, value, self.num_type(entries));
        let inner_ty = inner.ty.clone().unwrap_or(self.num_type(entries));
        let both = lambda(map.row, inner, inner_ty);
        let ty = LeanType::Matrix {
            rows: Box::new(rows),
            columns: Box::new(columns),
            entries: self.scalars(entries),
        };
        Route::Built(Printed::applied(
            "LeanBridges.Matrices.ofEntries",
            BRIDGE,
            vec![both],
            ty,
        ))
    }

    /// The numbers 1 to `size`, `Finset.Icc (1 : ℤ) n`, integers as the
    /// page's numbers are: the 1 told its type, which a size of numerals
    /// alone would otherwise leave in ℕ.
    fn index_range(&self, size: &Node) -> Route<Printed> {
        match (
            self.number_fixed(&Node::numeral("1"), Num::Int),
            self.number(size, Num::Int),
        ) {
            (Route::Built(one), Route::Built(size)) => Route::Built(icc(one, size)),
            (Route::Declined(d), _) | (_, Route::Declined(d)) => Route::Declined(d),
        }
    }

    /// The number type a matrix's entries are, ℝ for a real matrix, as
    /// `matrix_term` types it.
    pub fn matrix_entries(&self, node: &Node) -> Route<Num> {
        match self.matrix_term(node) {
            Route::Built(m) => match m.ty.as_ref().and_then(entries_in) {
                Some(entries) => Route::Built(entries.num()),
                None => Route::no("a matrix of no matrix type"),
            },
            Route::Declined(d) => Route::Declined(d),
        }
    }

    /// A matrix term where a matrix over `entries` is wanted, an item's
    /// letter over ℂ given a real matrix: raised to it (`raised`). Given for
    /// a letter over K, it is kept, K taking its type.
    pub fn matrix_term_over(&self, node: &Node, entries: Scalars) -> Route<Printed> {
        self.matrix_term(node).map(|m| raised(m, entries))
    }

    /// A matrix, a vector among them: a letter a `let` line types so, a
    /// product, the identity, or a column replaced.
    pub fn matrix_term(&self, node: &Node) -> Route<Printed> {
        match (node.notation(), node.children()) {
            (MATRIX_PRODUCT, [a, b]) => self.matrix_product(a, b),
            // `1` at the matrix type, over the theorem's matrices' field.
            (IDENTITY_MATRIX, [size, _]) => self.index_range(size).map(|range| {
                let ty = LeanType::Matrix {
                    rows: Box::new(range.clone()),
                    columns: Box::new(range),
                    entries: self.literal_entries(),
                };
                Printed::cast(Printed::numeral("1", ty.clone()), ty)
            }),
            (COLUMN_REPLACED, [a, i, b]) => {
                match (
                    self.matrix_term(a),
                    self.number(i, Num::Int),
                    self.matrix_term(b),
                ) {
                    (Route::Built(a), Route::Built(i), Route::Built(b)) => {
                        let Some(ty) = a.ty.clone() else {
                            return Route::no("a column replaced in a term of no type");
                        };
                        Route::Built(Printed::applied(
                            "LeanBridges.Matrices.withColumn",
                            BRIDGE,
                            vec![a, i, b],
                            ty,
                        ))
                    }
                    (Route::Declined(d), _, _)
                    | (_, Route::Declined(d), _)
                    | (_, _, Route::Declined(d)) => Route::Declined(d),
                }
            }
            // A with row i and column j removed: `minor`, one row and one
            // column fewer, its ranges `Finset.Icc 1 (n - 1)`.
            (MINOR, [a, i, j]) => {
                let (a, i, j) = match (
                    self.matrix_term(a),
                    self.number(i, Num::Int),
                    self.number(j, Num::Int),
                ) {
                    (Route::Built(a), Route::Built(i), Route::Built(j)) => (a, i, j),
                    (Route::Declined(d), _, _)
                    | (_, Route::Declined(d), _)
                    | (_, _, Route::Declined(d)) => return Route::Declined(d),
                };
                let Some(LeanType::Matrix {
                    rows,
                    columns,
                    entries,
                }) = a.ty.clone()
                else {
                    return Route::no(
                        "a row and a column removed from a term of no matrix type",
                    );
                };
                let (Some(rows), Some(columns)) =
                    (less_one_range(&rows), less_one_range(&columns))
                else {
                    return Route::no(
                        "a row and a column removed from a matrix of no written size",
                    );
                };
                Route::Built(Printed::applied(
                    "LeanBridges.Matrices.minor",
                    BRIDGE,
                    vec![a, i, j],
                    LeanType::Matrix {
                        rows: Box::new(rows),
                        columns: Box::new(columns),
                        entries,
                    },
                ))
            }
            (MATRIX_SUM | MATRIX_DIFFERENCE, [a, b]) => {
                let (a, b) = match (self.matrix_term(a), self.matrix_term(b)) {
                    (Route::Built(a), Route::Built(b)) => (a, b),
                    (Route::Declined(d), _) | (_, Route::Declined(d)) => {
                        return Route::Declined(d)
                    }
                };
                let Some(ty) = widest(&a, &b) else {
                    return Route::no("a sum of terms that are no matrices");
                };
                let entries = entries_in(&ty).unwrap_or(Scalars::Of(Num::Real));
                let (a, b) = (at_sizes_of(a, &ty), at_sizes_of(b, &ty));
                let (a, b) = (raised(a, entries), raised(b, entries));
                let op = match node.notation() {
                    MATRIX_SUM => Op::PLUS,
                    _ => Op::MINUS,
                };
                Route::Built(Printed::of(
                    TermKind::Infix {
                        op,
                        lhs: Box::new(a),
                        rhs: Box::new(b),
                    },
                    ty,
                ))
            }
            // `c • A`, the number at the type of the entries; x·c is this
            // tree.
            (SCALAR_TIMES_MATRIX, [c, a]) => self.multiple(c, a, Multiple::Times),
            // A/c, (1/c)·A: `c⁻¹ • A`. That c is not 0 is the notation's
            // condition, which the checker asks where it is written.
            (MATRIX_OVER_NUMBER, [a, c]) => self.multiple(c, a, Multiple::Over),
            // −A, each entry negated: Mathlib's `-A`, of A's type.
            (MATRIX_NEGATION, [a]) => {
                let a = match self.matrix_term(a) {
                    Route::Built(a) => a,
                    declined => return declined,
                };
                let Some(ty) = a.ty.clone() else {
                    return Route::no("minus a term of no type");
                };
                Route::Built(Printed::of(TermKind::Neg(Box::new(a)), ty))
            }
            // `A ^ k`, a power of a monoid, its exponent a natural number.
            (MATRIX_POWER, [a, k]) => {
                match (self.matrix_term(a), self.number(k, Num::Nat)) {
                    (Route::Built(a), Route::Built(k)) => {
                        let Some(ty) = a.ty.clone() else {
                            return Route::no("a power of a term of no type");
                        };
                        Route::Built(Printed::of(
                            TermKind::Infix {
                                op: Op::POWER,
                                lhs: Box::new(a),
                                rhs: Box::new(k),
                            },
                            ty,
                        ))
                    }
                    (Route::Declined(d), _) | (_, Route::Declined(d)) => {
                        Route::Declined(d)
                    }
                }
            }
            // `0` at the matrix type, over the field the identity is; the
            // zero vector is the one of one column.
            (ZERO_MATRIX, [rows, columns]) => self.zero_matrix(rows, columns),
            (ZERO_VECTOR, [length]) => self.zero_matrix(length, &Node::numeral("1")),
            // `Matrix.adjugate A`, of A's type.
            (ADJUGATE, [a]) => {
                let a = match self.matrix_term(a) {
                    Route::Built(a) => a,
                    declined => return declined,
                };
                let Some(ty) = a.ty.clone() else {
                    return Route::no("an adjugate of a term of no type");
                };
                Route::Built(Printed::applied(
                    "Matrix.adjugate",
                    Source::Mathlib,
                    vec![a],
                    ty,
                ))
            }
            // `Matrix.transpose A`, its rows A's columns (`transposed`).
            (TRANSPOSE, [a]) => match self.matrix_term(a) {
                Route::Built(a) => match transposed(a) {
                    Some(t) => Route::Built(t),
                    None => Route::no("a transpose of a term that is no matrix"),
                },
                declined => declined,
            },
            // `A⁻¹`, Mathlib's inverse of a square matrix, of A's type.
            (MATRIX_INVERSE, [a]) => {
                let a = match self.matrix_term(a) {
                    Route::Built(a) => a,
                    declined => return declined,
                };
                let Some(ty) = a.ty.clone() else {
                    return Route::no("an inverse of a term of no type");
                };
                Route::Built(Printed::of(
                    TermKind::Postfix {
                        mark: PostfixMark::Inverse,
                        inner: Box::new(a),
                    },
                    ty,
                ))
            }
            // A value of a map into a set of matrices, `B k`.
            (APPLICATION, [f, x]) => self.matrix_value(f, x),
            // B(k) if k ∈ {0, …, n − 1}, the zero matrix otherwise: Lean's
            // `ite`, as a value by cases of numbers.
            (BY_CASES, [first, condition, otherwise]) => {
                let (a, b) =
                    match (self.matrix_term(first), self.matrix_term(otherwise)) {
                        (Route::Built(a), Route::Built(b)) => (a, b),
                        (Route::Declined(d), _) | (_, Route::Declined(d)) => {
                            return Route::Declined(d)
                        }
                    };
                self.formula(condition).map(|c| decided_cases(c, a, b))
            }
            (MATRIX_SIGMA, _) => self.matrix_sum(node),
            // The map sending i ∈ {1, …, n}, j ∈ {1, …, m} to v, a matrix a
            // define of two reads out as: entry by entry, as a define in a
            // proof is (`entrywise_matrix`), over the numbers v is in.
            (MAP_OF_SEVERAL, [row, rows, column, columns, value]) => {
                let Some(size) = matrix_domains(&[rows, columns]) else {
                    return Route::no("a map of two on other than ranges from 1");
                };
                let mut letters = self.letters.clone();
                letters.insert(row.text().to_string(), LetterType::Number(Num::Int));
                letters.insert(column.text().to_string(), LetterType::Number(Num::Int));
                let entries = match self.with_letters(letters).carrier(value) {
                    Route::Built(n) => n,
                    Route::Declined(d) => return Route::Declined(d),
                };
                let (row, column) = (row.text(), column.text());
                let map = EntrywiseMap {
                    row: &row,
                    rows: &size.rows,
                    column: &column,
                    columns: &size.columns,
                    value,
                };
                self.entrywise_matrix(&map, entries)
            }
            (NAME, _) => match self.letters.get(node.text().as_str()) {
                Some(ty @ LetterType::Matrix { .. }) => Route::Built(Printed::letter(
                    super::super::names::letter(&node.text()),
                    ty.lean_type(),
                )),
                _ => Route::no(format!("{} is no matrix a line types", node.text())),
            },
            _ => Route::no(format!("{} as a matrix", node.notation_name())),
        }
    }

    /// A·B, A·x, xᵀ·A or u·uᵀ: `a * b` (`product`).
    fn matrix_product(&self, a: &Node, b: &Node) -> Route<Printed> {
        match (self.matrix_term(a), self.matrix_term(b)) {
            (Route::Built(a), Route::Built(b)) => match product(a, b) {
                Some(p) => Route::Built(p),
                None => Route::no("a product of terms that are no matrices"),
            },
            (Route::Declined(d), _) | (_, Route::Declined(d)) => Route::Declined(d),
        }
    }

    /// The 1 × 1 matrix a number of matrices is the one entry of: xᵀ·y of
    /// the 1 × 1 product, and of the dot product x·y the product xᵀ·y it
    /// is (`SYNTAX.md`). None for any other term.
    fn one_by_one(&self, node: &Node) -> Option<Route<Printed>> {
        let (left, right) = match (node.notation(), node.children()) {
            (ONE_BY_ONE_PRODUCT, [a, b]) => (self.matrix_term(a), self.matrix_term(b)),
            (DOT_PRODUCT, [x, y]) => {
                let row = match self.matrix_term(x) {
                    Route::Built(x) => match transposed(x) {
                        Some(row) => Route::Built(row),
                        None => Route::no("a dot product of a term that is no vector"),
                    },
                    declined => declined,
                };
                (row, self.matrix_term(y))
            }
            _ => return None,
        };
        Some(match (left, right) {
            (Route::Built(a), Route::Built(b)) => match product(a, b) {
                Some(p) => Route::Built(p),
                None => Route::no("a 1 × 1 product of terms that are no matrices"),
            },
            (Route::Declined(d), _) | (_, Route::Declined(d)) => Route::Declined(d),
        })
    }

    /// `(0 : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) K)`, over the field
    /// the identity is.
    fn zero_matrix(&self, rows: &Node, columns: &Node) -> Route<Printed> {
        match (self.index_range(rows), self.index_range(columns)) {
            (Route::Built(rows), Route::Built(columns)) => {
                let ty = LeanType::Matrix {
                    rows: Box::new(rows),
                    columns: Box::new(columns),
                    entries: self.literal_entries(),
                };
                Route::Built(Printed::cast(Printed::numeral("0", ty.clone()), ty))
            }
            (Route::Declined(d), _) | (_, Route::Declined(d)) => Route::Declined(d),
        }
    }

    /// c·A, `c • A`, or A/c, `c⁻¹ • A`: the number at the type of the
    /// entries, the wider of its own and A's, A raised to it.
    fn multiple(&self, c: &Node, a: &Node, multiple: Multiple) -> Route<Printed> {
        let a = match self.matrix_term(a) {
            Route::Built(a) => a,
            declined => return declined,
        };
        let Some(LeanType::Matrix {
            rows,
            columns,
            entries,
        }) = a.ty.clone()
        else {
            return Route::no("a number times a term that is no matrix");
        };
        let at = match self.carrier(c) {
            Route::Built(at) => at.max(entries.num()),
            Route::Declined(d) => return Route::Declined(d),
        };
        let pinned = self.pinned(c);
        let c = match self.number(c, at) {
            Route::Built(c) => c,
            declined => return declined,
        };
        // A number nothing in it types, −1 of −1·I, is told its type: Lean
        // would take it in ℕ, where −1 is no number.
        let c = match pinned {
            true => c,
            false => Printed::cast(c, self.num_type(at)),
        };
        let c = match multiple {
            Multiple::Times => c,
            Multiple::Over => Printed::of(
                TermKind::Postfix {
                    mark: PostfixMark::Inverse,
                    inner: Box::new(c),
                },
                self.num_type(at),
            ),
        };
        let at = self.scalars(at);
        let a = raised(a, at);
        Route::Built(Printed::of(
            TermKind::Infix {
                op: Op::SMUL,
                lhs: Box::new(c),
                rhs: Box::new(a),
            },
            LeanType::Matrix {
                rows,
                columns,
                entries: at,
            },
        ))
    }

    /// f(x) of a map a `let` line types into a set of matrices, `f x` at
    /// their type.
    fn matrix_value(&self, f: &Node, x: &Node) -> Route<Printed> {
        let Some(
            map @ LetterType::Map {
                from,
                to: Members::Matrices(ty),
            },
        ) = self.letters.get(f.text().as_str())
        else {
            return Route::no(format!("{} is no map into a set of matrices", f.text()));
        };
        let x = match from.as_slice() {
            [Members::Numbers(n)] => self.number(x, *n),
            _ => return Route::no("a map into matrices from what are no numbers"),
        };
        x.map(|x| {
            Printed::of(
                TermKind::App {
                    head: Box::new(Printed::letter(
                        super::super::names::letter(&f.text()),
                        map.lean_type(),
                    )),
                    args: vec![super::super::doc::Arg::Explicit(x)],
                    explicit: false,
                },
                (**ty).clone(),
            )
        })
    }

    /// Σ(k = a to b) X of square matrices, `∑ k ∈ Finset.Icc a b, X`, at
    /// the type of its terms.
    fn matrix_sum(&self, node: &Node) -> Route<Printed> {
        let s = match self.summed(node) {
            Route::Built(s) => s,
            Route::Declined(d) => return Route::Declined(d),
        };
        let Over::Range { from, to } = s.over else {
            return Route::no("a sum of matrices over other than a range");
        };
        let set = match (
            self.number_fixed(from, Num::Int),
            self.number_fixed(to, Num::Int),
        ) {
            (Route::Built(f), Route::Built(t)) => icc(f, t),
            (Route::Declined(d), _) | (_, Route::Declined(d)) => {
                return Route::Declined(d)
            }
        };
        let term = match s.inner.matrix_term(s.term) {
            Route::Built(t) => t,
            declined => return declined,
        };
        let Some(ty) = term.ty.clone() else {
            return Route::no("a sum of terms of no type");
        };
        Route::Built(Printed::of(
            TermKind::Bound {
                form: super::super::doc::BoundForm::BigOp {
                    product: false,
                    finite: false,
                    set: Box::new(set),
                    need: 0,
                },
                letter: super::super::names::letter(&s.index.text()),
                letter_ty: LeanType::Num(Num::Int),
                body: Box::new(term),
            },
            ty,
        ))
    }

    /// A number a matrix gives, with its type: an entry, `entry A i j`, of
    /// a vector `entry x i 1`, a determinant, `Matrix.det A`, a trace,
    /// `Matrix.trace A`, and a 1 × 1 product or a dot product, the one
    /// entry `entry (xᵀ * y) 1 1` (`one_by_one`). None for any other term.
    pub fn matrix_number(&self, node: &Node) -> Option<Route<(Printed, Num)>> {
        const NUMBERS: &[NotationId] = &[
            MATRIX_ENTRY,
            VECTOR_ENTRY,
            DETERMINANT,
            TRACE,
            ONE_BY_ONE_PRODUCT,
            DOT_PRODUCT,
        ];
        if !NUMBERS.contains(&node.notation()) {
            return None;
        }
        let one = Node::numeral("1");
        let entry = "LeanBridges.Matrices.entry";
        let (name, source, held, indices): (&str, Source, Route<Printed>, Vec<&Node>) =
            match (node.notation(), node.children()) {
                (MATRIX_ENTRY, [a, rest @ ..]) => {
                    (entry, BRIDGE, self.matrix_term(a), rest.iter().collect())
                }
                (VECTOR_ENTRY, [x, i]) => {
                    (entry, BRIDGE, self.matrix_term(x), vec![i, &one])
                }
                (DETERMINANT, [a]) => {
                    ("Matrix.det", Source::Mathlib, self.matrix_term(a), vec![])
                }
                (TRACE, [a]) => {
                    ("Matrix.trace", Source::Mathlib, self.matrix_term(a), vec![])
                }
                _ => (entry, BRIDGE, self.one_by_one(node)?, vec![&one, &one]),
            };
        let held = match held {
            Route::Built(m) => m,
            Route::Declined(d) => return Some(Route::Declined(d)),
        };
        let Some(entries) = held.ty.as_ref().and_then(entries_in) else {
            return Some(Route::no("an entry of a term that is no matrix"));
        };
        let mut args = vec![held];
        // Each index an integer, as the bridge's `entry` takes it.
        for index in indices {
            match self.number(index, Num::Int) {
                Route::Built(i) => args.push(i),
                Route::Declined(d) => return Some(Route::Declined(d)),
            }
        }
        Some(Route::Built((
            Printed::applied(name, source, args, self.num_type(entries.num())),
            entries.num(),
        )))
    }

    /// Two matrices or two vectors equal, `A * B = C`. None for a claim
    /// that is no equation between them.
    pub fn matrix_relation(&self, node: &Node) -> Option<Route<Printed>> {
        let (EQUALITY, [left, right]) = (node.notation(), node.children()) else {
            return None;
        };
        let held = |n: &Node| n.sort().is("matrix");
        if !held(left) && !held(right) {
            return None;
        }
        Some(match (self.matrix_term(left), self.matrix_term(right)) {
            // Both sides at the sizes they meet at, where the two are
            // written apart.
            (Route::Built(l), Route::Built(r)) => match widest(&l, &r) {
                Some(ty) => relation_of("=", at_sizes_of(l, &ty), at_sizes_of(r, &ty)),
                None => relation_of("=", l, r),
            },
            (Route::Declined(d), _) | (_, Route::Declined(d)) => Route::Declined(d),
        })
    }

    /// A ∈ the n × m matrices over ℝ, of a term Lean types so or as a
    /// matrix of that size over a field ℝ holds, R·R in the matrices over
    /// ℂ (`within`), a letter or
    /// a matrix built from others, A·B(k) − 2·A: its type says it, the set
    /// being all of that type, so the claim is `True`. None for any other
    /// claim.
    pub fn matrix_claim(&self, node: &Node) -> Option<Route<Printed>> {
        let (MEMBERSHIP, [a, set]) = (node.notation(), node.children()) else {
            return None;
        };
        entries_of(set)?;
        let wanted = self.matrix_letter(set)?;
        // Both types with their sizes as the reasons read them, where the
        // record says one reads a size without an identity element.
        let within_read = |ty: &LeanType, wanted: &LeanType| {
            within(&self.sizes_as_read(ty), &self.sizes_as_read(wanted))
        };
        let typed = match (&wanted, self.letters.get(a.text().as_str())) {
            (Route::Built(wanted), Some(own)) if a.is_name() => {
                within_read(&own.lean_type(), &wanted.lean_type())
            }
            (Route::Built(wanted), _) => match self.matrix_term(a) {
                Route::Built(term) => term
                    .ty
                    .as_ref()
                    .is_some_and(|ty| within_read(ty, &wanted.lean_type())),
                Route::Declined(_) => false,
            },
            _ => false,
        };
        if typed {
            return Some(Route::Built(Printed::truth()));
        }
        if let Route::Built(wanted) = &wanted {
            if let Some(said) = self.raised_from_real(node, &wanted.lean_type()) {
                return Some(said);
            }
        }
        Some(Route::no(format!(
            "{} in a set of matrices, which no line types it by",
            self.grammar.print(a)
        )))
    }

    /// A ∈ the n × m matrices over ℝ of a complex matrix of that size: some
    /// real matrix raised into ℂ is A, `∃ m, complexOf m = A`, as a complex
    /// number in ℝ is some real number cast (`in_system`), the witness named
    /// by no letter of the membership, its sizes included. None where the
    /// set is not of real matrices or A is not a complex one of its size.
    fn raised_from_real(
        &self,
        membership: &Node,
        want: &LeanType,
    ) -> Option<Route<Printed>> {
        let [a, _] = membership.children() else {
            return None;
        };
        let LeanType::Matrix {
            rows,
            columns,
            entries: Scalars::Of(Num::Real),
        } = want
        else {
            return None;
        };
        let term = match self.matrix_term(a) {
            Route::Built(term) => term,
            Route::Declined(d) => return Some(Route::Declined(d)),
        };
        let over_complex = Scalars::Of(Num::Complex);
        let complex = LeanType::Matrix {
            rows: rows.clone(),
            columns: columns.clone(),
            entries: over_complex,
        };
        if term.ty.as_ref() != Some(&complex) {
            return None;
        }
        let m = witness_letter(membership);
        let real = raised(Printed::letter(m.clone(), want.clone()), over_complex);
        Some(
            relation_of("=", real, term)
                .map(|said| witnessed(m, want.clone(), None, said)),
        )
    }
}
