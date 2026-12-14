//! The shape of a matrix or a vector: its numbers of rows and columns, or
//! its length, and what its entries are (`SYNTAX.md`, a matrix is declared
//! with its size).
//!
//! A letter has the shape of the set its `let` line puts it in, `let A be
//! an n × m matrix over ℝ`, and a defined name the shape of what it names.
//! A product, a column replaced and the identity have the shape their
//! parts give them, by one rule each (`Shapes::of`), and the parts must
//! fit: A·B has as many columns in A as rows in B, and det(A) is of a
//! square A. A term whose parts do not fit is a defect of the page.
//!
//! Two sizes are one where they are equal by algebra with no facts, as
//! `algebra` decides an identity: n and n, (n + 1) − 1 and n. The checker
//! records each letter's shape (`CheckedTheorem::shapes`), and a
//! backend that builds a product at its sizes asks the same rules.

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::sync::LazyLock;

use indexmap::IndexMap;

use super::equal_by_algebra;
use crate::corpus::{Intro, Theorem};
use crate::formula::page::Written;
use crate::formula::{Grammar, Node, Sort, Sorts};
use crate::matching::Defined;
use crate::methods::terms::Targets;
use crate::notations::{
    ADDITIVE, ADJUGATE, APPLICATION, BY_CASES, COLUMN_REPLACED, COMPLEX_MATRICES,
    COMPLEX_VECTORS, DETERMINANT, EQUALITY, EQUAL_CHAIN, FOR_ALL, FUNCTIONS_FROM,
    FUNCTION_TYPE, IDENTITY_MATRIX, INTEGER_RANGE, MATRIX_DIFFERENCE, MATRIX_ENTRY,
    MATRIX_INVERSE, MATRIX_POWER, MATRIX_PRODUCT, MATRIX_SIGMA, MATRIX_SUM,
    MATRIX_TIMES_VECTOR, MEMBERSHIP, MINOR, MINUS, MULTIPLICATIVE, NUMBER_SYSTEMS,
    NUMERAL, POWER, REAL_MATRICES, REAL_VECTORS, SCALAR_TIMES_MATRIX, THERE_IS, TRACE,
    TRANSPOSE, UNARY_MINUS, VECTOR_ENTRY, ZERO_MATRIX,
};
use crate::outcome::{Checked, Problem};
use crate::rules::System;
use crate::sorts::introduction::{Entries, Form, Introduction};
use crate::sorts::{cited_defines, Env};

use super::library::Known;
use super::record::EqualByAlgebra;
use super::Report;

/// The notations of a square matrix of a written size, `the n × n identity
/// matrix`, whose two sizes `Shapes::of` holds alike: a target building one
/// takes its size from the first and leaves the second out.
pub const SQUARE: &[&str] = &["identity-matrix"];

/// A matrix's or a vector's shape.
#[derive(Clone, Debug)]
pub enum Shape {
    /// An n × m matrix: n rows, m columns.
    Matrix {
        rows: Node,
        columns: Node,
        entries: Entries,
    },
    /// A vector of n numbers.
    Vector { length: Node, entries: Entries },
}

impl Shape {
    /// The shape the set `set` holds things of, `the n × m matrices over
    /// ℝ`; None for a set of anything else.
    pub fn held_by(set: &Node) -> Option<Shape> {
        let entries = match set.notation() {
            REAL_MATRICES | REAL_VECTORS => Entries::Real,
            COMPLEX_MATRICES | COMPLEX_VECTORS => Entries::Complex,
            _ => return None,
        };
        match set.children() {
            [rows, columns] => Some(Shape::Matrix {
                rows: rows.clone(),
                columns: columns.clone(),
                entries,
            }),
            [length] => Some(Shape::Vector {
                length: length.clone(),
                entries,
            }),
            _ => None,
        }
    }

    /// What the entries are.
    pub fn entries(&self) -> Entries {
        match self {
            Shape::Matrix { entries, .. } | Shape::Vector { entries, .. } => *entries,
        }
    }

    /// The numbers of the rows, or of a vector's entries.
    pub fn rows(&self) -> &Node {
        match self {
            Shape::Matrix { rows, .. } => rows,
            Shape::Vector { length, .. } => length,
        }
    }

    /// The numbers of the columns; None for a vector.
    pub fn columns(&self) -> Option<&Node> {
        match self {
            Shape::Matrix { columns, .. } => Some(columns),
            Shape::Vector { .. } => None,
        }
    }

    /// Whether `other` is of this size: as many rows and as many columns,
    /// or as long (`ShapeReading::same_number`). What the entries are does
    /// not count.
    pub fn same_size(&self, other: &Shape, r: ShapeReading) -> bool {
        r.same_number(self.rows(), other.rows())
            && match (self.columns(), other.columns()) {
                (Some(a), Some(b)) => r.same_number(a, b),
                (None, None) => true,
                _ => false,
            }
    }

    /// The size as a reader says it: `a n × m matrix`, `a vector of n
    /// numbers`, with the article the size messages use.
    fn described(&self, g: &Grammar) -> String {
        match self {
            Shape::Matrix { rows, columns, .. } => {
                format!("a {} × {} matrix", g.print(rows), g.print(columns))
            }
            Shape::Vector { length, .. } => {
                format!("a vector of {} numbers", g.print(length))
            }
        }
    }
}

/// The letters the binders of a theorem's claims bind, `for all t ∈ S` and
/// `there is t ∈ S`, sorted by their set.
#[derive(Default)]
struct BoundLetters {
    /// Bound over ℝ, a system within it, or a range of integers.
    real: BTreeSet<String>,
    /// Bound over any other set.
    wider: BTreeSet<String>,
}

impl BoundLetters {
    fn read(&mut self, node: &Node) {
        if let (FOR_ALL | THERE_IS, [x, set, _]) = (node.notation(), node.children()) {
            if x.is_name() {
                let into = match real_set(set) {
                    true => &mut self.real,
                    false => &mut self.wider,
                };
                into.insert(x.text().to_string());
            }
        }
        for child in node.children() {
            self.read(child);
        }
    }
}

/// Whether a set a `let` line puts a number letter in holds only real
/// numbers: ℝ or a system within it, or a range of integers.
fn real_set(set: &Node) -> bool {
    match set.notation() {
        NUMBER_SYSTEMS => {
            System::of_sign(&set.text()).is_some_and(|s| s.within(System::R))
        }
        INTEGER_RANGE => true,
        _ => false,
    }
}

/// The size one less than `size`, `n − 1`, as the page writes it: a minor of
/// an n × n matrix is an (n − 1) × (n − 1) one, and a line stating it says
/// `n − 1`.
pub fn less_one(size: &Node) -> Node {
    Node::of(
        MINUS,
        Sort::of("number"),
        vec![size.clone(), Node::numeral("1")],
    )
}

/// The wider of two kinds of entries: a product of a real and a complex
/// matrix has complex entries.
fn wider(a: Entries, b: Entries) -> Entries {
    if a == Entries::Real && b == Entries::Real {
        Entries::Real
    } else {
        Entries::Complex
    }
}

/// What `Shapes::of` reads a term with: the grammar a misfit is printed
/// by, and the targets a size is read by as a term of algebra
/// (`same_number`).
#[derive(Clone, Copy)]
pub struct ShapeReading<'a> {
    pub g: &'a Grammar,
    pub targets: &'a Targets,
    /// Where the sizes found one but written apart are noted, for the
    /// record (`CheckedTheorem::equal_by_algebra`); None where nothing
    /// is recorded.
    pub met: Option<&'a RefCell<Vec<EqualByAlgebra>>>,
}

impl ShapeReading<'_> {
    /// Whether two sizes are one size: equal by algebra with no facts
    /// (`algebra::equal_by_algebra`), (n + 1) − 1 and n, 2·n and n + n.
    pub fn same_number(&self, a: &Node, b: &Node) -> bool {
        let same = equal_by_algebra::equal(a, b, self.targets);
        if let Some(met) = self.met.filter(|_| same) {
            equal_by_algebra::note(&mut met.borrow_mut(), a, b);
        }
        same
    }
}

/// Where a term is written, for a defect in it.
#[derive(Clone, Copy)]
pub struct WrittenAt<'a> {
    pub path: &'a str,
    pub line: usize,
}

/// The shape of each letter and defined name a theorem gives one.
#[derive(Clone, Debug, Default)]
pub struct Shapes {
    pub letters: IndexMap<String, Shape>,
    /// The number letters a `let` line puts in ℝ or a system within it, or
    /// in a range of integers: a number times a matrix of real entries has
    /// real entries when the number is built from these and numerals
    /// (`Shapes::scalar_entries`).
    pub real_numbers: BTreeSet<String>,
    /// The functions a `let` line types into ℝ or a system within it,
    /// `c : {a, …, b} → ℝ`: each value c(k) is a real number, as a letter
    /// of `real_numbers` is.
    pub real_functions: BTreeSet<String>,
    /// The shape of each value of a function a `let` line types into a
    /// set of matrices or vectors, `B : {0, …, n} → the n × n matrices over
    /// ℂ`: what B(k) is.
    pub values: IndexMap<String, Shape>,
    /// The matrices a define writes entry by entry, `E(x, y) = …, for x ∈
    /// {1, …, n}, y ∈ {1, …, m}`, whose shape is not said once: a step that
    /// uses what E is cites the define, read out as its map of two arguments
    /// (`Rule::matrix_map`).
    pub entrywise: BTreeSet<String>,
}

impl Shapes {
    /// No shapes, for a rule over facts a citation was given: the said-once
    /// walk has put each entry those facts write in its system already
    /// (`citing::said_once`).
    pub fn none() -> &'static Shapes {
        static NONE: LazyLock<Shapes> = LazyLock::new(Shapes::default);
        &NONE
    }

    /// The shapes of the letters `thm`'s `let` lines introduce, and of the
    /// names its defines give a matrix or a vector.
    pub fn of_theorem(
        thm: &Theorem,
        env: Env,
        sorts: &Sorts,
        targets: &Targets,
    ) -> Shapes {
        let r = ShapeReading {
            g: env.g,
            targets,
            met: None,
        };
        let mut out = Shapes::default();
        let lets = thm
            .hypotheses
            .iter()
            .filter(|h| h.kind == Intro::Let)
            .map(|h| h.body(&thm.path))
            .chain(thm.steps.iter().flat_map(|s| {
                s.openers
                    .iter()
                    .filter(|o| o.kind == Intro::Let)
                    .map(|o| o.body(&thm.path))
            }));
        // A letter an obtain gives, `B : {0, …, n − 1} → the n × n matrices
        // over ℂ`, is typed by its sentence as a `let` line's is.
        let obtained = thm
            .steps
            .iter()
            .filter(|s| !s.just.obtained.is_empty())
            .flat_map(|s| {
                s.claim
                    .sentences()
                    .into_iter()
                    .map(|sentence| {
                        Written::new(sentence.text(), &thm.path, sentence.line())
                    })
                    .collect::<Vec<_>>()
            });
        for body in lets.chain(obtained) {
            out.read_let(&Introduction::read(body), env.g, sorts);
        }
        let mut claims: Vec<Written> = thm
            .hypotheses
            .iter()
            .filter(|h| h.kind != Intro::Let)
            .map(|h| h.body(&thm.path))
            .collect();
        claims.push(thm.stated());
        claims.extend(thm.steps.iter().map(|s| s.claim.clone()));
        let mut trees = Vec::new();
        for w in &claims {
            for sentence in w.sentences() {
                // A sentence that does not read is `check_formulas`'s to
                // report.
                if let Ok(node) = sentence.read(env.g, sorts) {
                    trees.push(node);
                }
            }
        }
        for tree in &trees {
            out.read_binders(tree);
        }
        out.read_bound_letters(&trees);
        for d in &thm.defines {
            let at = WrittenAt {
                path: &thm.path,
                line: d.line,
            };
            let label = [d.label.clone()];
            for (name, defined) in cited_defines(thm, env, sorts, &label) {
                // A define whose parts do not fit is reported where its
                // term is checked (`check_shapes`).
                match defined {
                    Defined::Term(term) => {
                        if let Ok(Some(shape)) = out.of(&term, r, at) {
                            out.letters.insert(name, shape);
                        }
                    }
                    Defined::Rule(rule) => {
                        // A matrix written entry by entry, E(x, y) for x ∈
                        // {1, …, n}, y ∈ {1, …, m}: n × m, its entries
                        // real where its body is built from real numbers,
                        // A(x, y)·B(y, x) of real A and B, and complex
                        // otherwise.
                        if let Some(size) = rule.matrix_size() {
                            let entries = out.scalar_entries(&rule.body);
                            out.entrywise.insert(name.clone());
                            out.letters.insert(
                                name,
                                Shape::Matrix {
                                    rows: size.rows,
                                    columns: size.columns,
                                    entries,
                                },
                            );
                        // A function whose values are matrices, F(k) = B(k)
                        // if k ∈ {0, …, n − 1} and O otherwise: the shape of
                        // its values, as a map a `let` line types into
                        // matrices.
                        } else if let Ok(Some(shape)) = out.of(&rule.body, r, at) {
                            out.values.insert(name, shape);
                        // A function whose values are numbers built from
                        // real ones, w(k) = c(k) − C(k)(x, y): real, as a
                        // `let` line typing it into ℝ makes it.
                        } else if out.scalar_entries(&rule.body) == Entries::Real {
                            out.real_functions.insert(name);
                        }
                    }
                }
            }
        }
        out
    }

    /// The letters bound by `for all t ∈ ℝ` or `there is t ∈ ℝ` in `trees`,
    /// put among the real numbers, as a `let` line's are: within its binder
    /// the letter is a real number. A letter a binder elsewhere takes over
    /// a wider set is left out, a letter being one name across a theorem.
    pub fn read_bound_letters(&mut self, trees: &[Node]) {
        let mut bound = BoundLetters::default();
        for tree in trees {
            bound.read(tree);
        }
        self.real_numbers
            .extend(bound.real.difference(&bound.wider).cloned());
    }

    /// The shape a `let` line gives its letter, where it is a matrix or a
    /// vector. A line that does not read is `check_formulas`'s to report.
    pub fn read_let(&mut self, introduced: &Introduction, g: &Grammar, sorts: &Sorts) {
        let Ok(said) = introduced.asserted(g, sorts) else {
            return;
        };
        let (Form::Matrix { name, .. } | Form::Vector { name, .. }) = &introduced.form
        else {
            for node in &said {
                match (node.notation(), node.children()) {
                    (MEMBERSHIP, [x, set]) if x.is_name() && real_set(set) => {
                        self.real_numbers.insert(x.text().to_string());
                    }
                    (FUNCTION_TYPE, [f, _, into]) if f.is_name() && real_set(into) => {
                        self.real_functions.insert(f.text().to_string());
                    }
                    (FUNCTION_TYPE, [f, _, into]) if f.is_name() => {
                        if let Some(shape) = Shape::held_by(into) {
                            self.values.insert(f.text().to_string(), shape);
                        }
                    }
                    _ => {}
                }
            }
            return;
        };
        for node in &said {
            if let (MEMBERSHIP, [_, set]) = (node.notation(), node.children()) {
                if let Some(shape) = Shape::held_by(set) {
                    self.letters.insert(name.clone(), shape);
                }
            }
        }
    }

    /// The shape of each value of a function a binder of `node` types into
    /// a set of matrices or vectors, B of `there is B : {0, …, d} → the n ×
    /// n matrices over ℂ with …`, as a `let` line typing B gives it. The
    /// binder is built over the functions from one set to the other.
    pub fn read_binders(&mut self, node: &Node) {
        if let (FOR_ALL | THERE_IS, [f, functions, _]) =
            (node.notation(), node.children())
        {
            if let (FUNCTIONS_FROM, [_, into]) =
                (functions.notation(), functions.children())
            {
                if let (true, Some(shape)) = (f.is_name(), Shape::held_by(into)) {
                    self.values.insert(f.text().to_string(), shape);
                }
            }
        }
        for child in node.children() {
            self.read_binders(child);
        }
    }

    /// The shape of `node`, by the rule of its notation; None for a term
    /// that is no matrix or vector. A term whose parts do not fit is a
    /// defect, reported at `at`.
    pub fn of(
        &self,
        node: &Node,
        r: ShapeReading,
        at: WrittenAt,
    ) -> Checked<Option<Shape>> {
        let g = r.g;
        let misfit = |why: String| Problem::new(at.path, at.line, why);
        let shown = |n: &Node| g.print(n);
        if node.is_name() {
            return Ok(self.letters.get(node.text().as_str()).cloned());
        }
        let parts = node.children();
        Ok(Some(match (node.notation(), parts) {
            (MATRIX_PRODUCT, [a, b]) => {
                let (Some(left), Some(right)) =
                    (self.of(a, r, at)?, self.of(b, r, at)?)
                else {
                    return Ok(None);
                };
                let (Some(between), Some(columns)) = (left.columns(), right.columns())
                else {
                    return Ok(None);
                };
                if !r.same_number(between, right.rows()) {
                    return Err(misfit(format!(
                        "{} multiplies a matrix of {} columns by one of {} rows; a product of matrices needs as many columns in the first as rows in the second",
                        shown(node),
                        shown(between),
                        shown(right.rows())
                    )));
                }
                Shape::Matrix {
                    rows: left.rows().clone(),
                    columns: columns.clone(),
                    entries: wider(left.entries(), right.entries()),
                }
            }
            (MATRIX_TIMES_VECTOR, [a, x]) => {
                let (Some(left), Some(right)) =
                    (self.of(a, r, at)?, self.of(x, r, at)?)
                else {
                    return Ok(None);
                };
                let Some(columns) = left.columns() else {
                    return Ok(None);
                };
                if !r.same_number(columns, right.rows()) {
                    return Err(misfit(format!(
                        "{} multiplies a matrix of {} columns by a vector of {} numbers; the vector needs as many numbers as the matrix has columns",
                        shown(node),
                        shown(columns),
                        shown(right.rows())
                    )));
                }
                Shape::Vector {
                    length: left.rows().clone(),
                    entries: wider(left.entries(), right.entries()),
                }
            }
            (IDENTITY_MATRIX, [rows, columns]) => {
                if !r.same_number(rows, columns) {
                    return Err(misfit(format!(
                        "{} is not square; an identity matrix is n × n",
                        shown(node)
                    )));
                }
                Shape::Matrix {
                    rows: rows.clone(),
                    columns: columns.clone(),
                    entries: Entries::Real,
                }
            }
            (COLUMN_REPLACED, [a, _, b]) => {
                let (Some(matrix), Some(column)) =
                    (self.of(a, r, at)?, self.of(b, r, at)?)
                else {
                    return Ok(None);
                };
                self.square(&matrix, node, r, at)?;
                if !r.same_number(matrix.rows(), column.rows()) {
                    return Err(misfit(format!(
                        "{} puts a vector of {} numbers in a column of {} entries",
                        shown(node),
                        shown(column.rows()),
                        shown(matrix.rows())
                    )));
                }
                let Shape::Matrix {
                    rows,
                    columns,
                    entries,
                } = matrix
                else {
                    return Ok(None);
                };
                Shape::Matrix {
                    rows,
                    columns,
                    entries: wider(entries, column.entries()),
                }
            }
            (DETERMINANT | TRACE, [a]) => {
                if let Some(matrix) = self.of(a, r, at)? {
                    self.square(&matrix, node, r, at)?;
                }
                return Ok(None);
            }
            // Aᵀ, of any size: its rows are A's columns.
            (TRANSPOSE, [a]) => match self.of(a, r, at)? {
                Some(Shape::Matrix {
                    rows,
                    columns,
                    entries,
                }) => Shape::Matrix {
                    rows: columns,
                    columns: rows,
                    entries,
                },
                _ => return Ok(None),
            },
            // adj(A) and A⁻¹, of a square matrix and of its size.
            (ADJUGATE | MATRIX_INVERSE, [a]) => {
                let Some(matrix) = self.of(a, r, at)? else {
                    return Ok(None);
                };
                self.square(&matrix, node, r, at)?;
                matrix
            }
            // A with row i and column j removed: one row and one column
            // fewer, its sizes written n − 1 (`less_one`).
            (MINOR, [a, i, j]) => {
                self.of(i, r, at)?;
                self.of(j, r, at)?;
                let Some(Shape::Matrix {
                    rows,
                    columns,
                    entries,
                }) = self.of(a, r, at)?
                else {
                    return Ok(None);
                };
                Shape::Matrix {
                    rows: less_one(&rows),
                    columns: less_one(&columns),
                    entries,
                }
            }
            (MATRIX_SUM | MATRIX_DIFFERENCE, [a, b]) => {
                let (Some(left), Some(right)) =
                    (self.of(a, r, at)?, self.of(b, r, at)?)
                else {
                    return Ok(None);
                };
                let (Some(left_columns), Some(right_columns)) =
                    (left.columns(), right.columns())
                else {
                    return Ok(None);
                };
                if !r.same_number(left.rows(), right.rows())
                    || !r.same_number(left_columns, right_columns)
                {
                    return Err(misfit(format!(
                        "{} joins a {} × {} matrix and a {} × {} one; a sum or difference of matrices needs one size",
                        shown(node),
                        shown(left.rows()),
                        shown(left_columns),
                        shown(right.rows()),
                        shown(right_columns)
                    )));
                }
                Shape::Matrix {
                    rows: left.rows().clone(),
                    columns: left_columns.clone(),
                    entries: wider(left.entries(), right.entries()),
                }
            }
            (SCALAR_TIMES_MATRIX, [c, a]) => {
                self.of(c, r, at)?;
                let Some(Shape::Matrix {
                    rows,
                    columns,
                    entries,
                }) = self.of(a, r, at)?
                else {
                    return Ok(None);
                };
                Shape::Matrix {
                    rows,
                    columns,
                    entries: wider(entries, self.scalar_entries(c)),
                }
            }
            (MATRIX_POWER, [a, k]) => {
                self.of(k, r, at)?;
                let Some(matrix) = self.of(a, r, at)? else {
                    return Ok(None);
                };
                self.square(&matrix, node, r, at)?;
                matrix
            }
            (ZERO_MATRIX, [rows, columns]) => Shape::Matrix {
                rows: rows.clone(),
                columns: columns.clone(),
                entries: Entries::Real,
            },
            // A value by cases, B(k) if k ∈ {0, …, n − 1} and O otherwise:
            // the shape of each case, one shape in every case.
            (BY_CASES, [first, condition, otherwise]) => {
                self.of(condition, r, at)?;
                let (Some(first_shape), Some(other_shape)) =
                    (self.of(first, r, at)?, self.of(otherwise, r, at)?)
                else {
                    return Ok(None);
                };
                if !first_shape.same_size(&other_shape, r) {
                    return Err(misfit(format!(
                        "{} is a matrix of one size in one case and of another in another",
                        shown(node)
                    )));
                }
                match (first_shape, other_shape.entries()) {
                    (
                        Shape::Matrix {
                            rows,
                            columns,
                            entries,
                        },
                        other,
                    ) => Shape::Matrix {
                        rows,
                        columns,
                        entries: wider(entries, other),
                    },
                    (Shape::Vector { length, entries }, other) => Shape::Vector {
                        length,
                        entries: wider(entries, other),
                    },
                }
            }
            // A value of a function into a set of matrices or vectors.
            (APPLICATION, [f, x]) if f.is_name() => {
                self.of(x, r, at)?;
                return Ok(self.values.get(f.text().as_str()).cloned());
            }
            // A sum of square matrices, summed in their ring (`matrix-sigma`).
            (MATRIX_SIGMA, [_, from, to, term]) => {
                self.of(from, r, at)?;
                self.of(to, r, at)?;
                let Some(matrix) = self.of(term, r, at)? else {
                    return Ok(None);
                };
                self.square(&matrix, node, r, at)?;
                matrix
            }
            // A = B, A ≠ B and A = B = C, of matrices or vectors of one
            // size: Lean types a matrix by its size, so an equation across
            // two has no reading there.
            (EQUALITY | EQUAL_CHAIN, _) => {
                let mut shapes = Vec::with_capacity(parts.len());
                for part in parts {
                    shapes.push(self.of(part, r, at)?);
                }
                for pair in shapes.windows(2) {
                    if let [Some(left), Some(right)] = pair {
                        if !left.same_size(right, r) {
                            return Err(misfit(format!(
                                "{} equates {} and {}; two matrices or vectors are equal only at one size",
                                shown(node),
                                left.described(g),
                                right.described(g)
                            )));
                        }
                    }
                }
                return Ok(None);
            }
            // A ∈ the n × m matrices over ℝ, of a term of that size.
            (MEMBERSHIP, [term, set]) => {
                let own = self.of(term, r, at)?;
                self.of(set, r, at)?;
                if let (Some(own), Some(held)) = (own, Shape::held_by(set)) {
                    if !own.same_size(&held, r) {
                        return Err(misfit(format!(
                            "{} says {} is one of {}",
                            shown(node),
                            own.described(g),
                            shown(set)
                        )));
                    }
                }
                return Ok(None);
            }
            _ => {
                for part in parts {
                    self.of(part, r, at)?;
                }
                return Ok(None);
            }
        }))
    }

    /// What the entries of the matrix or vector `node` are, by the rule
    /// of its notation; None for a term that is no matrix or vector. That
    /// its parts' sizes fit is `of`'s to check.
    pub fn entries_of(&self, node: &Node) -> Option<Entries> {
        if node.is_name() {
            return self.letters.get(node.text().as_str()).map(Shape::entries);
        }
        match (node.notation(), node.children()) {
            (IDENTITY_MATRIX | ZERO_MATRIX, _) => Some(Entries::Real),
            (
                MATRIX_PRODUCT | MATRIX_TIMES_VECTOR | MATRIX_SUM | MATRIX_DIFFERENCE,
                [a, b],
            )
            | (COLUMN_REPLACED, [a, _, b]) => {
                Some(wider(self.entries_of(a)?, self.entries_of(b)?))
            }
            (SCALAR_TIMES_MATRIX, [c, a]) => {
                Some(wider(self.scalar_entries(c), self.entries_of(a)?))
            }
            (MATRIX_POWER | ADJUGATE | MINOR | TRANSPOSE | MATRIX_INVERSE, [a, ..]) => {
                self.entries_of(a)
            }
            (MATRIX_SIGMA, [_, _, _, term]) => self.entries_of(term),
            (APPLICATION, [f, _]) if f.is_name() => {
                self.values.get(f.text().as_str()).map(Shape::entries)
            }
            _ => None,
        }
    }

    /// Real where the number `c` is built by `+`, `−`, `·`, `/` and whole
    /// powers from
    /// numerals, the letters a `let` puts in ℝ or within it
    /// (`real_numbers`), the values of the functions a `let` types into
    /// them (`real_functions`), and the entries, determinants and traces of
    /// real matrices, or chosen by cases between two such numbers;
    /// complex otherwise, which a real number is as well.
    pub fn scalar_entries(&self, c: &Node) -> Entries {
        let real = match (c.notation(), c.children()) {
            (NUMERAL, _) => true,
            _ if c.is_name() => self.real_numbers.contains(c.text().as_str()),
            (APPLICATION, [f, _]) if f.is_name() => {
                self.real_functions.contains(f.text().as_str())
            }
            (ADDITIVE | MULTIPLICATIVE | UNARY_MINUS, parts) => parts
                .iter()
                .all(|p| self.scalar_entries(p) == Entries::Real),
            (POWER, [base, _]) => self.scalar_entries(base) == Entries::Real,
            (BY_CASES, [first, _, otherwise]) => [first, otherwise]
                .iter()
                .all(|p| self.scalar_entries(p) == Entries::Real),
            (MATRIX_ENTRY | VECTOR_ENTRY | DETERMINANT | TRACE, [m, ..]) => {
                self.entries_of(m) == Some(Entries::Real)
            }
            _ => false,
        };
        match real {
            true => Entries::Real,
            false => Entries::Complex,
        }
    }

    /// Whether `shape` is a square matrix, as `node` asks of it.
    fn square(
        &self,
        shape: &Shape,
        node: &Node,
        r: ShapeReading,
        at: WrittenAt,
    ) -> Checked<()> {
        let g = r.g;
        match shape.columns() {
            Some(columns) if r.same_number(columns, shape.rows()) => Ok(()),
            _ => Err(Problem::new(
                at.path,
                at.line,
                format!(
                    "{} takes a square matrix, and this one is {} × {}",
                    g.print(node),
                    g.print(shape.rows()),
                    shape
                        .columns()
                        .map_or_else(|| "1".to_string(), |c| g.print(c))
                ),
            )),
        }
    }
}

/// Every matrix and vector term on the page has parts that fit: each
/// hypothesis, the conclusion, each step's claim and each requires line.
/// A theorem with no matrix letter is checked too: the identity, the zero
/// matrix and a function's matrix values have sizes of their own.
pub fn check_shapes(report: &mut Report, thm: &Theorem, known: &Known) {
    report.problems.extend(walked(thm, known).problems);
}

/// The sizes the page writes apart that the checker took as one
/// (`CheckedTheorem::equal_by_algebra`).
pub fn sizes_met(thm: &Theorem, known: &Known) -> Vec<EqualByAlgebra> {
    walked(thm, known).met
}

/// What reading the shape of every term on the page finds.
struct Walked {
    /// The terms whose parts do not fit.
    problems: Vec<Problem>,
    /// The sizes written apart found one (`ShapeReading::same_number`).
    met: Vec<EqualByAlgebra>,
}

/// The shape of every term on the page read (`check_shapes`).
fn walked(thm: &Theorem, known: &Known) -> Walked {
    let met = RefCell::new(Vec::new());
    let mut problems = Vec::new();
    let r = ShapeReading {
        met: Some(&met),
        ..known.shape_reading()
    };
    let shapes = known.shapes();
    let mut written: Vec<Written> = thm
        .hypotheses
        .iter()
        .filter(|h| h.kind != Intro::Let)
        .map(|h| h.body(&thm.path))
        .collect();
    written.push(thm.stated());
    for s in &thm.steps {
        written.push(s.claim.clone());
        written.extend(s.requires.iter().map(|r| r.fact.clone()));
    }
    for w in &written {
        let at = WrittenAt {
            path: &thm.path,
            line: w.line(),
        };
        for sentence in w.sentences() {
            let Ok(node) = known.parse(&sentence) else {
                continue; // `check_formulas` says it does not read
            };
            if let Err(problem) = shapes.of(&node, r, at) {
                problems.push(problem);
            }
        }
    }
    for d in &thm.defines {
        let at = WrittenAt {
            path: &thm.path,
            line: d.line,
        };
        let label = [d.label.clone()];
        for (_, defined) in cited_defines(thm, known.env, &known.sorts, &label) {
            let term = match defined {
                Defined::Term(term) => term,
                Defined::Rule(rule) => rule.body,
            };
            if let Err(problem) = shapes.of(&term, r, at) {
                problems.push(problem);
            }
        }
    }
    Walked {
        problems,
        met: met.into_inner(),
    }
}
