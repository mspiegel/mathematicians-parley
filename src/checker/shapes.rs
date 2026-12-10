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
//! Two sizes are one where they are written alike: n and n, 3 and 3. The
//! checker records each letter's shape (`CheckedTheorem::shapes`), and a
//! backend that builds a product at its sizes asks the same rules.

use std::sync::LazyLock;

use indexmap::IndexMap;

use crate::corpus::{Intro, Theorem};
use crate::formula::page::Written;
use crate::formula::{Grammar, Node, Sorts};
use crate::matching::Defined;
use crate::notations::{
    COLUMN_REPLACED, COMPLEX_MATRICES, COMPLEX_VECTORS, DETERMINANT, IDENTITY_MATRIX,
    MATRIX_PRODUCT, MATRIX_TIMES_VECTOR, MEMBERSHIP, REAL_MATRICES, REAL_VECTORS,
};
use crate::outcome::{Checked, Problem};
use crate::sorts::introduction::{Entries, Form, Introduction};
use crate::sorts::{cited_defines, Env};

use super::library::Known;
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
    pub fn of_theorem(thm: &Theorem, env: Env, sorts: &Sorts) -> Shapes {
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
                    .map(|o| Written::new(&o.text, &thm.path, o.line))
            }));
        for body in lets {
            out.read_let(&Introduction::read(body), env.g, sorts);
        }
        for d in &thm.defines {
            let at = WrittenAt {
                path: &thm.path,
                line: d.line,
            };
            let label = [d.label.clone()];
            for (name, defined) in cited_defines(thm, env, sorts, &label) {
                let Defined::Term(term) = defined else {
                    continue;
                };
                // A define whose parts do not fit is reported where its
                // term is checked (`check_shapes`).
                if let Ok(Some(shape)) = out.of(&term, env.g, at) {
                    out.letters.insert(name, shape);
                }
            }
        }
        out
    }

    /// The shape a `let` line gives its letter, where it is a matrix or a
    /// vector. A line that does not read is `check_formulas`'s to report.
    pub fn read_let(&mut self, introduced: &Introduction, g: &Grammar, sorts: &Sorts) {
        let (Form::Matrix { name, .. } | Form::Vector { name, .. }) = &introduced.form
        else {
            return;
        };
        let Ok(said) = introduced.asserted(g, sorts) else {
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

    /// The shape of `node`, by the rule of its notation; None for a term
    /// that is no matrix or vector. A term whose parts do not fit is a
    /// defect, reported at `at`.
    pub fn of(
        &self,
        node: &Node,
        g: &Grammar,
        at: WrittenAt,
    ) -> Checked<Option<Shape>> {
        let misfit = |why: String| Problem::new(at.path, at.line, why);
        let shown = |n: &Node| g.print(n);
        if node.is_name() {
            return Ok(self.letters.get(node.text().as_str()).cloned());
        }
        let parts = node.children();
        Ok(Some(match (node.notation(), parts) {
            (MATRIX_PRODUCT, [a, b]) => {
                let (Some(left), Some(right)) =
                    (self.of(a, g, at)?, self.of(b, g, at)?)
                else {
                    return Ok(None);
                };
                let (Some(between), Some(columns)) = (left.columns(), right.columns())
                else {
                    return Ok(None);
                };
                if !between.spelt_alike(right.rows()) {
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
                    (self.of(a, g, at)?, self.of(x, g, at)?)
                else {
                    return Ok(None);
                };
                let Some(columns) = left.columns() else {
                    return Ok(None);
                };
                if !columns.spelt_alike(right.rows()) {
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
                if !rows.spelt_alike(columns) {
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
                    (self.of(a, g, at)?, self.of(b, g, at)?)
                else {
                    return Ok(None);
                };
                self.square(&matrix, node, g, at)?;
                if !matrix.rows().spelt_alike(column.rows()) {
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
            (DETERMINANT, [a]) => {
                if let Some(matrix) = self.of(a, g, at)? {
                    self.square(&matrix, node, g, at)?;
                }
                return Ok(None);
            }
            _ => {
                for part in parts {
                    self.of(part, g, at)?;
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
            (IDENTITY_MATRIX, _) => Some(Entries::Real),
            (MATRIX_PRODUCT | MATRIX_TIMES_VECTOR, [a, b])
            | (COLUMN_REPLACED, [a, _, b]) => {
                Some(wider(self.entries_of(a)?, self.entries_of(b)?))
            }
            _ => None,
        }
    }

    /// Whether `shape` is a square matrix, as `node` asks of it.
    fn square(
        &self,
        shape: &Shape,
        node: &Node,
        g: &Grammar,
        at: WrittenAt,
    ) -> Checked<()> {
        match shape.columns() {
            Some(columns) if columns.spelt_alike(shape.rows()) => Ok(()),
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
pub fn check_shapes(report: &mut Report, thm: &Theorem, known: &Known) {
    let shapes = known.shapes();
    if shapes.letters.is_empty() {
        return;
    }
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
            if let Err(problem) = shapes.of(&node, known.env.g, at) {
                report.problems.push(problem);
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
            if let Err(problem) = shapes.of(&term, known.env.g, at) {
                report.problems.push(problem);
            }
        }
    }
}
