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

use super::conditions::{Ask, Conditions};
use super::equal_by_algebra;
use crate::citing::{self, Introduced};
use crate::corpus::{Intro, Record, Theorem};
use crate::formula::notation_id::NotationId;
use crate::formula::page::Written;
use crate::formula::symbol::Symbol;
use crate::formula::Side;
use crate::formula::{Grammar, Node, Sort, Sorts};
use crate::matching::{self, free_names, substitute_apart_by, Binding, Defined};
use crate::methods::terms::Targets;
use crate::notations::{
    ADDITIVE, ADJUGATE, AND, APPLICATION, AT_LEAST, BY_CASES, COLUMN_REPLACED,
    COMPLEX_MATRICES, COMPLEX_VECTORS, CONDITIONAL, DETERMINANT, DOT_PRODUCT, EQUALITY,
    EQUAL_CHAIN, FOR_ALL, FUNCTIONS_FROM, FUNCTION_TYPE, IDENTITY_MATRIX, IMPLICATION,
    INTEGER_RANGE, MATRIX_DIFFERENCE, MATRIX_ENTRY, MATRIX_INVERSE, MATRIX_NEGATION,
    MATRIX_OVER_NUMBER, MATRIX_POWER, MATRIX_PRODUCT, MATRIX_SIGMA, MATRIX_SUM,
    MEMBERSHIP, MINOR, MINUS, MULTIPLICATIVE, NATURALS, NUMBER_SYSTEMS, NUMERAL,
    ONE_BY_ONE_PRODUCT, PLUS, POWER, REAL_MATRICES, REAL_VECTORS, SCALAR_TIMES_MATRIX,
    THERE_IS, TIMES, TRACE, TRANSPOSE, UNARY_MINUS, VECTOR_ENTRY, ZERO_MATRIX,
    ZERO_VECTOR,
};
use crate::outcome::{Checked, Problem};
use crate::rules::System;
use crate::sorts::introduction::{Entries, Form, Introduction};
use crate::sorts::{cited_defines, Env};
use crate::targets::{shape_part, ShapeWord};

use super::library::Known;
use super::record::EqualByAlgebra;
use super::Report;

/// The notations of a square matrix of a written size, `the n × n identity
/// matrix`, whose two sizes `Shapes::of` holds alike: a target building one
/// takes its size from the first and leaves the second out.
pub const SQUARE: &[&str] = &["identity-matrix"];

/// A matrix's shape: its numbers of rows and of columns, and what its
/// entries are. A vector is a matrix of one column (`SYNTAX.md`), its
/// columns the numeral 1.
#[derive(Clone, Debug)]
pub struct Shape {
    pub rows: Node,
    pub columns: Node,
    pub entries: Entries,
}

impl Shape {
    /// A vector of `length` numbers: `length` rows and one column.
    pub fn vector(length: Node, entries: Entries) -> Shape {
        Shape {
            rows: length,
            columns: Node::numeral("1"),
            entries,
        }
    }

    /// The shape the set `set` holds things of, `the n × m matrices over
    /// ℝ` or `the vectors of n real numbers`; None for a set of anything
    /// else.
    pub fn held_by(set: &Node) -> Option<Shape> {
        let entries = match set.notation() {
            REAL_MATRICES | REAL_VECTORS => Entries::Real,
            COMPLEX_MATRICES | COMPLEX_VECTORS => Entries::Complex,
            _ => return None,
        };
        match set.children() {
            [rows, columns] => Some(Shape {
                rows: rows.clone(),
                columns: columns.clone(),
                entries,
            }),
            [length] => Some(Shape::vector(length.clone(), entries)),
            _ => None,
        }
    }

    /// What the entries are.
    pub fn entries(&self) -> Entries {
        self.entries
    }

    /// The number of rows, a vector's length.
    pub fn rows(&self) -> &Node {
        &self.rows
    }

    /// The number of columns, 1 for a vector.
    pub fn columns(&self) -> &Node {
        &self.columns
    }

    /// Whether it is a vector: one column, written as the numeral 1.
    pub fn is_vector(&self) -> bool {
        Side::of_size(&self.columns) == Side::One
    }

    /// The shape with what its entries are widened by `other`'s.
    fn widened(self, other: Entries) -> Shape {
        Shape {
            entries: wider(self.entries, other),
            ..self
        }
    }

    /// Whether `other` is of this size: as many rows and as many columns
    /// (`ShapeReading::same_number`). What the entries are does not count.
    pub fn same_size(&self, other: &Shape, r: ShapeReading) -> bool {
        r.same_number(&self.rows, &other.rows)
            && r.same_number(&self.columns, &other.columns)
    }

    /// The size as a reader says it: `a n × m matrix`, `a vector of n
    /// numbers`, with the article the size messages use.
    fn described(&self, g: &Grammar) -> String {
        match self.is_vector() {
            true => format!("a vector of {} numbers", g.print(&self.rows)),
            false => format!(
                "a {} × {} matrix",
                g.print(&self.rows),
                g.print(&self.columns)
            ),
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
    /// Bound over ℕ or a set within it, `for all n ∈ ℕ`: a size.
    natural: BTreeSet<String>,
}

impl BoundLetters {
    fn read(&mut self, node: &Node, letters: &Introduced) {
        if let (FOR_ALL | THERE_IS, [x, set, _]) = (node.notation(), node.children()) {
            if x.is_name() {
                if citing::set_system(set, letters).is_some_and(|s| s.within(System::N))
                {
                    self.natural.insert(x.text().to_string());
                }
                let into = match real_set(set, letters) {
                    true => &mut self.real,
                    false => &mut self.wider,
                };
                into.insert(x.text().to_string());
            }
        }
        for child in node.children() {
            self.read(child, letters);
        }
    }
}

/// Whether a set a `let` line puts a number letter in holds only real
/// numbers: ℝ or a system within it, a range of integers, or a listed set
/// of real numbers, `letters` those in scope.
fn real_set(set: &Node, letters: &Introduced) -> bool {
    match set.notation() {
        NUMBER_SYSTEMS => {
            System::of_sign(&set.text()).is_some_and(|s| s.within(System::R))
        }
        INTEGER_RANGE => true,
        _ => citing::listed_system(set, letters).is_some_and(|s| s.within(System::R)),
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

/// Whether a size is written as the numeral 0.
fn is_zero(size: &Node) -> bool {
    size.notation() == NUMERAL && size.text() == "0"
}

/// Why `set`, a set of matrices or vectors with a size written 0, or a
/// matrix or a vector so sized, is none: a matrix has a row and a column,
/// and a vector an entry.
fn no_size_zero(set: &Node, g: &Grammar) -> String {
    match set.notation() {
        REAL_VECTORS | COMPLEX_VECTORS | ZERO_VECTOR => format!(
            "{} has a length of 0; a vector has at least one entry",
            g.print(set)
        ),
        _ => format!(
            "{} has a size of 0; a matrix has at least one row and one column",
            g.print(set)
        ),
    }
}

/// The notations that write a size: a set of matrices or vectors, the
/// identity, the zero matrix and the zero vector.
const SIZED: &[NotationId] = &[
    REAL_MATRICES,
    COMPLEX_MATRICES,
    REAL_VECTORS,
    COMPLEX_VECTORS,
    IDENTITY_MATRIX,
    ZERO_MATRIX,
    ZERO_VECTOR,
];

/// The letter a sentence `n ∈ ℕ` puts in ℕ or a set within it, as `i ∈
/// {1, …, n}` puts i, `letters` those in scope; None for any other
/// sentence.
fn natural_letter(said: &Node, letters: &Introduced) -> Option<String> {
    let (letter, system) = citing::introduction(said, letters)?;
    system.within(System::N).then_some(letter)
}

/// Why `node`, said by a `let` line, writes a size that is not one, a size
/// being in ℕ (`SYNTAX.md`, a matrix is declared with its size): a letter
/// no `let` line or binder puts in ℕ, as `let n ∈ ℕ₀` does not, or a term
/// not built from such letters and numerals by + and ·, as n − 1 is not,
/// which nothing above the line can show. None where every size is one. A
/// numeral 0 is `no_size_zero`'s. A size any other line writes is the
/// condition of the operation writing it, `_1 ∈ ℕ` of a set of matrices
/// and n ≥ 2 of a minor's n − 1 (`formulas::check_conditions`).
fn size_problem(
    node: &Node,
    naturals: &BTreeSet<String>,
    g: &Grammar,
) -> Option<String> {
    node.walk().into_iter().find_map(|sized| {
        if !SIZED.contains(&sized.notation()) {
            return None;
        }
        sized.children().iter().find_map(|size| {
            let why = if size.is_name() && !naturals.contains(size.text().as_str()) {
                format!(
                    "{} has a size of {}, and no `let` line puts {} in ℕ; a size is at least 1, so its letter is introduced with `let {} ∈ ℕ`",
                    g.print(&sized),
                    g.print(size),
                    g.print(size),
                    g.print(size)
                )
            } else if !natural_term(size, naturals) {
                format!(
                    "{} has a size of {}, and a `let` line's sizes are letters in ℕ and numerals, or built from them by + and ·: a size is at least 1",
                    g.print(&sized),
                    g.print(size)
                )
            } else {
                return None;
            };
            Some(why)
        })
    })
}

/// Whether `size` is a numeral, a letter of `naturals`, or a sum or a
/// product of such terms: a member of ℕ by the membership rule, with no
/// line needed.
fn natural_term(size: &Node, naturals: &BTreeSet<String>) -> bool {
    if size.notation() == NUMERAL {
        return true;
    }
    if size.is_name() {
        return naturals.contains(size.text().as_str());
    }
    match (size.spelling(), size.children()) {
        (PLUS | TIMES, parts) => parts.iter().all(|p| natural_term(p, naturals)),
        _ => false,
    }
}

/// Why a `let` line declaring a 1 × 1 matrix or a vector of one number
/// declares a number, which is written as one; None for any other line.
fn declares_a_number(set: &Node, name: &str, g: &Grammar) -> Option<String> {
    let one = |n: &Node| Side::of_size(n) == Side::One;
    let system = match set.notation() {
        REAL_MATRICES | REAL_VECTORS => "ℝ",
        _ => "ℂ",
    };
    let what = match set.children() {
        [rows, columns] if one(rows) && one(columns) => "a 1 × 1 matrix",
        [length] if one(length) => "a vector of 1 number",
        _ => return None,
    };
    Some(format!(
        "{name} ∈ {} declares {what}, which is a number: write `let {name} ∈ {system}`",
        g.print(set)
    ))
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
    /// (`algebra::equal_by_algebra`), (n + 1) − 1 and n, 2·n and n + n,
    /// each read with its identity elements dropped as an `algebra` step
    /// reads its terms, so g(0 + 1) and g(1). The record notes the two as
    /// written.
    pub fn same_number(&self, a: &Node, b: &Node) -> bool {
        let bare = |n: &Node| matching::bare_by(n, &self.g.identities);
        let same = equal_by_algebra::equal(&bare(a), &bare(b), self.targets);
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
    /// The letters a `let` line puts in ℕ, or a binder takes over it: the
    /// letters a size may be, a size being at least 1 (`size_problem`).
    pub naturals: BTreeSet<String>,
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
    /// (`Rule::map_of_two`).
    pub entrywise: BTreeSet<String>,
    /// What each letter of `letters` a `let` line gives a shape is said to
    /// be by it, `A ∈ the (n + 0) × n matrices over ℝ`: the fact a size
    /// read with an identity element dropped is handed back as
    /// (`matrix_membership::shapes_used`).
    pub said: IndexMap<String, Node>,
    /// The letters whose shape is read as its `let` line writes it, with no
    /// identity element dropped: empty but where a membership asks whether
    /// it holds without a letter's drop (`matrix_membership::shapes_used`).
    pub as_written: BTreeSet<String>,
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
                                Shape {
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

    /// The letters read so far as real numbers, each in ℕ where it is a
    /// size and in ℝ otherwise.
    fn number_letters(&self) -> Introduced {
        let reals = self.real_numbers.iter().map(|x| (x.clone(), System::R));
        let naturals = self.naturals.iter().map(|x| (x.clone(), System::N));
        reals.chain(naturals).collect()
    }

    /// The letters bound by `for all t ∈ ℝ` or `there is t ∈ ℝ` in `trees`,
    /// put among the real numbers, as a `let` line's are: within its binder
    /// the letter is a real number. A letter a binder elsewhere takes over
    /// a wider set is left out, a letter being one name across a theorem.
    pub fn read_bound_letters(&mut self, trees: &[Node]) {
        let letters = self.number_letters();
        let mut bound = BoundLetters::default();
        for tree in trees {
            bound.read(tree, &letters);
        }
        self.real_numbers
            .extend(bound.real.difference(&bound.wider).cloned());
        self.naturals.extend(bound.natural);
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
                let letters = self.number_letters();
                if let Some(letter) = natural_letter(node, &letters) {
                    self.naturals.insert(letter);
                }
                match (node.notation(), node.children()) {
                    (MEMBERSHIP, [x, set])
                        if x.is_name() && real_set(set, &letters) =>
                    {
                        self.real_numbers.insert(x.text().to_string());
                    }
                    (FUNCTION_TYPE, [f, _, into])
                        if f.is_name() && real_set(into, &letters) =>
                    {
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
                    self.said.insert(name.clone(), node.clone());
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
            // A·B, A·x, xᵀ·A and u·uᵀ, and xᵀ·y, which is 1 × 1 and so the
            // number in it.
            (MATRIX_PRODUCT | ONE_BY_ONE_PRODUCT, [a, b]) => {
                let (Some(left), Some(right)) =
                    (self.of(a, r, at)?, self.of(b, r, at)?)
                else {
                    return Ok(None);
                };
                let between = left.columns();
                if !r.same_number(between, right.rows()) {
                    let why = match (left.is_vector(), right.is_vector()) {
                        (false, true) => format!(
                            "{} multiplies a matrix of {} columns by a vector of {} numbers; the vector needs as many numbers as the matrix has columns",
                            shown(node),
                            shown(between),
                            shown(right.rows())
                        ),
                        _ => format!(
                            "{} multiplies a matrix of {} columns by one of {} rows; a product of matrices needs as many columns in the first as rows in the second",
                            shown(node),
                            shown(between),
                            shown(right.rows())
                        ),
                    };
                    return Err(misfit(why));
                }
                if node.notation() == ONE_BY_ONE_PRODUCT {
                    return Ok(None);
                }
                Shape {
                    rows: left.rows().clone(),
                    columns: right.columns().clone(),
                    entries: wider(left.entries(), right.entries()),
                }
            }
            // x·y, of two real vectors of one length: a number.
            (DOT_PRODUCT, [x, y]) => {
                let (Some(left), Some(right)) =
                    (self.of(x, r, at)?, self.of(y, r, at)?)
                else {
                    return Ok(None);
                };
                if !r.same_number(left.rows(), right.rows()) {
                    return Err(misfit(format!(
                        "{} takes the dot product of {} and {}; a dot product is of two vectors of one length",
                        shown(node),
                        left.described(g),
                        right.described(g)
                    )));
                }
                if wider(left.entries(), right.entries()) == Entries::Complex {
                    return Err(misfit(format!(
                        "{} takes the dot product of complex vectors; the dot product is of real vectors",
                        shown(node)
                    )));
                }
                return Ok(None);
            }
            (IDENTITY_MATRIX, [rows, columns]) => {
                if !r.same_number(rows, columns) {
                    return Err(misfit(format!(
                        "{} is not square; an identity matrix is n × n",
                        shown(node)
                    )));
                }
                Shape {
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
                matrix.widened(column.entries())
            }
            (DETERMINANT | TRACE, [a]) => {
                if let Some(matrix) = self.of(a, r, at)? {
                    self.square(&matrix, node, r, at)?;
                }
                return Ok(None);
            }
            // Aᵀ, of any size: its rows are A's columns.
            (TRANSPOSE, [a]) => match self.of(a, r, at)? {
                Some(Shape {
                    rows,
                    columns,
                    entries,
                }) => Shape {
                    rows: columns,
                    columns: rows,
                    entries,
                },
                None => return Ok(None),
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
                let Some(Shape {
                    rows,
                    columns,
                    entries,
                }) = self.of(a, r, at)?
                else {
                    return Ok(None);
                };
                Shape {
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
                if !left.same_size(&right, r) {
                    let why = match left.is_vector() && right.is_vector() {
                        true => format!(
                            "{} joins {} and {}; a sum or difference of vectors needs one length",
                            shown(node),
                            left.described(g),
                            right.described(g)
                        ),
                        false => format!(
                            "{} joins a {} × {} matrix and a {} × {} one; a sum or difference of matrices needs one size",
                            shown(node),
                            shown(left.rows()),
                            shown(left.columns()),
                            shown(right.rows()),
                            shown(right.columns())
                        ),
                    };
                    return Err(misfit(why));
                }
                let entries = right.entries();
                left.widened(entries)
            }
            // c·A and c·x, and x·c, which is read as c·x.
            (SCALAR_TIMES_MATRIX, [c, a]) => {
                self.of(c, r, at)?;
                let Some(shape) = self.of(a, r, at)? else {
                    return Ok(None);
                };
                shape.widened(self.scalar_entries(c))
            }
            // A/c and x/c, (1/c)·A. A number is all that divides one: the
            // sorts read no quotient by a matrix or a vector.
            (MATRIX_OVER_NUMBER, [a, c]) => {
                self.of(c, r, at)?;
                let Some(shape) = self.of(a, r, at)? else {
                    return Ok(None);
                };
                shape.widened(self.scalar_entries(c))
            }
            (MATRIX_NEGATION, [a]) => match self.of(a, r, at)? {
                Some(shape) => shape,
                None => return Ok(None),
            },
            (ZERO_VECTOR, [length]) => Shape::vector(length.clone(), Entries::Real),
            (MATRIX_POWER, [a, k]) => {
                self.of(k, r, at)?;
                let Some(matrix) = self.of(a, r, at)? else {
                    return Ok(None);
                };
                self.square(&matrix, node, r, at)?;
                matrix
            }
            (ZERO_MATRIX, [rows, columns]) => Shape {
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
                first_shape.widened(other_shape.entries())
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
            // The n × m matrices or the vectors of n numbers: a size is at
            // least 1.
            (
                REAL_MATRICES | COMPLEX_MATRICES | REAL_VECTORS | COMPLEX_VECTORS,
                sizes,
            ) => {
                if sizes.iter().any(is_zero) {
                    return Err(misfit(no_size_zero(node, g)));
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
            (IDENTITY_MATRIX | ZERO_MATRIX | ZERO_VECTOR, _) => Some(Entries::Real),
            (MATRIX_PRODUCT | MATRIX_SUM | MATRIX_DIFFERENCE, [a, b])
            | (COLUMN_REPLACED, [a, _, b]) => {
                Some(wider(self.entries_of(a)?, self.entries_of(b)?))
            }
            (SCALAR_TIMES_MATRIX, [c, a]) | (MATRIX_OVER_NUMBER, [a, c]) => {
                Some(wider(self.scalar_entries(c), self.entries_of(a)?))
            }
            (
                MATRIX_POWER | ADJUGATE | MINOR | TRANSPOSE | MATRIX_INVERSE
                | MATRIX_NEGATION,
                [a, ..],
            ) => self.entries_of(a),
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
            // xᵀ·y and x·y, a number of the entries of its two sides.
            (ONE_BY_ONE_PRODUCT | DOT_PRODUCT, [a, b]) => {
                self.entries_of(a) == Some(Entries::Real)
                    && self.entries_of(b) == Some(Entries::Real)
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
        if r.same_number(shape.columns(), shape.rows()) {
            return Ok(());
        }
        Err(Problem::new(
            at.path,
            at.line,
            format!(
                "{} takes a square matrix, and this one is {} × {}",
                g.print(node),
                g.print(shape.rows()),
                g.print(shape.columns())
            ),
        ))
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

/// What is wrong with a `let` line's sizes: a size of 0, one that is not in
/// ℕ (`size_problem`), and of a line declaring a matrix or a vector, a
/// 1 × 1 matrix or a vector of one number, which is a number. None for a
/// line with none of these, or one that does not read, which
/// `check_formulas` reports.
fn let_problem(introduced: &Introduction, known: &Known) -> Option<Problem> {
    let said = introduced.asserted(known.env.g, &known.sorts).ok()?;
    let line = introduced.body.line();
    let path = introduced.body.path();
    let naturals = &known.shapes().naturals;
    let missized = said.iter().find_map(|node| {
        let zero = node.walk().into_iter().find(|n| {
            SIZED.contains(&n.notation()) && n.children().iter().any(is_zero)
        });
        match zero {
            Some(set) => Some(no_size_zero(&set, known.env.g)),
            None => size_problem(node, naturals, known.env.g),
        }
    });
    if let Some(why) = missized {
        return Some(Problem::new(path, line, why));
    }
    let (Form::Matrix { name, .. } | Form::Vector { name, .. }) = &introduced.form
    else {
        return None;
    };
    said.iter().find_map(|node| {
        let (MEMBERSHIP, [_, set]) = (node.notation(), node.children()) else {
            return None;
        };
        let why = declares_a_number(set, name, known.env.g)?;
        Some(Problem::new(path, line, why))
    })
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
    for body in lets {
        if let Some(problem) = let_problem(&Introduction::read(body), known) {
            problems.push(problem);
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

/// Each size a library item's statement writes is one, as a page's line
/// must show (`DATABASE.md`, condition): the parts of an operation's
/// condition that ask a size, `_1 ∈ ℕ` of a set of matrices and `@rows1 ≥
/// 2` of a minor, are asked of the record's `assume` and `then` lines. A
/// size that is a letter a `let` line or a binder puts in ℕ, a numeral
/// other than 0, or built from those by + and ·, is in ℕ by the membership
/// rule; anything else is shown by an `assume` line of the record or an
/// "if" the line opens that says it, as adj's `if n ≥ 2 then`.
pub fn check_record_sizes(
    report: &mut Report,
    records: &[Record],
    env: Env,
    record_sorts: &IndexMap<usize, Sorts>,
    targets: &Targets,
    table: &Conditions,
) {
    for (i, r) in records.iter().enumerate() {
        if !r.kind.is_item() {
            continue;
        }
        let sorts = &record_sorts[&i];
        let mut shapes = Shapes::default();
        for h in r.hypotheses.iter().filter(|h| h.kind == Intro::Let) {
            shapes.read_let(&Introduction::read(h.body(&r.path)), env.g, sorts);
        }
        let mut lines: Vec<Written> = r
            .hypotheses
            .iter()
            .filter(|h| h.kind == Intro::Assume)
            .map(|h| h.body(&r.path))
            .collect();
        lines.extend(r.conclusions.iter().cloned());
        let mut read: Vec<RecordLine> = Vec::new();
        for w in &lines {
            for sentence in w.sentences() {
                // A sentence that does not read is `check_statements`'s.
                if let Ok(node) = sentence.read(env.g, sorts) {
                    read.push(RecordLine {
                        node,
                        line: w.line(),
                    });
                }
            }
        }
        let trees: Vec<Node> = read.iter().map(|l| l.node.clone()).collect();
        shapes.read_bound_letters(&trees);
        let mut assumed: Vec<Node> = Vec::new();
        for h in r.hypotheses.iter().filter(|h| h.kind == Intro::Assume) {
            let body = h.body(&r.path);
            for sentence in body.sentences() {
                if let Ok(node) = sentence.read(env.g, sorts) {
                    assumed.extend(conjuncts(&node));
                }
            }
        }
        for said in &read {
            let asker = SizesAsked {
                shapes: &shapes,
                reading: ShapeReading {
                    g: env.g,
                    targets,
                    met: None,
                },
                at: WrittenAt {
                    path: &r.path,
                    line: said.line,
                },
                table,
            };
            let mut facts = assumed.clone();
            let mut unshown = Vec::new();
            asker.walk(&said.node, &mut facts, &mut unshown);
            for u in unshown {
                report.say(
                    &r.path,
                    said.line,
                    format!(
                        "{} {}: it writes {}, which asks {}, and no `assume` line of the record or \"if\" of the line says so",
                        r.header(),
                        r.name,
                        env.g.print(&u.applied),
                        u.asks
                    ),
                );
            }
        }
    }
}

/// A sentence of a record's statement, read, and the line it is on.
struct RecordLine {
    node: Node,
    line: usize,
}

/// A size a record's statement writes and does not show is one
/// (`check_record_sizes`): the operation writing it, and what its
/// condition asks there, printed.
struct SizeUnshown {
    applied: Node,
    asks: String,
}

/// What asks the sizes of one line of a record's statement: the shapes its
/// `let` lines give, read at the line, and the conditions of the
/// operations.
struct SizesAsked<'a> {
    shapes: &'a Shapes,
    reading: ShapeReading<'a>,
    at: WrittenAt<'a>,
    table: &'a Conditions,
}

impl SizesAsked<'_> {
    /// Each size `node` writes that neither `facts` nor the sizes
    /// themselves show, into `out`. An "if" puts what it says among the
    /// facts of what it opens.
    fn walk(&self, node: &Node, facts: &mut Vec<Node>, out: &mut Vec<SizeUnshown>) {
        if let (IMPLICATION | CONDITIONAL, [given, then]) =
            (node.notation(), node.children())
        {
            self.walk(given, facts, out);
            let before = facts.len();
            facts.extend(conjuncts(given));
            self.walk(then, facts, out);
            facts.truncate(before);
            return;
        }
        if let Some(condition) = self.table.operations.get(&node.spelling()) {
            if let Some(put) = self.put(node, &condition.formula) {
                let holes = node.children();
                let binders = self.reading.g.binders();
                let once = condition
                    .parts_once(|formula| substitute_apart_by(formula, &put, &binders));
                let asks: Vec<String> = once
                    .iter()
                    .flat_map(|part| self.unshown(part.ask, holes, &put, facts))
                    .collect();
                if !asks.is_empty() {
                    out.push(SizeUnshown {
                        applied: node.clone(),
                        asks: asks.join(" and "),
                    });
                }
            }
        }
        for child in node.children() {
            self.walk(child, facts, out);
        }
    }

    /// What the names of a condition stand for at `node`: each hole its
    /// part, and each size its shape names, `@rows1` the rows of the first
    /// hole. None where a part named by its shape has none.
    fn put(&self, node: &Node, formula: &Node) -> Option<Binding> {
        let g = self.reading.g;
        let mut put = Binding::new();
        for (i, hole) in node.children().iter().enumerate() {
            put.insert(Symbol::of(&format!("_{}", i + 1)), hole.clone());
        }
        for name in free_names(formula, &g.binders()) {
            let Some(part) = shape_part(&name) else {
                continue;
            };
            let term = node.children().get(part.hole.checked_sub(1)?)?;
            let Ok(Some(shape)) = self.shapes.of(term, self.reading, self.at) else {
                return None;
            };
            let size = match part.word {
                ShapeWord::Rows => shape.rows(),
                ShapeWord::Columns => shape.columns(),
                ShapeWord::Ring | ShapeWord::Set => return None,
            };
            put.insert(Symbol::of(&name), size.clone());
        }
        Some(put)
    }

    /// The parts of `ask` that ask a size and are not shown, printed; the
    /// other parts are no size's, and asked of a page's lines alone.
    fn unshown(
        &self,
        ask: &Ask,
        holes: &[Node],
        put: &Binding,
        facts: &[Node],
    ) -> Vec<String> {
        let g = self.reading.g;
        match ask {
            Ask::Both(one, other) => {
                let mut out = self.unshown(one, holes, put, facts);
                out.extend(self.unshown(other, holes, put, facts));
                out
            }
            Ask::Either(one, other) => {
                let first = self.unshown(one, holes, put, facts);
                if first.is_empty() {
                    return first;
                }
                let second = self.unshown(other, holes, put, facts);
                match second.is_empty() {
                    true => second,
                    false => first,
                }
            }
            Ask::AtLeastOf(formula) => {
                let fact = substitute_apart_by(formula, put, &g.binders());
                match numerals_at_least(&fact) || said_among(&fact, facts) {
                    true => Vec::new(),
                    false => vec![g.print(&fact)],
                }
            }
            Ask::Natural(k) => {
                let Some(size) = holes.get(*k) else {
                    return Vec::new();
                };
                let natural =
                    !is_zero(size) && natural_term(size, &self.shapes.naturals);
                match natural || facts.iter().any(|f| says_natural(f, size)) {
                    true => Vec::new(),
                    false => vec![format!("{} ∈ ℕ", g.print(size))],
                }
            }
            _ => Vec::new(),
        }
    }
}

/// The parts of a sentence joined by "and", each once; the sentence itself
/// where it joins none.
fn conjuncts(node: &Node) -> Vec<Node> {
    match (node.spelling(), node.children()) {
        (AND, [one, other]) => {
            let mut out = conjuncts(one);
            out.extend(conjuncts(other));
            out
        }
        _ => vec![node.clone()],
    }
}

/// Whether `fact` is among `facts`, as written.
fn said_among(fact: &Node, facts: &[Node]) -> bool {
    let wanted = fact.by_shape();
    facts.iter().any(|f| f.by_shape() == wanted)
}

/// Whether `fact` says `size ∈ ℕ`.
fn says_natural(fact: &Node, size: &Node) -> bool {
    match (fact.notation(), fact.children()) {
        (MEMBERSHIP, [x, set]) => {
            set.spelling() == NATURALS && x.by_shape() == size.by_shape()
        }
        _ => false,
    }
}

/// Whether `fact` is `a ≥ b` of two numerals, a at least b.
fn numerals_at_least(fact: &Node) -> bool {
    let (AT_LEAST, [a, b]) = (fact.spelling(), fact.children()) else {
        return false;
    };
    let value = |n: &Node| match n.notation() {
        NUMERAL => n.text().as_str().parse::<u64>().ok(),
        _ => None,
    };
    matches!((value(a), value(b)), (Some(a), Some(b)) if a >= b)
}
