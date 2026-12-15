//! Whether an `algebra` step between matrices holds (`METHODS.md`,
//! Matrices). Each side reads as a sum of terms, each a number times a
//! product of matrix atoms in the order written; the numbers commute with
//! everything and the matrix atoms with nothing. The claim holds where its
//! difference is the cited equations' differences each times a number, one
//! of them perhaps also multiplied by a term on the left or on the right.

use std::iter;

use indexmap::IndexMap;
use num_traits::Zero;

use crate::formula::Node;
use crate::matching::{self, Context};
use crate::notations::{
    EQUALITY, EQUALS, IDENTITY_MATRIX, LOGICAL_NOT, MATRIX_DIFFERENCE, MATRIX_POWER,
    MATRIX_PRODUCT, MATRIX_SUM, NUMERAL, SCALAR_TIMES_MATRIX, ZERO_MATRIX,
};
use crate::outcome::Route;
use crate::term::{FloatLabels, Rpn};

use super::algebra::{Made, Verdict};
use super::field::{self, Monomial, Poly, Q};
use super::terms::{term_of_node, Targets};

/// Matrix atoms multiplied in the order written; the empty word is the
/// identity, of whatever size its place needs.
pub type Word = Vec<Rpn>;

/// One term's atoms: the matrix atoms in order, and the number atoms, which
/// commute with everything.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Key {
    pub word: Word,
    pub numbers: Monomial,
}

/// A sum of terms, each a rational number times a `Key`.
#[derive(Clone, Debug, Default)]
pub struct Words {
    pub terms: IndexMap<Key, Q>,
}

impl PartialEq for Words {
    fn eq(&self, other: &Words) -> bool {
        self.terms.len() == other.terms.len()
            && self
                .terms
                .iter()
                .all(|(k, v)| other.terms.get(k) == Some(v))
    }
}

impl Words {
    fn new(terms: IndexMap<Key, Q>) -> Words {
        Words {
            terms: terms.into_iter().filter(|(_, v)| !v.is_zero()).collect(),
        }
    }

    pub fn zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// A polynomial in the numbers, standing where a matrix stands: times
    /// the identity.
    pub fn number(p: &Poly) -> Words {
        Words::new(
            p.terms
                .iter()
                .map(|(m, v)| {
                    let key = Key {
                        word: Vec::new(),
                        numbers: m.clone(),
                    };
                    (key, v.clone())
                })
                .collect(),
        )
    }

    fn atom(said: Rpn) -> Words {
        let mut terms = IndexMap::new();
        let key = Key {
            word: vec![said],
            numbers: Vec::new(),
        };
        terms.insert(key, field::q(1));
        Words { terms }
    }

    pub fn plus(&self, other: &Words) -> Words {
        let mut out = self.terms.clone();
        for (key, weight) in &other.terms {
            *out.entry(key.clone()).or_insert_with(Q::zero) += weight;
        }
        Words::new(out)
    }

    pub fn scaled(&self, by: &Q) -> Words {
        Words::new(
            self.terms
                .iter()
                .map(|(k, v)| (k.clone(), v * by))
                .collect(),
        )
    }

    pub fn minus(&self, other: &Words) -> Words {
        self.plus(&other.scaled(&field::q(-1)))
    }

    /// The product, `self` on the left.
    pub fn times(&self, other: &Words) -> Words {
        let mut out: IndexMap<Key, Q> = IndexMap::new();
        for (left, a) in &self.terms {
            for (right, b) in &other.terms {
                let key = Key {
                    word: left.word.iter().chain(&right.word).cloned().collect(),
                    numbers: field::join(&left.numbers, &right.numbers),
                };
                *out.entry(key).or_insert_with(Q::zero) += a * b;
            }
        }
        Words::new(out)
    }

    /// The terms grouped by their word: each word with the polynomial in
    /// the numbers it is multiplied by, in the order first met.
    pub fn by_word(&self) -> IndexMap<Word, Poly> {
        let mut out: IndexMap<Word, IndexMap<Monomial, Q>> = IndexMap::new();
        for (key, weight) in &self.terms {
            out.entry(key.word.clone())
                .or_default()
                .insert(key.numbers.clone(), weight.clone());
        }
        out.into_iter().map(|(w, t)| (w, Poly::new(t))).collect()
    }
}

/// What a term reads as: a sum of products over a polynomial in the
/// numbers, which is not nought (`METHODS.md`, the hypotheses).
#[derive(Clone, Debug)]
pub struct Read {
    pub over: Words,
    pub under: Poly,
}

impl Read {
    fn whole(over: Words) -> Read {
        Read {
            over,
            under: field::one(),
        }
    }

    fn plus(&self, other: &Read) -> Read {
        if self.under == other.under {
            return Read {
                over: self.over.plus(&other.over),
                under: self.under.clone(),
            };
        }
        Read {
            over: self
                .over
                .times(&Words::number(&other.under))
                .plus(&other.over.times(&Words::number(&self.under))),
            under: self.under.times(&other.under),
        }
    }

    fn minus(&self, other: &Read) -> Read {
        self.plus(&Read {
            over: other.over.scaled(&field::q(-1)),
            under: other.under.clone(),
        })
    }

    fn times(&self, other: &Read) -> Read {
        Read {
            over: self.over.times(&other.over),
            under: self.under.times(&other.under),
        }
    }

    /// The difference of an equation's sides, its denominator cleared: nought
    /// exactly where the equation holds, the denominator not being nought.
    fn equation(left: &Read, right: &Read) -> Words {
        let difference = left.minus(right);
        match difference.under.constant_value() {
            Some(c) if !c.is_zero() => difference.over.scaled(&(field::q(1) / c)),
            _ => difference.over,
        }
    }
}

/// Which side of a cited equation a matrix multiplies it on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    Left,
    Right,
}

/// One cited equation a claim is made of (`Made::Matrices`): its place
/// among the facts cited, what multiplies it, and on which side. A
/// multiplier with no matrix in it is a number, and its side says nothing.
#[derive(Clone, Debug)]
pub struct MatrixTaken {
    pub line: usize,
    pub multiplier: Words,
    pub side: Side,
}

/// What reads a step's terms as matrices: the page's context, for the
/// identity elements dropped from an atom, and the targets terms are
/// built with.
pub struct Reader<'a> {
    pub ctx: &'a Context,
    pub targets: &'a Targets,
}

/// Each product past this many terms is not multiplied out.
const WORK: usize = field::WORK;

impl Reader<'_> {
    /// Whether `node` is a matrix, by the sort the reading gave it.
    fn matrix(node: &Node) -> bool {
        node.sort().name() == Some("matrix") && !Reader::vector(node)
    }

    /// Whether `node` is a vector, a matrix of one column, by its sort.
    fn vector(node: &Node) -> bool {
        node.sort().is_vector()
    }

    /// An atom's spelling, its identity elements dropped, as the numbers'
    /// atoms are read (`algebra_decided`).
    pub fn atom(&self, node: &Node) -> Rpn {
        let labels = FloatLabels::new(IndexMap::new());
        term_of_node(&matching::bare(node, self.ctx), self.targets).rpn(&labels)
    }

    /// A number, as `field` reads it, standing where a matrix may stand.
    fn number(&self, node: &Node) -> Read {
        let labels = FloatLabels::new(IndexMap::new());
        let term = term_of_node(&matching::bare(node, self.ctx), self.targets);
        let read = field::read(&term, &labels);
        Read {
            over: Words::number(&read.over),
            under: read.under,
        }
    }

    /// A side of an equation: a matrix by its notations, a number as
    /// `field` reads it.
    pub fn side(&self, node: &Node) -> Read {
        match Reader::matrix(node) {
            true => self.read(node),
            false => self.number(node),
        }
    }

    /// A matrix term by the notations it is built with, every other part an
    /// atom. `past_expanding` has found no power too large to multiply out.
    fn read(&self, node: &Node) -> Read {
        match (node.notation(), node.children()) {
            (MATRIX_SUM, [a, b]) => self.read(a).plus(&self.read(b)),
            (MATRIX_DIFFERENCE, [a, b]) => self.read(a).minus(&self.read(b)),
            (MATRIX_PRODUCT, [a, b]) => self.read(a).times(&self.read(b)),
            (SCALAR_TIMES_MATRIX, [c, a]) => self.number(c).times(&self.read(a)),
            (MATRIX_POWER, [a, k]) => match numeral_exponent(k) {
                Some(k) => {
                    let base = self.read(a);
                    let mut out = Read::whole(Words::number(&field::one()));
                    for _ in 0..k {
                        out = out.times(&base);
                    }
                    out
                }
                None => Read::whole(Words::atom(self.atom(node))),
            },
            (IDENTITY_MATRIX, _) => Read::whole(Words::number(&field::one())),
            (ZERO_MATRIX, _) => Read::whole(Words::default()),
            _ => Read::whole(Words::atom(self.atom(node))),
        }
    }

    /// The first power of a matrix in `node` that multiplying out would
    /// cost more than `WORK` terms; None where there is none.
    fn past_expanding(&self, node: &Node) -> Option<Node> {
        for part in node.walk() {
            let (MATRIX_POWER, [a, k]) = (part.notation(), part.children()) else {
                continue;
            };
            let Some(k) = numeral_exponent(k) else {
                continue;
            };
            if self.past_expanding(a).is_some() {
                continue;
            }
            let terms = self.read(a).over.terms.len().max(2);
            let cost = u32::try_from(k)
                .ok()
                .and_then(|k| terms.checked_pow(k))
                .and_then(|c| c.checked_mul(usize::try_from(k).ok()?));
            if cost.is_none_or(|c| c > WORK) {
                return Some(part);
            }
        }
        None
    }

    /// Whether the claim follows by `algebra` from the cited facts, where
    /// the claim relates matrices or vectors; declined for a claim of
    /// numbers, which `algebra::decide` reads.
    pub fn decide(&self, claimed: &Node, cited: &[Node]) -> Route<Verdict> {
        let related = |n: &Node| match (n.notation(), n.children()) {
            (EQUALITY, [l, r]) if n.spelling() == EQUALS => {
                Some([l.clone(), r.clone()])
            }
            _ => None,
        };
        if let (LOGICAL_NOT, [inner]) = (claimed.notation(), claimed.children()) {
            if let Some([l, _]) = related(inner) {
                if Reader::matrix(&l) {
                    return Route::Built(Verdict::MatricesApart);
                }
                if Reader::vector(&l) {
                    return Route::Built(Verdict::Vectors);
                }
            }
            return Route::no("a claim of numbers");
        }
        let Some([left, right]) = related(claimed) else {
            return Route::no("no equation");
        };
        if Reader::vector(&left) {
            return Route::Built(Verdict::Vectors);
        }
        if !Reader::matrix(&left) {
            return Route::no("a claim of numbers");
        }
        for said in iter::once(claimed).chain(cited) {
            if let Some(power) = self.past_expanding(said) {
                let term =
                    term_of_node(&matching::bare(&power, self.ctx), self.targets);
                return Route::Built(Verdict::PastExpanding(term));
            }
        }
        let claim = Read::equation(&self.read(&left), &self.read(&right));
        let mut given: Vec<Words> = Vec::new();
        let mut from: Vec<usize> = Vec::new();
        for (i, fact) in cited.iter().enumerate() {
            let Some([l, r]) = related(fact) else {
                continue;
            };
            if Reader::vector(&l) {
                continue;
            }
            given.push(Read::equation(&self.side(&l), &self.side(&r)));
            from.push(i);
        }
        Route::Built(match follows(&given, &claim) {
            Some(taken) => {
                let mut combined: Vec<usize> =
                    taken.iter().map(|t| from[t.line]).collect();
                combined.sort();
                combined.dedup();
                let terms = taken
                    .into_iter()
                    .map(|t| MatrixTaken {
                        line: from[t.line],
                        ..t
                    })
                    .collect();
                Verdict::Holds {
                    combined,
                    made: Made::Matrices(terms),
                }
            }
            None => Verdict::NoCombination,
        })
    }
}

/// The numbers a side of an equation writes, whose atoms `algebra` asks
/// are numbers: the side itself where it is no matrix, and otherwise each
/// number a matrix is multiplied by. A matrix atom's entries are in the
/// system its `let` line gives, said once (`METHODS.md`, Matrices).
pub fn numbers_in(side: &Node) -> Vec<Node> {
    if !Reader::matrix(side) {
        return vec![side.clone()];
    }
    match (side.notation(), side.children()) {
        (MATRIX_SUM | MATRIX_DIFFERENCE | MATRIX_PRODUCT, [a, b]) => {
            let mut out = numbers_in(a);
            out.extend(numbers_in(b));
            out
        }
        (SCALAR_TIMES_MATRIX, [c, a]) => {
            let mut out = vec![c.clone()];
            out.extend(numbers_in(a));
            out
        }
        (MATRIX_POWER, [a, k]) if numeral_exponent(k).is_some() => numbers_in(a),
        _ => Vec::new(),
    }
}

/// The matrix atoms a side of an equation writes, as `Reader::read` takes
/// it apart: each part no sum, difference, product, number times a matrix,
/// numeral power, identity or zero matrix builds. None of a side of
/// numbers.
pub fn matrix_atoms(side: &Node) -> Vec<Node> {
    if !Reader::matrix(side) {
        return Vec::new();
    }
    match (side.notation(), side.children()) {
        (MATRIX_SUM | MATRIX_DIFFERENCE | MATRIX_PRODUCT, [a, b]) => {
            let mut out = matrix_atoms(a);
            out.extend(matrix_atoms(b));
            out
        }
        (SCALAR_TIMES_MATRIX, [_, a]) => matrix_atoms(a),
        (MATRIX_POWER, [a, k]) if numeral_exponent(k).is_some() => matrix_atoms(a),
        (IDENTITY_MATRIX | ZERO_MATRIX, _) => Vec::new(),
        _ => vec![side.clone()],
    }
}

/// A power's exponent where it is a numeral.
fn numeral_exponent(k: &Node) -> Option<u64> {
    match k.notation() {
        NUMERAL => k.text().as_str().parse().ok(),
        _ => None,
    }
}

/// A term's place in the order division takes terms in: by the length of
/// its word and the word, then by the degree of its numbers and the power
/// of each number atom in turn. Multiplying on either side keeps it, which
/// is what makes a remainder nought exactly for a multiple.
fn rank(key: &Key, atoms: &[Rpn]) -> (usize, Word, u32, Vec<u32>) {
    let power = |atom: &Rpn| {
        key.numbers
            .iter()
            .find(|(a, _)| a == atom)
            .map_or(0, |(_, p)| *p)
    };
    (
        key.word.len(),
        key.word.clone(),
        key.numbers.iter().map(|(_, p)| p).sum(),
        atoms.iter().map(power).collect(),
    )
}

fn leading<'w>(w: &'w Words, atoms: &[Rpn]) -> Option<&'w Key> {
    w.terms.keys().max_by_key(|k| rank(k, atoms))
}

/// The number atoms of several sums, sorted, each once.
fn atoms_of<'w>(all: impl IntoIterator<Item = &'w Words>) -> Vec<Rpn> {
    let mut atoms: Vec<Rpn> = all
        .into_iter()
        .flat_map(|w| {
            w.terms
                .keys()
                .flat_map(|k| k.numbers.iter().map(|(a, _)| a.clone()))
        })
        .collect();
    atoms.sort();
    atoms.dedup();
    atoms
}

/// What `over` is `under` multiplied by on `side`, where it is a multiple.
fn key_over(over: &Key, under: &Key, side: Side) -> Option<Key> {
    let n = under.word.len();
    let word = match side {
        Side::Left => over
            .word
            .strip_suffix(under.word.as_slice())
            .map(<[Rpn]>::to_vec)?,
        Side::Right if over.word.starts_with(&under.word) => over.word[n..].to_vec(),
        Side::Right => return None,
    };
    Some(Key {
        word,
        numbers: field::monomial_over(&over.numbers, &under.numbers)?,
    })
}

/// A sum divided by another on one side: `p = quotient · by + remainder`
/// on the left, `by · quotient` on the right.
struct Divided {
    quotient: Words,
    /// No term of it is a multiple of the leading term of what divided.
    remainder: Words,
}

/// `p` divided by `by`, which is not nought, term by leading term. One
/// divisor alone is a basis of the sums it multiplies on one side: two
/// multiples share a leading term only where they are one multiple, so a
/// remainder is nought exactly for a multiple.
fn divided(p: &Words, by: &Words, side: Side, atoms: &[Rpn]) -> Divided {
    let lead = leading(by, atoms).expect("a divisor not nought").clone();
    let weight = by.terms[&lead].clone();
    let mut left = p.clone();
    let mut quotient = Words::default();
    let mut remainder = Words::default();
    while let Some(top) = leading(&left, atoms).cloned() {
        let value = left.terms[&top].clone();
        match key_over(&top, &lead, side) {
            Some(times) => {
                let mut part = IndexMap::new();
                part.insert(times, &value / &weight);
                let part = Words::new(part);
                let multiple = match side {
                    Side::Left => part.times(by),
                    Side::Right => by.times(&part),
                };
                left = left.minus(&multiple);
                quotient = quotient.plus(&part);
            }
            None => {
                let mut term = IndexMap::new();
                term.insert(top, value);
                let term = Words::new(term);
                left = left.minus(&term);
                remainder = remainder.plus(&term);
            }
        }
    }
    Divided {
        quotient,
        remainder,
    }
}

/// How the claim is a combination of the given equations, or None: each
/// equation times a number, one of them perhaps times a term on one side
/// (`METHODS.md`, Matrices). Each equation in turn is the one a term may
/// multiply, on the left and then on the right; the numbers the others are
/// taken by solve the remainders' linear equations, as `field::follows`
/// finds them. `line` of each is the equation's place among `given`.
pub fn follows(given: &[Words], claim: &Words) -> Option<Vec<MatrixTaken>> {
    if claim.zero() {
        return Some(Vec::new());
    }
    let atoms = atoms_of(given.iter().chain(iter::once(claim)));
    for (k, held) in given.iter().enumerate() {
        if held.zero() {
            continue;
        }
        for side in [Side::Left, Side::Right] {
            let rest: Vec<usize> = (0..given.len())
                .filter(|&j| j != k && !given[j].zero())
                .collect();
            let columns: Vec<Words> = rest
                .iter()
                .map(|&j| divided(&given[j], held, side, &atoms).remainder)
                .collect();
            let wanted = divided(claim, held, side, &atoms).remainder;
            let column_terms: Vec<&IndexMap<Key, Q>> =
                columns.iter().map(|c| &c.terms).collect();
            let Some(numbers) = field::solved_by_key(&column_terms, &wanted.terms)
            else {
                continue;
            };
            let mut left = claim.clone();
            for (&j, c) in rest.iter().zip(&numbers) {
                left = left.minus(&given[j].scaled(c));
            }
            let Divided {
                quotient,
                remainder,
            } = divided(&left, held, side, &atoms);
            debug_assert!(remainder.zero(), "the numbers solve the remainders");
            let mut taken: Vec<MatrixTaken> = rest
                .into_iter()
                .zip(numbers)
                .map(|(j, c)| MatrixTaken {
                    line: j,
                    multiplier: Words::number(&field::constant(c)),
                    side: Side::Left,
                })
                .collect();
            taken.push(MatrixTaken {
                line: k,
                multiplier: quotient,
                side,
            });
            taken.sort_by_key(|t| t.line);
            taken.retain(|t| !t.multiplier.zero());
            return Some(taken);
        }
    }
    None
}
