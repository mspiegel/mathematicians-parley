//! Whether an `algebra` step between matrices holds (`METHODS.md`,
//! Matrices). Each side reads as a sum of terms, each a number times a
//! product of matrix atoms in the order written; the numbers commute with
//! everything and the matrix atoms with nothing. A vector is a matrix of one
//! column. A transpose is pushed down to the atoms, and a 1 × 1 piece of a
//! product is taken out as a number, held in one orientation, so that xᵀ·y
//! and y·x are one number. The claim holds where its difference is the
//! cited equations' differences each times a number, one of them perhaps
//! also multiplied by a term on the left or on the right, as written or
//! transposed. An equation of numbers that writes a 1 × 1 product is read
//! here too, its 1 × 1 products read as matrices and the rest as `field`
//! reads numbers, each 1 × 1 product a number. An equation between
//! matrices it cites is taken into a number first: a row on its left and a
//! column on its right, which the claim's own 1 × 1 products give
//! (`Reader::numbers_made`).

use std::cell::RefCell;
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};
use std::iter;

use indexmap::IndexMap;
use num_traits::Zero;

use crate::formula::symbol::Symbol;
// A matrix's side as its sort tells it, one or another size, apart from the
// side of an equation a multiplier stands on (`Side`).
use crate::formula::Side as Length;
use crate::formula::{Node, Whole};
use crate::matching::{self, Context};
use crate::notations::{
    DOT_PRODUCT, EQUALITY, EQUALS, IDENTITY_MATRIX, LOGICAL_NOT, MATRIX_DIFFERENCE,
    MATRIX_NEGATION, MATRIX_OVER_NUMBER, MATRIX_POWER, MATRIX_PRODUCT, MATRIX_SUM,
    NUMERAL, ONE_BY_ONE_PRODUCT, SCALAR_TIMES_MATRIX, TRANSPOSE, ZERO_MATRIX,
    ZERO_VECTOR,
};
use crate::outcome::Route;
use crate::term::{FloatLabels, Rpn};

use super::algebra::{Made, Verdict};
use super::field::{self, Monomial, Poly, Quotient, Q};
use super::terms::{term_of_node, Targets};

/// A part of a matrix side `Reader::read` does not take apart, standing as
/// written or transposed. Two atoms are one where their spellings and
/// their standing are.
#[derive(Clone, Debug)]
pub struct Atom {
    /// The part's spelling, its identity elements dropped, as the numbers'
    /// atoms are read (`algebra_decided`).
    pub said: Rpn,
    /// The part as the page writes it.
    pub node: Node,
    /// Whether the atom is the part's transpose.
    pub turned: bool,
    /// Whether the part, as written, has one row by its sort.
    one_row: bool,
    /// Whether the part, as written, has one column by its sort: a vector.
    one_column: bool,
}

impl Atom {
    /// The atom for `node`, spelt `said`, standing as written.
    fn of(node: &Node, said: Rpn) -> Atom {
        let (one_row, one_column) = match node.sort().full() {
            Some(Whole::Matrix(rows, columns)) => {
                (*rows == Length::One, *columns == Length::One)
            }
            _ => (false, false),
        };
        Atom {
            said,
            node: node.clone(),
            turned: false,
            one_row,
            one_column,
        }
    }

    /// The atom's transpose: the part as written where the atom is turned.
    fn transposed(&self) -> Atom {
        Atom {
            turned: !self.turned,
            ..self.clone()
        }
    }

    /// Whether the atom, as it stands, has one row.
    pub fn opens_one(&self) -> bool {
        match self.turned {
            true => self.one_column,
            false => self.one_row,
        }
    }

    /// Whether the atom, as it stands, has one column.
    pub fn closes_one(&self) -> bool {
        match self.turned {
            true => self.one_row,
            false => self.one_column,
        }
    }

    /// The tokens of the atom as it stands: its spelling, and the
    /// transpose's label after it where it is turned, as `transpose`
    /// builds it.
    fn spelt(&self) -> Vec<Symbol> {
        let mut out = self.said.tokens().to_vec();
        if self.turned {
            out.push(Symbol::of("ctpos"));
        }
        out
    }
}

impl PartialEq for Atom {
    fn eq(&self, other: &Atom) -> bool {
        self.said == other.said && self.turned == other.turned
    }
}

impl Eq for Atom {}

impl Hash for Atom {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.said.hash(state);
        self.turned.hash(state);
    }
}

impl PartialOrd for Atom {
    fn partial_cmp(&self, other: &Atom) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Atom {
    fn cmp(&self, other: &Atom) -> Ordering {
        (&self.said, self.turned).cmp(&(&other.said, other.turned))
    }
}

/// Matrix atoms multiplied in the order written; the empty word is the
/// identity, of whatever size its place needs.
pub type Word = Vec<Atom>;

/// A word's transpose: its atoms in the other order, each turned.
fn word_transposed(word: &[Atom]) -> Word {
    word.iter().rev().map(Atom::transposed).collect()
}

/// The orientation a 1 × 1 word is held in, of it and its transpose, which
/// are one number: the one that sorts first.
fn held_orientation(word: &[Atom]) -> Word {
    let turned = word_transposed(word);
    match turned.as_slice() < word {
        true => turned,
        false => word.to_vec(),
    }
}

/// The number atom a 1 × 1 word held in its orientation is: its atoms'
/// tokens in order, then a mark no label of the database is, so it is no
/// term's spelling.
fn number_atom(held: &[Atom]) -> Rpn {
    let spelt: Vec<Vec<Symbol>> = held.iter().map(Atom::spelt).collect();
    let mark = [Symbol::of("one-by-one")];
    let parts: Vec<&[Symbol]> = spelt
        .iter()
        .map(Vec::as_slice)
        .chain(iter::once(&mark[..]))
        .collect();
    Rpn::joined(&parts)
}

/// The 1 × 1 pieces of a word, left to right: from each atom of one row,
/// to the nearest atom from it of one column. What is left between them
/// fits, a side of one meeting a side of one.
fn pieces_of(word: &[Atom]) -> Pieces {
    let mut pieces = Vec::new();
    let mut rest = Vec::new();
    let mut i = 0;
    while i < word.len() {
        let end = word[i..]
            .iter()
            .position(Atom::closes_one)
            .map(|k| i + k)
            .filter(|_| word[i].opens_one());
        match end {
            Some(end) => {
                pieces.push(word[i..=end].to_vec());
                i = end + 1;
            }
            None => {
                rest.push(word[i].clone());
                i += 1;
            }
        }
    }
    Pieces { pieces, rest }
}

/// A word with its 1 × 1 pieces taken out (`pieces_of`).
struct Pieces {
    /// The pieces, as the word meets them, left to right.
    pieces: Vec<Word>,
    /// The word left, the pieces taken out.
    rest: Word,
}

/// One 1 × 1 word the reading met the other way round from the
/// orientation it is held in (`held_orientation`).
#[derive(Clone, Debug)]
pub struct TurnedMet {
    /// The word as met.
    pub met: Word,
    /// The word as held, `met` transposed.
    pub held: Word,
}

/// One word of a side, of more than one 1 × 1 piece or of more than its
/// pieces, that the reading took 1 × 1 pieces out of as numbers.
#[derive(Clone, Debug)]
pub struct PiecesTaken {
    /// The word as met.
    pub word: Word,
    /// The pieces, as the word meets them, left to right.
    pub pieces: Vec<Word>,
    /// What is left, the pieces taken out; empty where nothing is.
    pub rest: Word,
}

/// What reading a step's sides met of 1 × 1 products: each held as a
/// number, those met turned, and the words pieces were taken out of. The
/// record says it, for the backends (`checker::record::OneByOneRead`).
#[derive(Clone, Debug, Default)]
pub struct OneByOneMet {
    /// Each 1 × 1 word read as a number, by the number atom it is, in the
    /// orientation held.
    pub held: IndexMap<Rpn, Word>,
    /// Each 1 × 1 word met the other way round, once each.
    pub turned: Vec<TurnedMet>,
    /// Each word pieces were taken out of, once each.
    pub taken: Vec<PiecesTaken>,
}

impl OneByOneMet {
    /// Whether the reading met no 1 × 1 product.
    pub fn is_empty(&self) -> bool {
        self.held.is_empty()
    }
}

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

    fn atom(atom: Atom) -> Words {
        Words::word(vec![atom])
    }

    /// The product of the atoms of `word`, once; of the empty word, the
    /// identity.
    fn word(word: Word) -> Words {
        let mut terms = IndexMap::new();
        let key = Key {
            word,
            numbers: Vec::new(),
        };
        terms.insert(key, field::q(1));
        Words { terms }
    }

    /// The transpose: each word transposed, the numbers as they are.
    fn transposed(&self) -> Words {
        Words::new(
            self.terms
                .iter()
                .map(|(k, v)| {
                    let key = Key {
                        word: word_transposed(&k.word),
                        numbers: k.numbers.clone(),
                    };
                    (key, v.clone())
                })
                .collect(),
        )
    }

    /// The polynomial the sum is, where no term has a matrix atom left.
    fn as_number(&self) -> Option<Poly> {
        if self.terms.keys().any(|k| !k.word.is_empty()) {
            return None;
        }
        Some(Poly::new(
            self.terms
                .iter()
                .map(|(k, v)| (k.numbers.clone(), v.clone()))
                .collect(),
        ))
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

    fn transposed(&self) -> Read {
        Read {
            over: self.over.transposed(),
            under: self.under.clone(),
        }
    }

    /// A number, standing where a matrix may stand.
    fn of_number(number: Quotient) -> Read {
        Read {
            over: Words::number(&number.over),
            under: number.under,
        }
    }

    /// The difference of an equation's sides, its denominator cleared: nought
    /// exactly where the equation holds, the denominator not being nought.
    /// A constant denominator is divided out again, so that only a
    /// denominator with an atom in it stays as the factor cleared.
    fn equation(left: &Read, right: &Read) -> Cleared {
        let difference = left.minus(right);
        match difference.under.constant_value() {
            Some(c) if !c.is_zero() => Cleared {
                difference: difference.over.scaled(&(field::q(1) / c)),
                factor: field::one(),
            },
            _ => Cleared {
                difference: difference.over,
                factor: difference.under,
            },
        }
    }
}

/// An equation as `follows` takes it: the difference of its sides times
/// `factor`, the denominator of that difference, which clears it. w = x/c
/// is c·w − x, cleared by c.
#[derive(Clone, Debug)]
pub struct Cleared {
    pub difference: Words,
    pub factor: Poly,
}

/// Which side of a cited equation a matrix multiplies it on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    Left,
    Right,
}

/// The row and the column an equation between matrices is multiplied by
/// to be an equation of numbers (`Reader::numbers_made`): x = y as
/// xᵀ·x = xᵀ·y, between xᵀ and nothing. Each is a word; the empty word
/// stands where nothing multiplies, the identity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Between {
    /// What multiplies the equation on the left.
    pub row: Word,
    /// What multiplies the equation on the right.
    pub column: Word,
}

/// One way `Reader::numbers_made` may take an equation between matrices
/// into a number: as written or transposed, between a row and a column.
#[derive(Clone, Debug, PartialEq, Eq)]
struct IntoNumber {
    transposed: bool,
    between: Between,
}

/// How `follows` takes the cited equation a matrix term multiplies: as
/// written or transposed, and on which side. x = y transposed is xᵀ = yᵀ,
/// so that xᵀ·y = yᵀ·y is x = y transposed, times y on the right.
#[derive(Clone, Copy)]
struct Way {
    transposed: bool,
    side: Side,
}

/// The ways `follows` takes the equation a matrix term multiplies, in the
/// order it tries them.
const WAYS: [Way; 4] = [
    Way {
        transposed: false,
        side: Side::Left,
    },
    Way {
        transposed: false,
        side: Side::Right,
    },
    Way {
        transposed: true,
        side: Side::Left,
    },
    Way {
        transposed: true,
        side: Side::Right,
    },
];

/// One cited equation a claim is made of (`Made::Matrices`): its place
/// among the facts cited, what multiplies it, and on which side. A
/// multiplier with no matrix in it is a number, and its side says nothing.
/// The multiplier multiplies the equation as `follows` takes it, its
/// difference times `cleared` (`Cleared`), and transposed first where
/// `transposed` says so.
#[derive(Clone, Debug)]
pub struct MatrixTaken {
    pub line: usize,
    pub multiplier: Words,
    pub side: Side,
    pub cleared: Poly,
    /// Whether the equation is transposed before it is multiplied: of a
    /// number multiplier, false, unless `between` takes the equation into
    /// a number.
    pub transposed: bool,
    /// Where an equation between matrices is taken into a number in a
    /// claim of numbers (`Reader::numbers_made`), the row and the column it
    /// is multiplied by first, transposed first where `transposed` says
    /// so; the multiplier, a number, then multiplies that number equation.
    pub between: Option<Between>,
}

/// What reads a step's terms as matrices: the page's context, for the
/// identity elements dropped from an atom, and the targets terms are
/// built with; and what its reading met of 1 × 1 products.
pub struct Reader<'a> {
    ctx: &'a Context,
    targets: &'a Targets,
    met: RefCell<OneByOneMet>,
}

/// Each product past this many terms is not multiplied out.
const WORK: usize = field::WORK;

/// A cited equation as `Reader::decide` takes it: its place among the
/// facts cited, its difference cleared, and whether it is between
/// matrices not 1 × 1.
struct Given {
    line: usize,
    equation: Cleared,
    of_matrices: bool,
}

impl<'a> Reader<'a> {
    pub fn new(ctx: &'a Context, targets: &'a Targets) -> Reader<'a> {
        Reader {
            ctx,
            targets,
            met: RefCell::default(),
        }
    }

    /// What the reading so far met of 1 × 1 products.
    pub fn met(&self) -> OneByOneMet {
        self.met.borrow().clone()
    }

    /// Whether `node` is a matrix, a vector among them, by the sort the
    /// reading gave it.
    fn matrix(node: &Node) -> bool {
        node.sort().name() == Some("matrix")
    }

    /// Whether `node` writes a 1 × 1 product anywhere: a product of a row
    /// and a column, or a dot product.
    fn writes_one_by_one(node: &Node) -> bool {
        node.walk().iter().any(is_one_by_one)
    }

    /// A part's spelling, its identity elements dropped, as the numbers'
    /// atoms are read (`algebra_decided`).
    fn spelling(&self, node: &Node) -> Rpn {
        let labels = FloatLabels::new(IndexMap::new());
        term_of_node(&matching::bare(node, self.ctx), self.targets).rpn(&labels)
    }

    /// A number as `field` reads it, each 1 × 1 product among its atoms
    /// read as matrices (`one_by_one_read`).
    fn number(&self, node: &Node) -> Quotient {
        let read = self.field_read(node);
        let products = self.products_in(node);
        let values = self.one_by_one_values(&products, &[&read.over, &read.under]);
        if values.is_empty() {
            return read;
        }
        substituted(&read.over, &values).over_under(&substituted(&read.under, &values))
    }

    /// A 1 × 1 product read as matrices, which leaves a number: xᵀ·y, and
    /// x·y as xᵀ·y. None where a matrix is left, its sides being open to
    /// the sorts, and the product stays an atom.
    fn one_by_one_read(&self, node: &Node) -> Option<Quotient> {
        let read = match (node.notation(), node.children()) {
            (ONE_BY_ONE_PRODUCT, [a, b]) => self.product(&self.read(a), &self.read(b)),
            (DOT_PRODUCT, [a, b]) => {
                self.product(&self.read(a).transposed(), &self.read(b))
            }
            _ => return None,
        };
        Some(Quotient {
            over: read.over.as_number()?,
            under: read.under,
        })
    }

    /// A side of an equation: a matrix by its notations, a number as
    /// `field` reads it, its 1 × 1 products as matrices.
    pub fn side(&self, node: &Node) -> Read {
        match Reader::matrix(node) {
            true => self.read(node),
            false => Read::of_number(self.number(node)),
        }
    }

    /// A number as `field` reads it, each 1 × 1 product an atom.
    fn field_read(&self, node: &Node) -> Quotient {
        let labels = FloatLabels::new(IndexMap::new());
        let term = term_of_node(&matching::bare(node, self.ctx), self.targets);
        field::read(&term, &labels)
    }

    /// The 1 × 1 products `node` writes, by the atom each is to `field`.
    fn products_in(&self, node: &Node) -> IndexMap<Rpn, Node> {
        let mut products: IndexMap<Rpn, Node> = IndexMap::new();
        for part in node.walk().into_iter().filter(is_one_by_one) {
            products.entry(self.spelling(&part)).or_insert(part);
        }
        products
    }

    /// The value of each atom of `polys` that is one of `products` and
    /// reads as a number (`one_by_one_read`).
    fn one_by_one_values(
        &self,
        products: &IndexMap<Rpn, Node>,
        polys: &[&Poly],
    ) -> IndexMap<Rpn, Quotient> {
        let mut values: IndexMap<Rpn, Quotient> = IndexMap::new();
        for monomial in polys.iter().flat_map(|p| p.terms.keys()) {
            for (atom, _) in monomial {
                if values.contains_key(atom) {
                    continue;
                }
                if let Some(value) = products
                    .get(atom)
                    .and_then(|part| self.one_by_one_read(part))
                {
                    values.insert(atom.clone(), value);
                }
            }
        }
        values
    }

    /// A matrix term by the notations it is built with, every other part an
    /// atom. `past_expanding` has found no power too large to multiply out.
    fn read(&self, node: &Node) -> Read {
        match (node.notation(), node.children()) {
            (MATRIX_SUM, [a, b]) => self.read(a).plus(&self.read(b)),
            (MATRIX_DIFFERENCE, [a, b]) => self.read(a).minus(&self.read(b)),
            (MATRIX_NEGATION, [a]) => {
                Read::whole(Words::default()).minus(&self.read(a))
            }
            (MATRIX_PRODUCT, [a, b]) => self.product(&self.read(a), &self.read(b)),
            (SCALAR_TIMES_MATRIX, [c, a]) => {
                Read::of_number(self.number(c)).times(&self.read(a))
            }
            (MATRIX_OVER_NUMBER, [a, c]) => {
                let by = self.number(c);
                let reciprocal = Read {
                    over: Words::number(&by.under),
                    under: by.over,
                };
                self.read(a).times(&reciprocal)
            }
            (TRANSPOSE, [a]) => self.read(a).transposed(),
            (MATRIX_POWER, [a, k]) => match numeral_exponent(k) {
                Some(k) => {
                    let base = self.read(a);
                    let mut out = Read::whole(Words::number(&field::one()));
                    for _ in 0..k {
                        out = self.product(&out, &base);
                    }
                    out
                }
                None => self.atom(node),
            },
            (IDENTITY_MATRIX, _) => Read::whole(Words::number(&field::one())),
            (ZERO_MATRIX | ZERO_VECTOR, _) => Read::whole(Words::default()),
            _ => self.atom(node),
        }
    }

    /// A part read as one atom, standing as written.
    fn atom(&self, node: &Node) -> Read {
        Read::whole(Words::atom(Atom::of(node, self.spelling(node))))
    }

    /// The product, `left` on the left, each 1 × 1 piece of a word it makes
    /// taken out as a number (`pieces_taken`).
    fn product(&self, left: &Read, right: &Read) -> Read {
        let made = left.times(right);
        Read {
            over: self.pieces_taken(&made.over),
            under: made.under,
        }
    }

    /// `words` with the 1 × 1 pieces of each word taken out as numbers, each
    /// held in one orientation (`held_orientation`), and what was met noted.
    fn pieces_taken(&self, words: &Words) -> Words {
        let mut out: IndexMap<Key, Q> = IndexMap::new();
        for (key, weight) in &words.terms {
            let Pieces { pieces, rest } = pieces_of(&key.word);
            if pieces.is_empty() {
                *out.entry(key.clone()).or_insert_with(Q::zero) += weight;
                continue;
            }
            let mut numbers = key.numbers.clone();
            for piece in &pieces {
                numbers = field::join(&numbers, &vec![(self.held_atom(piece), 1)]);
            }
            if pieces.len() > 1 || !rest.is_empty() {
                self.note_taken(PiecesTaken {
                    word: key.word.clone(),
                    pieces,
                    rest: rest.clone(),
                });
            }
            let key = Key {
                word: rest,
                numbers,
            };
            *out.entry(key).or_insert_with(Q::zero) += weight;
        }
        Words::new(out)
    }

    /// The number atom a 1 × 1 piece is, held in one orientation, noted
    /// with how it was met.
    fn held_atom(&self, piece: &[Atom]) -> Rpn {
        let held = held_orientation(piece);
        let atom = number_atom(&held);
        let mut met = self.met.borrow_mut();
        if held.as_slice() != piece && !met.turned.iter().any(|t| t.met == piece) {
            met.turned.push(TurnedMet {
                met: piece.to_vec(),
                held: held.clone(),
            });
        }
        met.held.entry(atom.clone()).or_insert(held);
        atom
    }

    /// `taken` noted, where it is not already.
    fn note_taken(&self, taken: PiecesTaken) {
        let mut met = self.met.borrow_mut();
        if !met.taken.iter().any(|t| t.word == taken.word) {
            met.taken.push(taken);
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
    /// the claim relates matrices or vectors, or is an equation of numbers
    /// that writes a 1 × 1 product; declined for another claim of numbers,
    /// which `algebra::decide` reads.
    pub fn decide(&self, claimed: &Node, cited: &[Node]) -> Route<Verdict> {
        if let (LOGICAL_NOT, [inner]) = (claimed.notation(), claimed.children()) {
            return match equation_sides(inner) {
                Some(EquationSides { left, .. }) if Reader::matrix(&left) => {
                    Route::Built(Verdict::MatricesApart)
                }
                _ => Route::no("a claim of numbers"),
            };
        }
        let Some(EquationSides { left, right }) = equation_sides(claimed) else {
            return Route::no("no equation");
        };
        if !Reader::matrix(&left) && !Reader::writes_one_by_one(claimed) {
            return Route::no("a claim of numbers");
        }
        for said in iter::once(claimed).chain(cited) {
            if let Some(power) = self.past_expanding(said) {
                let term =
                    term_of_node(&matching::bare(&power, self.ctx), self.targets);
                return Route::Built(Verdict::PastExpanding(term));
            }
        }
        let claim = Read::equation(&self.side(&left), &self.side(&right));
        // The 1 × 1 products the claim writes, as held, in the order met.
        let products: Vec<Word> = self.met().held.into_values().collect();
        let mut given: Vec<Given> = Vec::new();
        for (line, fact) in cited.iter().enumerate() {
            let Some(EquationSides { left, right }) = equation_sides(fact) else {
                continue;
            };
            given.push(Given {
                line,
                equation: Read::equation(&self.side(&left), &self.side(&right)),
                of_matrices: between_matrices(fact),
            });
        }
        let into_number = !Reader::matrix(&left) && given.iter().any(|g| g.of_matrices);
        let taken = match into_number {
            true => self.numbers_made(&given, &claim.difference, &products),
            false => {
                let equations: Vec<Cleared> =
                    given.iter().map(|g| g.equation.clone()).collect();
                follows(&equations, &claim.difference).map(|taken| {
                    taken
                        .into_iter()
                        .map(|t| MatrixTaken {
                            line: given[t.line].line,
                            ..t
                        })
                        .collect()
                })
            }
        };
        Route::Built(match taken {
            Some(taken) => {
                let mut combined: Vec<usize> = taken.iter().map(|t| t.line).collect();
                combined.sort();
                combined.dedup();
                Verdict::Holds {
                    combined,
                    made: Made::Matrices(Box::new(MatricesMade {
                        taken,
                        cleared: claim.factor,
                        one_by_one: self.met(),
                    })),
                }
            }
            None => Verdict::NoCombination,
        })
    }

    /// How a claim of numbers, its difference `claim`, is made of the
    /// cited equations where one of them is between matrices: that
    /// equation, D = 0, taken into a number, M·D·N = 0, a row M on its left
    /// and a column N on its right, and times a number, and each cited
    /// equation of numbers times a number (`follows_from`, the equation
    /// taken into a number the one a term multiplies). M and N come from
    /// the claim's own 1 × 1 products, `products`: wherever the leading
    /// word d of D, or of Dᵀ, stands in one of them, W = M·d·N, as held or
    /// turned, M·D·N is a number that may be the one the claim needs. Each
    /// is tried in turn: each cited equation between matrices in the order
    /// cited, each product in the order met, D as written and then
    /// transposed, W as held and then turned, and each place of d in W from
    /// the left. None where no way holds.
    fn numbers_made(
        &self,
        given: &[Given],
        claim: &Words,
        products: &[Word],
    ) -> Option<Vec<MatrixTaken>> {
        if claim.zero() {
            return Some(Vec::new());
        }
        let numbers: Vec<&Given> = given.iter().filter(|g| !g.of_matrices).collect();
        // A claim that follows from the cited equations of numbers alone
        // takes no equation between matrices: one the step cites is cited
        // for nothing, which the check of what each citation gives reports.
        let of_numbers: Vec<Cleared> =
            numbers.iter().map(|g| g.equation.clone()).collect();
        if let Some(taken) = follows(&of_numbers, claim) {
            return Some(
                taken
                    .into_iter()
                    .map(|t| MatrixTaken {
                        line: numbers[t.line].line,
                        ..t
                    })
                    .collect(),
            );
        }
        for between in given.iter().filter(|g| g.of_matrices) {
            for way in ways_into_number(&between.equation.difference, products) {
                let before = self.met();
                let Some(number) = self.taken_into_number(&between.equation, &way)
                else {
                    *self.met.borrow_mut() = before;
                    continue;
                };
                let mut equations: Vec<Cleared> =
                    numbers.iter().map(|g| g.equation.clone()).collect();
                equations.push(number);
                let k = numbers.len();
                let along = Way {
                    transposed: false,
                    side: Side::Left,
                };
                let Some(taken) = follows_from(&equations, claim, k, along) else {
                    *self.met.borrow_mut() = before;
                    continue;
                };
                let mut taken: Vec<MatrixTaken> = taken
                    .into_iter()
                    .map(|t| match t.line == k {
                        true => MatrixTaken {
                            line: between.line,
                            transposed: way.transposed,
                            between: Some(way.between.clone()),
                            ..t
                        },
                        false => MatrixTaken {
                            line: numbers[t.line].line,
                            ..t
                        },
                    })
                    .collect();
                taken.sort_by_key(|t| t.line);
                return Some(taken);
            }
        }
        None
    }

    /// The equation between matrices `equation` taken into a number as
    /// `way` says: transposed where it says so, then multiplied by the row
    /// on its left and the column on its right, each 1 × 1 piece taken out
    /// as a number. None where a matrix is left, or the number is nought.
    fn taken_into_number(
        &self,
        equation: &Cleared,
        way: &IntoNumber,
    ) -> Option<Cleared> {
        let difference = match way.transposed {
            true => equation.difference.transposed(),
            false => equation.difference.clone(),
        };
        let made = Words::word(way.between.row.clone())
            .times(&difference)
            .times(&Words::word(way.between.column.clone()));
        let number = self.pieces_taken(&made);
        let of_numbers = number.terms.keys().all(|k| k.word.is_empty());
        (of_numbers && !number.zero()).then_some(Cleared {
            difference: number,
            factor: equation.factor.clone(),
        })
    }
}

/// The ways an equation between matrices, its difference `difference`, may
/// be taken into a number for a claim whose 1 × 1 products are `products`
/// (`Reader::numbers_made`), in the order tried, each once.
fn ways_into_number(difference: &Words, products: &[Word]) -> Vec<IntoNumber> {
    let turned = difference.transposed();
    let mut out: Vec<IntoNumber> = Vec::new();
    for product in products {
        for transposed in [false, true] {
            let held = match transposed {
                true => &turned,
                false => difference,
            };
            let atoms = atoms_of([held]);
            let Some(lead) = leading(held, &atoms).map(|k| &k.word) else {
                continue;
            };
            if lead.is_empty() {
                continue;
            }
            for oriented in [product.clone(), word_transposed(product)] {
                for (at, window) in oriented.windows(lead.len()).enumerate() {
                    if window != lead.as_slice() {
                        continue;
                    }
                    let way = IntoNumber {
                        transposed,
                        between: Between {
                            row: oriented[..at].to_vec(),
                            column: oriented[at + lead.len()..].to_vec(),
                        },
                    };
                    if !out.contains(&way) {
                        out.push(way);
                    }
                }
            }
        }
    }
    out
}

/// How a claim between matrices, or of numbers with 1 × 1 products in it,
/// is made of the cited equations (`Made::Matrices`).
#[derive(Clone, Debug)]
pub struct MatricesMade {
    /// Each cited equation taken, with its multiplier and side; `line` of
    /// each is its place among the facts cited.
    pub taken: Vec<MatrixTaken>,
    /// The factor the claim's difference was cleared by (`Cleared`): the
    /// cited equations, each times its multiplier, sum to the claim's
    /// difference times this.
    pub cleared: Poly,
    /// What reading the claim and the cited equations met of 1 × 1
    /// products.
    pub one_by_one: OneByOneMet,
}

/// Whether `node` is a 1 × 1 product, a number: a row times a column, or a
/// dot product.
pub fn is_one_by_one(node: &Node) -> bool {
    matches!(node.notation(), ONE_BY_ONE_PRODUCT | DOT_PRODUCT)
}

/// The operands of each 1 × 1 product `node` writes, its matrices and
/// vectors, wherever it writes one.
pub fn one_by_one_operands(node: &Node) -> Vec<Node> {
    node.walk()
        .iter()
        .filter(|part| is_one_by_one(part))
        .flat_map(|part| part.children().to_vec())
        .collect()
}

/// The two sides of an equation.
pub struct EquationSides {
    pub left: Node,
    pub right: Node,
}

/// The sides of `node` where it is an equation; None of another relation.
fn equation_sides(node: &Node) -> Option<EquationSides> {
    match (node.notation(), node.children()) {
        (EQUALITY, [left, right]) if node.spelling() == EQUALS => Some(EquationSides {
            left: left.clone(),
            right: right.clone(),
        }),
        _ => None,
    }
}

/// A polynomial with each atom `values` holds written as its value.
fn substituted(p: &Poly, values: &IndexMap<Rpn, Quotient>) -> Quotient {
    let mut out = Quotient::whole(Poly::default());
    for (monomial, weight) in &p.terms {
        let mut term = Quotient::whole(field::constant(weight.clone()));
        for (atom, power) in monomial {
            let value = match values.get(atom) {
                Some(value) => value.clone(),
                None => Quotient::whole(field::atom(atom)),
            };
            for _ in 0..*power {
                term = term.times(&value);
            }
        }
        out = out.plus(&term);
    }
    out
}

/// Whether `node` is an equation between matrices, vectors among them,
/// that are not 1 × 1 by their sort.
fn between_matrices(node: &Node) -> bool {
    let Some(EquationSides { left, .. }) = equation_sides(node) else {
        return false;
    };
    let one_by_one = match left.sort().full() {
        Some(Whole::Matrix(rows, columns)) => {
            *rows == Length::One && *columns == Length::One
        }
        _ => false,
    };
    Reader::matrix(&left) && !one_by_one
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
        (SCALAR_TIMES_MATRIX, [c, a]) | (MATRIX_OVER_NUMBER, [a, c]) => {
            let mut out = vec![c.clone()];
            out.extend(numbers_in(a));
            out
        }
        (MATRIX_NEGATION | TRANSPOSE, [a]) => numbers_in(a),
        (MATRIX_POWER, [a, k]) if numeral_exponent(k).is_some() => numbers_in(a),
        _ => Vec::new(),
    }
}

/// The numbers a matrix side divides by, c of A/c, which an `algebra` step
/// asks are not 0 as it asks of a divisor of numbers. None of a side of
/// numbers, whose divisors are its own.
pub fn divisors_in(side: &Node) -> Vec<Node> {
    if !Reader::matrix(side) {
        return Vec::new();
    }
    match (side.notation(), side.children()) {
        (MATRIX_SUM | MATRIX_DIFFERENCE | MATRIX_PRODUCT, [a, b]) => {
            let mut out = divisors_in(a);
            out.extend(divisors_in(b));
            out
        }
        (MATRIX_OVER_NUMBER, [a, c]) => {
            let mut out = divisors_in(a);
            out.push(c.clone());
            out
        }
        (SCALAR_TIMES_MATRIX, [_, a]) | (MATRIX_NEGATION | TRANSPOSE, [a]) => {
            divisors_in(a)
        }
        (MATRIX_POWER, [a, k]) if numeral_exponent(k).is_some() => divisors_in(a),
        _ => Vec::new(),
    }
}

/// The matrix atoms a side of an equation writes, as `Reader::read` takes
/// it apart: each part no sum, difference, negation, product, number times
/// a matrix, matrix over a number, transpose, numeral power, identity, zero
/// matrix or zero vector builds. None of a side of numbers.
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
        (SCALAR_TIMES_MATRIX, [_, a]) | (MATRIX_OVER_NUMBER, [a, _]) => matrix_atoms(a),
        (MATRIX_NEGATION | TRANSPOSE, [a]) => matrix_atoms(a),
        (MATRIX_POWER, [a, k]) if numeral_exponent(k).is_some() => matrix_atoms(a),
        (IDENTITY_MATRIX | ZERO_MATRIX | ZERO_VECTOR, _) => Vec::new(),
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
            .map(<[Atom]>::to_vec)?,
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
/// equation times a number, one of them perhaps times a term on one side,
/// as written or transposed (`METHODS.md`, Matrices). Each equation in turn
/// is the one a term may multiply, each way `WAYS` lists; the numbers the
/// others are taken by solve the remainders' linear equations, as
/// `field::follows` finds them. `line` of each is the equation's place
/// among `given`.
pub fn follows(given: &[Cleared], claim: &Words) -> Option<Vec<MatrixTaken>> {
    if claim.zero() {
        return Some(Vec::new());
    }
    for k in 0..given.len() {
        for way in WAYS {
            if let Some(taken) = follows_from(given, claim, k, way) {
                return Some(taken);
            }
        }
    }
    None
}

/// How the claim is a combination of the given equations with the `k`th
/// the one a term may multiply, taken as `way` says, each other times a
/// number (`follows`); None where it is not one so. `line` of each is the
/// equation's place among `given`.
fn follows_from(
    given: &[Cleared],
    claim: &Words,
    k: usize,
    way: Way,
) -> Option<Vec<MatrixTaken>> {
    let Way { transposed, side } = way;
    let factors: Vec<&Poly> = given.iter().map(|g| &g.factor).collect();
    let given: Vec<Words> = given.iter().map(|g| g.difference.clone()).collect();
    let atoms = atoms_of(given.iter().chain(iter::once(claim)));
    if given[k].zero() {
        return None;
    }
    let held = match transposed {
        true => given[k].transposed(),
        false => given[k].clone(),
    };
    let rest: Vec<usize> = (0..given.len())
        .filter(|&j| j != k && !given[j].zero())
        .collect();
    let columns: Vec<Words> = rest
        .iter()
        .map(|&j| divided(&given[j], &held, side, &atoms).remainder)
        .collect();
    let wanted = divided(claim, &held, side, &atoms).remainder;
    let column_terms: Vec<&IndexMap<Key, Q>> =
        columns.iter().map(|c| &c.terms).collect();
    let numbers = field::solved_by_key(&column_terms, &wanted.terms)?;
    let mut left = claim.clone();
    for (&j, c) in rest.iter().zip(&numbers) {
        left = left.minus(&given[j].scaled(c));
    }
    let Divided {
        quotient,
        remainder,
    } = divided(&left, &held, side, &atoms);
    debug_assert!(remainder.zero(), "the numbers solve the remainders");
    let mut taken: Vec<MatrixTaken> = rest
        .into_iter()
        .zip(numbers)
        .map(|(j, c)| MatrixTaken {
            line: j,
            multiplier: Words::number(&field::constant(c)),
            side: Side::Left,
            cleared: factors[j].clone(),
            transposed: false,
            between: None,
        })
        .collect();
    taken.push(MatrixTaken {
        line: k,
        multiplier: quotient,
        side,
        cleared: factors[k].clone(),
        transposed,
        between: None,
    });
    taken.sort_by_key(|t| t.line);
    taken.retain(|t| !t.multiplier.zero());
    Some(taken)
}
