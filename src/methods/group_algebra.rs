//! Whether a `group algebra` step holds (`METHODS.md`, group algebra).
//!
//! Each side reads as a word: powers of the group's elements, multiplied in
//! the order written. Brackets are dropped, the identity is the empty word,
//! an inverse is the word turned round with each exponent negated, and
//! neighbouring powers of one element are one power, so that g·g⁻¹ is
//! nothing. Nothing commutes. Two sides that are one word are equal in every
//! group. Two that are not are equal where a cited equation u = v makes
//! them so by being multiplied on the left and the right: the sides are
//! P·u·Q and P·v·Q, which is to say that the claim's quotient, left·right⁻¹,
//! is P·(u·v⁻¹)·P⁻¹. Whether two words are so related is decided by turning
//! one round the other (`conjugators`), so P and Q are found or there are
//! none.

use std::iter;

use indexmap::IndexMap;
use num_traits::ToPrimitive;

use crate::formula::symbol::Symbol;
use crate::formula::{Node, Whole};
use crate::notations::{GROUP_INVERSE, GROUP_OPERATION, GROUP_POWER};
use crate::term::{FloatLabels, Rpn};

use super::field::{self, Poly};
use super::terms::{term_of_node, Targets};

/// The most factors a power of a product is written out to: (a·b)² is
/// a·b·a·b, and a power past this stands as it is written.
const WRITTEN_OUT: usize = 64;

/// How many times a product of `factors` factors is written out for its
/// power k, or its inverse for a negative one; None past `WRITTEN_OUT`.
pub fn written_out(k: i64, factors: usize) -> Option<usize> {
    let times = usize::try_from(k.unsigned_abs()).ok()?;
    (times.checked_mul(factors)? <= WRITTEN_OUT).then_some(times)
}

/// What a power is a power of.
#[derive(Clone, Debug, PartialEq)]
enum Element {
    /// One the reading does not take apart, by its spelling.
    Atom(Rpn),
    /// A product raised to an exponent that writes no numeral, by its word.
    Product(Word),
}

/// A power of an element.
#[derive(Clone, Debug)]
pub struct Power {
    /// The element as the page writes it.
    pub base: Node,
    /// What it is, by which two are one.
    element: Element,
    /// Its exponent, a polynomial with whole coefficients in what the page
    /// writes in exponents; never nought in a word that is `reduced`.
    pub exponent: Poly,
}

impl PartialEq for Power {
    fn eq(&self, other: &Power) -> bool {
        self.element == other.element && self.exponent == other.exponent
    }
}

impl Power {
    /// Whether the two are powers of one element.
    pub fn same_element(&self, other: &Power) -> bool {
        self.element == other.element
    }

    /// A power of the same element, to another exponent.
    pub fn with_exponent(&self, exponent: Poly) -> Power {
        Power {
            exponent,
            ..self.clone()
        }
    }

    /// The factors of a product to a numeral, the product written out as
    /// many times; None of any other power.
    fn factors(&self) -> Option<Word> {
        let Element::Product(word) = &self.element else {
            return None;
        };
        let k = self.exponent.constant_value()?.to_integer().to_i64()?;
        let times = written_out(k, word.len())?;
        let one = match k < 0 {
            true => inverse(word),
            false => word.clone(),
        };
        Some(iter::repeat_n(one, times).flatten().collect())
    }
}

/// Powers multiplied in the order they stand, no two neighbours of one
/// element; the empty word is the identity.
pub type Word = Vec<Power>;

/// A cited equation used in an equation between words: the claim's sides
/// are `before`·u·`after` and `before`·v·`after`, for the equation u = v
/// read from the side `turned` says.
#[derive(Clone, Debug)]
pub struct Used {
    /// The equation, by its place among those cited.
    pub cited: usize,
    /// Whether it is read from its right side, as v = u.
    pub turned: bool,
    pub before: Word,
    pub after: Word,
}

/// What `decide` finds.
#[derive(Clone, Debug)]
pub enum Verdict {
    /// The two sides are one word.
    Identity,
    /// They are made one by a cited equation.
    By(Used),
    /// They are neither.
    Fails,
}

/// Two sides of an equation, as words.
#[derive(Clone, Debug)]
pub struct Sides {
    pub left: Word,
    pub right: Word,
}

/// The group whose element `node` is. A letter's sort names it, and the sort
/// of a product, an inverse or a power says only that it is a group's
/// element: it is one of the group its parts are elements of.
pub fn group_of(node: &Node) -> Option<Symbol> {
    match (node.notation(), node.children()) {
        (GROUP_OPERATION, [a, b]) => group_of(a).or_else(|| group_of(b)),
        (GROUP_INVERSE, [a]) | (GROUP_POWER, [a, _]) => group_of(a),
        _ => match node.sort().full()? {
            Whole::GroupElement(group) => *group,
            _ => None,
        },
    }
}

/// What reads a side as a word.
pub struct Reader<'a> {
    pub targets: &'a Targets,
    /// The letter of the group's identity.
    pub identity: &'a str,
}

impl Reader<'_> {
    pub fn word(&self, node: &Node) -> Word {
        match (node.notation(), node.children()) {
            (GROUP_OPERATION, [a, b]) => times(&self.word(a), &self.word(b)),
            (GROUP_INVERSE, [a]) => inverse(&self.word(a)),
            (GROUP_POWER, [base, exponent]) => self.power(node, base, exponent),
            _ if node.is_name() && node.text() == self.identity => Word::new(),
            _ => vec![self.element(node, field::one())],
        }
    }

    /// A power: of a power, one with the exponents multiplied, whatever
    /// that is a power of; of the identity, the identity; and of a product, a power of that product,
    /// which `put` writes out where the exponent is a numeral.
    fn power(&self, node: &Node, base: &Node, exponent: &Node) -> Word {
        let Some(mut by) = self.exponent(exponent) else {
            return vec![self.element(node, field::one())];
        };
        let mut base = base;
        while let (GROUP_POWER, [inner, exponent]) = (base.notation(), base.children())
        {
            let Some(times) = self.exponent(exponent) else {
                break;
            };
            by = by.times(&times);
            base = inner;
        }
        let word = self.word(base);
        reduced(match word.as_slice() {
            [] => None,
            [one] => Some(Power {
                exponent: one.exponent.times(&by),
                ..one.clone()
            }),
            _ => Some(Power {
                base: base.clone(),
                element: Element::Product(word),
                exponent: by,
            }),
        })
    }

    fn element(&self, node: &Node, exponent: Poly) -> Power {
        let labels = FloatLabels::new(IndexMap::new());
        Power {
            base: node.clone(),
            element: Element::Atom(term_of_node(node, self.targets).rpn(&labels)),
            exponent,
        }
    }

    fn exponent(&self, node: &Node) -> Option<Poly> {
        let labels = FloatLabels::new(IndexMap::new());
        field::whole_polynomial(&term_of_node(node, self.targets), &labels)
    }
}

/// `powers` with neighbours of one element put together, those whose
/// exponents come to nought taken out, and a product to a numeral written
/// out.
fn reduced(powers: impl IntoIterator<Item = Power>) -> Word {
    let mut out = Word::new();
    for p in powers {
        put(&mut out, p);
    }
    out
}

/// Puts one power after a word that is `reduced`, which it stays.
fn put(word: &mut Word, mut p: Power) {
    if let Some(last) = word.pop_if(|last| last.element == p.element) {
        p.exponent = last.exponent.plus(&p.exponent);
    }
    if p.exponent.zero() {
        return;
    }
    match p.factors() {
        Some(factors) => factors.into_iter().for_each(|f| put(word, f)),
        None => word.push(p),
    }
}

pub fn times(one: &[Power], other: &[Power]) -> Word {
    reduced(one.iter().chain(other).cloned())
}

pub fn inverse(word: &[Power]) -> Word {
    let turned = word.iter().rev().map(|p| Power {
        exponent: p.exponent.scaled(&field::q(-1)),
        ..p.clone()
    });
    turned.collect()
}

/// A word as C·core·C⁻¹, where `core` opens and ends on powers of two
/// elements, or is one power, or nothing.
struct Cored {
    around: Word,
    core: Word,
}

fn cored(word: &[Power]) -> Cored {
    let mut around = Word::new();
    let mut core = word.to_vec();
    while core.len() > 1
        && core.first().map(|p| &p.element) == core.last().map(|p| &p.element)
    {
        // w = p⁻¹·(p·w·p⁻¹)·p, p the last power, which joins the first.
        let last = [core[core.len() - 1].clone()];
        core = times(&times(&last, &core), &inverse(&last));
        around = times(&around, &inverse(&last));
    }
    Cored { around, core }
}

/// Each P with P·`word`·P⁻¹ = `wanted`, for every way the one's core turns
/// round to the other's, the front of it taken to the back and the back of
/// it to the front: none where the two are no conjugates.
fn conjugators(word: &[Power], wanted: &[Power]) -> Vec<Word> {
    let (ours, theirs) = (cored(word), cored(wanted));
    if ours.core.is_empty() || ours.core.len() != theirs.core.len() {
        return Vec::new();
    }
    (0..ours.core.len())
        .filter(|&at| {
            let (front, back) = ours.core.split_at(at);
            back.iter().chain(front).eq(theirs.core.iter())
        })
        .flat_map(|at| {
            let (front, back) = ours.core.split_at(at);
            [inverse(front), back.to_vec()].map(|turn| {
                let inner = times(&turn, &inverse(&ours.around));
                times(&theirs.around, &inner)
            })
        })
        .collect()
}

/// Whether `claim` holds in every group, or by one of the equations `cited`,
/// the first that makes it hold, with the shortest multipliers found.
pub fn decide(claim: &Sides, cited: &[Sides]) -> Verdict {
    if claim.left == claim.right {
        return Verdict::Identity;
    }
    let wanted = times(&claim.left, &inverse(&claim.right));
    for (at, equation) in cited.iter().enumerate() {
        let mut found: Vec<Used> = Vec::new();
        for turned in [false, true] {
            let (from, to) = match turned {
                false => (&equation.left, &equation.right),
                true => (&equation.right, &equation.left),
            };
            let quotient = times(from, &inverse(to));
            for before in conjugators(&quotient, &wanted) {
                let after =
                    times(&inverse(from), &times(&inverse(&before), &claim.left));
                found.push(Used {
                    cited: at,
                    turned,
                    before,
                    after,
                });
            }
        }
        let shortest = found
            .into_iter()
            .min_by_key(|u| u.before.len() + u.after.len());
        if let Some(used) = shortest {
            return Verdict::By(used);
        }
    }
    Verdict::Fails
}
