//! Whether a `ring algebra` step holds (`METHODS.md`, ring algebra).
//!
//! Each side reads as a sum of words: products of a group's elements and of
//! elements of 𝔽₂[G] the reading does not take apart, each word as
//! `group_algebra` reads one. A word that comes up twice is gone. Nothing
//! commutes. A cited line g·h = k·g says how g moves past h, which leaves k
//! (`Move`), and is used as often as a word asks; two elements that commute
//! are the case where k is h. Any other cited equation is used once,
//! multiplied by a word on the left and the right.
//!
//! The moving ends. An order of the elements is found in which each g is
//! above every element of its k, and lines that allow none are refused
//! (`Moves::chosen`). Taking g·h to k·g then lowers a word in the
//! lexicographic path order on words, each element a function of one
//! argument, and so does cancelling, so no word is met twice.

use std::iter;
use std::slice;

use num_traits::{Signed, ToPrimitive};

use crate::formula::symbol::Symbol;
use crate::formula::{Node, Whole};
use crate::notations::{ELEMENT_IN_RING, RING_ONE, RING_PRODUCT, RING_SUM, RING_ZERO};
use crate::outcome::Route::{self, Built};

use super::field;
use super::group_algebra::{
    group_of, inverse, times, written_out, Power, Reader, Used, Word,
};

/// The most terms a sum is multiplied out to, and the most powers a word
/// may grow to while its elements are moved.
const MOST_TERMS: usize = 1024;
const MOST_POWERS: usize = 256;

/// The most moves one word takes.
const MOST_MOVES: usize = 4096;

/// The most words an equation's are compared with in looking for what it is
/// multiplied by: each place one of its words is laid on the claim's
/// (`multiplied`) asks again whether the claim holds a word.
const MOST_COMPARED: usize = 1 << 22;

/// Words added modulo 2: each stands once, and the empty sum is 0.
#[derive(Clone, Debug, Default)]
pub struct Sum {
    pub words: Vec<Word>,
}

impl Sum {
    fn of(words: impl IntoIterator<Item = Word>) -> Sum {
        let mut out = Sum::default();
        for word in words {
            out.add(word);
        }
        out
    }

    /// Puts one word in, or takes out the one that was there.
    fn add(&mut self, word: Word) {
        match self.words.iter().position(|w| *w == word) {
            Some(at) => {
                self.words.remove(at);
            }
            None => self.words.push(word),
        }
    }

    fn plus(&self, other: &Sum) -> Sum {
        Sum::of(self.words.iter().chain(&other.words).cloned())
    }

    fn is_zero(&self) -> bool {
        self.words.is_empty()
    }

    fn holds(&self, word: &Word) -> bool {
        self.words.contains(word)
    }
}

/// The two sides of an equation, as sums.
#[derive(Clone, Debug)]
pub struct Sides {
    /// Whether the page writes it between elements of the group, rather than
    /// of its ring: what a line that moves elements is.
    pub in_group: bool,
    pub left: Sum,
    pub right: Sum,
}

/// What reads a side as a sum: the reader of a group's products, whose
/// elements stand in the ring as they are.
pub struct SumReader<'a> {
    pub words: Reader<'a>,
}

impl SumReader<'_> {
    /// `node` multiplied out; None past `MOST_TERMS`.
    pub fn sum(&self, node: &Node) -> Option<Sum> {
        match (node.notation(), node.children()) {
            (RING_SUM, [a, b]) => Some(self.sum(a)?.plus(&self.sum(b)?)),
            (RING_PRODUCT, [a, b]) => {
                let (a, b) = (self.sum(a)?, self.sum(b)?);
                if a.words.len() * b.words.len() > MOST_TERMS {
                    return None;
                }
                let products = a
                    .words
                    .iter()
                    .flat_map(|x| b.words.iter().map(|y| times(x, y)));
                Some(Sum::of(products))
            }
            (RING_ONE, _) => Some(Sum::of([Word::new()])),
            (RING_ZERO, _) => Some(Sum::default()),
            (ELEMENT_IN_RING, [g]) => Some(Sum::of([self.words.word(g)])),
            _ => Some(Sum::of([self.words.word(node)])),
        }
    }
}

/// The group of whose ring `node` is an element, as `group_of` finds a
/// group: a sum's or a product's by its parts, where its sort does not say.
pub fn ring_of(node: &Node) -> Option<Symbol> {
    match node.sort().full()? {
        Whole::RingElement(Some(group)) => Some(*group),
        Whole::RingElement(None) => node
            .children()
            .iter()
            .find_map(|part| ring_of(part).or_else(|| group_of(part))),
        _ => None,
    }
}

/// Whether what `power` is a power of is an element of the ring, which need
/// not have an inverse, rather than one of the group.
pub fn of_the_ring(power: &Power) -> bool {
    matches!(power.base.sort().full(), Some(Whole::RingElement(_)))
}

/// Which way a letter's power stands: the element itself or its inverse.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sign {
    Plus,
    Minus,
}

impl Sign {
    /// The sign of a first power, or of an inverse; None of any other.
    fn of_letter(power: &Power) -> Option<Sign> {
        if power.exponent == field::one() {
            return Some(Sign::Plus);
        }
        (power.exponent == field::constant(field::q(-1))).then_some(Sign::Minus)
    }
}

/// How one element moves past another, by a cited equation: `before`·u·`after`
/// is `mover`·`past` and `before`·v·`after` is `becomes`·`mover`, for the
/// equation u = v as `used` reads it.
#[derive(Clone, Debug)]
pub struct Move {
    pub used: Used,
    /// The element, or its inverse.
    pub mover: Power,
    /// What it moves past, an element to the first power.
    pub past: Power,
    /// What it leaves there; `mover` is no part of it.
    pub becomes: Word,
}

/// What a move leaves of the element it passes.
enum Leaves {
    /// That element: the two commute.
    Itself,
    ItsInverse,
    Another,
}

impl Move {
    fn leaves(&self) -> Leaves {
        match self.becomes.as_slice() {
            [one] if *one == self.past => Leaves::Itself,
            [one] if inverse(slice_of(one)) == slice_of(&self.past) => {
                Leaves::ItsInverse
            }
            _ => Leaves::Another,
        }
    }

    /// The move of g that this one, of g⁻¹, says: g⁻¹·h = h·g⁻¹ is
    /// g·h = h·g, multiplied by g on both sides and turned, and
    /// g⁻¹·h = h⁻¹·g⁻¹ is g·h = h⁻¹·g, multiplied by h⁻¹·g and g·h.
    fn by_the_element(self, commute: bool) -> Move {
        let mover = negated(&self.mover);
        let (g, h) = (slice_of(&mover), slice_of(&self.past));
        let (before, after) = match commute {
            true => (g.to_vec(), g.to_vec()),
            false => (times(&inverse(h), g), times(g, h)),
        };
        Move {
            used: Used {
                turned: self.used.turned != commute,
                before: times(&before, &self.used.before),
                after: times(&self.used.after, &after),
                ..self.used
            },
            mover,
            ..self
        }
    }

    /// The two powers p·q side by side with one moved past the other; None
    /// where this says nothing of them, or not of those exponents.
    fn applied(&self, p: &Power, q: &Power) -> Option<Word> {
        if !p.same_element(&self.mover) || !q.same_element(&self.past) {
            return None;
        }
        let many = || p.exponent.constant_value()?.to_integer().to_i64();
        match self.leaves() {
            Leaves::Itself => Some(vec![q.clone(), p.clone()]),
            Leaves::ItsInverse => {
                let q = match many()? % 2 == 0 {
                    true => q.clone(),
                    false => negated(q),
                };
                Some(vec![q, p.clone()])
            }
            // One at a time, and only the way the line says.
            Leaves::Another => {
                let one = self
                    .mover
                    .exponent
                    .constant_value()?
                    .to_integer()
                    .to_i64()?;
                let k = many()?;
                if k.signum() != one {
                    return None;
                }
                let rest = p.with_exponent(field::constant(field::q(k - one)));
                let left = raised(&self.becomes, q)?;
                let rest = (k != one).then_some(rest);
                Some(
                    rest.into_iter()
                        .chain(left)
                        .chain([self.mover.clone()])
                        .collect(),
                )
            }
        }
    }
}

fn slice_of(one: &Power) -> &[Power] {
    slice::from_ref(one)
}

fn negated(power: &Power) -> Power {
    power.with_exponent(power.exponent.scaled(&field::q(-1)))
}

/// `word` to the exponent `like` has; None of a product to an exponent that
/// is no numeral, or past what is written out.
fn raised(word: &[Power], like: &Power) -> Option<Word> {
    if let [one] = word {
        return Some(vec![one.with_exponent(one.exponent.times(&like.exponent))]);
    }
    let k = like.exponent.constant_value()?.to_integer().to_i64()?;
    let many = written_out(k, word.len())?;
    let one = match k < 0 {
        true => inverse(word),
        false => word.to_vec(),
    };
    Some(iter::repeat_n(one, many).flatten().collect())
}

/// The moves an equation between two words says, the ones it says as it is
/// written first: a side g·h of two elements, or their inverses, where the
/// other side is k·g, or h·g where it is g·k. The second is g⁻¹·h = k·g⁻¹.
fn moves_said(cited: usize, equation: &Sides) -> Vec<Move> {
    if !equation.in_group {
        return Vec::new();
    }
    let ([left], [right]) = (
        equation.left.words.as_slice(),
        equation.right.words.as_slice(),
    ) else {
        return Vec::new();
    };
    let read = |turned: bool| match turned {
        false => (left, right),
        true => (right, left),
    };
    let ways = [false, true];
    let to_the_right = ways.into_iter().filter_map(|turned| {
        let (from, to) = read(turned);
        let ([mover, past], Some((last, becomes))) = (from.as_slice(), to.split_last())
        else {
            return None;
        };
        (last == mover)
            .then(|| {
                let line = Used {
                    cited,
                    turned,
                    before: Word::new(),
                    after: Word::new(),
                };
                a_move(line, mover, past, becomes)
            })
            .flatten()
    });
    let to_the_left = ways.into_iter().filter_map(|turned| {
        let (from, to) = read(turned);
        let ([past, mover], Some((first, becomes))) =
            (from.as_slice(), to.split_first())
        else {
            return None;
        };
        (first == mover)
            .then(|| {
                let back = negated(mover);
                let line = Used {
                    cited,
                    turned,
                    before: vec![back.clone()],
                    after: vec![back.clone()],
                };
                a_move(line, &back, past, becomes)
            })
            .flatten()
    });
    to_the_right.chain(to_the_left).collect()
}

/// The move `mover`·`past` = `becomes`·`mover` that `line` says. Where `past`
/// is an inverse h⁻¹, it is the move past h, which leaves k⁻¹. An inverse
/// g⁻¹ that leaves h or h⁻¹ moves as g does, and g is the mover.
fn a_move(line: Used, mover: &Power, past: &Power, becomes: &[Power]) -> Option<Move> {
    let one = past_an_element(line, mover, past, becomes)?;
    Some(match (one.leaves(), Sign::of_letter(&one.mover)?) {
        (Leaves::Another, _) | (_, Sign::Plus) => one,
        (Leaves::Itself, Sign::Minus) => one.by_the_element(true),
        (Leaves::ItsInverse, Sign::Minus) => one.by_the_element(false),
    })
}

/// `a_move`, of the mover as the line has it.
fn past_an_element(
    line: Used,
    mover: &Power,
    past: &Power,
    becomes: &[Power],
) -> Option<Move> {
    Sign::of_letter(mover)?;
    let sign = Sign::of_letter(past)?;
    let free = !becomes.iter().any(|p| p.same_element(mover));
    if mover.same_element(past) || becomes.is_empty() || !free {
        return None;
    }
    if sign == Sign::Plus {
        return Some(Move {
            used: line,
            mover: mover.clone(),
            past: past.clone(),
            becomes: becomes.to_vec(),
        });
    }

    // k⁻¹·(g·h⁻¹)·h = k⁻¹·g and k⁻¹·(k·g)·h = g·h.
    let past = negated(past);
    let becomes = inverse(becomes);
    Some(Move {
        used: Used {
            turned: !line.turned,
            before: times(&becomes, &line.before),
            after: times(&line.after, slice_of(&past)),
            ..line
        },
        mover: mover.clone(),
        past,
        becomes,
    })
}

/// That one element is above another in the order the moves go down in.
struct Above {
    upper: Power,
    lower: Power,
    /// The move that asks for it, by its place among those taken.
    by: usize,
}

/// What the lines of a step say of moving.
enum Chosen {
    Moves(Moves),
    /// Moves no order allows, which could go on for ever.
    Circle(Vec<Move>),
}

/// The moves a step's lines give it.
#[derive(Clone, Debug, Default)]
pub struct Moves {
    taken: Vec<Move>,
}

impl Moves {
    /// A move of each equation that says one, and an order they all go down
    /// in, or those that no order allows. Two elements that commute may move
    /// either way, and take the one the other lines leave open.
    fn chosen(equations: &[Sides]) -> Chosen {
        let said: Vec<Vec<Move>> = equations
            .iter()
            .enumerate()
            .map(|(at, equation)| moves_said(at, equation))
            .collect();
        let commute = |moves: &Vec<Move>| {
            moves.iter().any(|m| matches!(m.leaves(), Leaves::Itself))
        };
        let (either, one_way): (Vec<_>, Vec<_>) = said
            .into_iter()
            .filter(|moves| !moves.is_empty())
            .partition(commute);
        let mut taken: Vec<Move> = Vec::new();
        let mut order: Vec<Above> = Vec::new();
        for ways in one_way.into_iter().chain(either) {
            let free = ways.iter().position(|m| round(&order, m).is_none());
            let Some(at) = free else {
                let first = &ways[0];
                let mut circle: Vec<Move> = round(&order, first)
                    .unwrap_or_default()
                    .into_iter()
                    .map(|by| taken[by].clone())
                    .collect();
                circle.push(first.clone());
                circle.sort_by_key(|m| m.used.cited);
                return Chosen::Circle(circle);
            };
            let one = ways[at].clone();
            order.extend(one.becomes.iter().map(|lower| Above {
                upper: one.mover.clone(),
                lower: lower.clone(),
                by: taken.len(),
            }));
            taken.push(one);
        }
        taken.sort_by_key(|m| m.used.cited);
        Chosen::Moves(Moves { taken })
    }

    fn without(&self, cited: usize) -> Moves {
        let others = self.taken.iter().filter(|m| m.used.cited != cited);
        Moves {
            taken: others.cloned().collect(),
        }
    }

    /// `word` with every element moved past those a line moves it past, the
    /// leftmost first.
    fn word(&self, word: &[Power]) -> Route<Word> {
        let mut word = word.to_vec();
        for _ in 0..MOST_MOVES {
            let next = word.windows(2).enumerate().find_map(|(at, pair)| {
                let moved = self
                    .taken
                    .iter()
                    .find_map(|m| m.applied(&pair[0], &pair[1]));
                moved.map(|between| (at, between))
            });
            let Some((at, between)) = next else {
                return Built(word);
            };
            word = times(&times(&word[..at], &between), &word[at + 2..]);
            if word.len() > MOST_POWERS {
                break;
            }
        }
        Route::no("a product that grows too long as its elements are moved")
    }

    fn sum(&self, sum: &Sum) -> Route<Sum> {
        let mut out = Sum::default();
        for word in &sum.words {
            match self.word(word) {
                Built(word) => out.add(word),
                Route::Declined(why) => return Route::Declined(why),
            }
        }
        Built(out)
    }
}

/// The moves of `order` by which `one` would close a circle, its mover below
/// itself; None where it closes none.
fn round(order: &[Above], one: &Move) -> Option<Vec<usize>> {
    one.becomes
        .iter()
        .find_map(|lower| path(order, lower, &one.mover, &mut Vec::new()))
}

/// The moves that put `from` above `to`, one after another; None where none
/// do. `seen` holds the places of `order` tried.
fn path(
    order: &[Above],
    from: &Power,
    to: &Power,
    seen: &mut Vec<usize>,
) -> Option<Vec<usize>> {
    for (at, link) in order.iter().enumerate() {
        if seen.contains(&at) || !link.upper.same_element(from) {
            continue;
        }
        seen.push(at);
        if link.lower.same_element(to) {
            return Some(vec![link.by]);
        }
        if let Some(mut rest) = path(order, &link.lower, to, seen) {
            rest.insert(0, link.by);
            rest.dedup();
            return Some(rest);
        }
    }
    None
}

/// What `decide` finds.
#[derive(Clone, Debug)]
pub enum Verdict {
    /// The sides are one sum once elements are moved by `moves`, no one of
    /// which could be left out, and by the equation `used`, where there is
    /// one.
    Holds {
        moves: Vec<Move>,
        used: Option<Used>,
    },
    /// Lines that move elements past each other for ever.
    Circle(Vec<Move>),
    /// A product grew past what the method multiplies out.
    TooLong,
    Fails,
}

/// Whether `claim` holds by the equations `cited`.
pub fn decide(claim: &Sides, cited: &[Sides]) -> Verdict {
    let whole = claim.left.plus(&claim.right);
    if whole.is_zero() {
        return Verdict::Holds {
            moves: Vec::new(),
            used: None,
        };
    }
    let moves = match Moves::chosen(cited) {
        Chosen::Moves(moves) => moves,
        Chosen::Circle(circle) => return Verdict::Circle(circle),
    };
    let mut too_long = false;
    let equations = iter::once(None).chain((0..cited.len()).map(Some));
    for once in equations {
        let rest = match once {
            Some(at) => moves.without(at),
            None => moves.clone(),
        };
        let equation = once.map(|at| (at, &cited[at]));
        match made_by(&whole, &rest, equation) {
            Built(Made::Zero(used)) => return needed(&whole, rest, equation, used),
            Built(Made::Not) => {}
            Route::Declined(_) => too_long = true,
        }
    }
    match too_long {
        true => Verdict::TooLong,
        false => Verdict::Fails,
    }
}

/// The moves with those the claim does not need left out.
fn needed(
    whole: &Sum,
    mut moves: Moves,
    equation: Option<(usize, &Sides)>,
    mut used: Option<Used>,
) -> Verdict {
    for cited in moves.taken.iter().map(|m| m.used.cited).collect::<Vec<_>>() {
        let fewer = moves.without(cited);
        if let Built(Made::Zero(still)) = made_by(whole, &fewer, equation) {
            (moves, used) = (fewer, still);
        }
    }
    Verdict::Holds {
        moves: moves.taken,
        used,
    }
}

/// What the sum of a claim's two sides comes to.
enum Made {
    /// 0, by the equation used where there is one.
    Zero(Option<Used>),
    Not,
}

/// Whether `whole` comes to 0 by `moves`, or to `equation` multiplied by a
/// word on each side.
fn made_by(
    whole: &Sum,
    moves: &Moves,
    equation: Option<(usize, &Sides)>,
) -> Route<Made> {
    let claim = match moves.sum(whole) {
        Built(claim) => claim,
        Route::Declined(why) => return Route::Declined(why),
    };
    let Some((cited, sides)) = equation else {
        return Built(match claim.is_zero() {
            true => Made::Zero(None),
            false => Made::Not,
        });
    };
    let said = match moves.sum(&sides.left.plus(&sides.right)) {
        Built(said) => said,
        Route::Declined(why) => return Route::Declined(why),
    };
    match multiplied(&said, &claim, moves) {
        Built(Some(Between { before, after })) => Built(Made::Zero(Some(Used {
            cited,
            turned: false,
            before,
            after,
        }))),
        Built(None) => Built(Made::Not),
        Route::Declined(why) => Route::Declined(why),
    }
}

/// The words an equation is multiplied by.
struct Between {
    before: Word,
    after: Word,
}

/// The words p and q with p·`said`·q = `claim`, the shortest found; None
/// where none are. One word of `said` is laid on each place of each word of
/// `claim`, which leaves p before it and q after it, and the rest is held
/// to. Each is taken as it is left and with its elements moved. Declined
/// where that is more than `MOST_COMPARED`.
fn multiplied(said: &Sum, claim: &Sum, moves: &Moves) -> Route<Option<Between>> {
    let longest = said.words.iter().max_by_key(|w| w.len());
    let same = said.words.len() == claim.words.len();
    let Some(laid) = longest.filter(|_| same) else {
        return Built(None);
    };
    let laid = in_letters(laid);
    let claimed: Vec<Word> = claim.words.iter().map(|w| in_letters(w)).collect();
    let places: usize = claimed.iter().map(|w| w.len() + 1).sum();
    let compared = places
        .saturating_mul(laid.len() + 1)
        .saturating_mul(claim.words.len());
    if compared > MOST_COMPARED {
        return Route::no("an equation of more terms than are laid on the claim's");
    }
    let makes = |by: &Between| {
        said.words.iter().all(|w| {
            let product = times(&times(&by.before, w), &by.after);
            matches!(moves.word(&product), Built(w) if claim.holds(&w))
        })
    };
    let mut found: Vec<Between> = Vec::new();
    for wanted in &claimed {
        for at in 0..=wanted.len() {
            for from in 0..=laid.len() {
                let before = taken_off_the_end(&wanted[..at], &laid[..from]);
                let after = taken_off_the_front(&wanted[at..], &laid[from..]);
                let (Some(before), Some(after)) = (before, after) else {
                    continue;
                };
                let by = Between { before, after };
                if !makes(&by) {
                    continue;
                }
                // y⁻¹·z·a·z·y is a, where a moved past y and z inverts them.
                let short = match (moves.word(&by.before), moves.word(&by.after)) {
                    (Built(before), Built(after)) => Some(Between { before, after }),
                    _ => None,
                };
                found.extend(short.filter(|short| makes(short)));
                found.push(by);
            }
        }
    }
    let shortest = found
        .into_iter()
        .min_by_key(|b| b.before.len() + b.after.len());
    Built(shortest)
}

/// A word with each power to a small numeral as many first powers, and each
/// of an element of the ring, whose factors the page writes out, whatever
/// the numeral.
fn in_letters(word: &[Power]) -> Word {
    word.iter()
        .flat_map(|p| {
            let k = p
                .exponent
                .constant_value()
                .and_then(|k| k.to_integer().to_i64());
            let many = k.and_then(|k| match of_the_ring(p) {
                true => usize::try_from(k).ok().map(|many| (k, many)),
                false => written_out(k, 1).map(|many| (k, many)),
            });
            match many {
                None => vec![p.clone()],
                Some((k, many)) => {
                    let one = p.with_exponent(field::constant(field::q(k.signum())));
                    vec![one; many]
                }
            }
        })
        .collect()
}

/// Whether `power` can be taken off beside `there`: an element of the ring,
/// which has no inverse, only where as many of it stand there.
fn there_to_take(there: Option<&Power>, power: &Power) -> bool {
    if !of_the_ring(power) {
        return true;
    }
    there.is_some_and(|q| {
        let left = q.exponent.plus(&negated(power).exponent);
        q.same_element(power) && left.constant_value().is_some_and(|k| !k.is_negative())
    })
}

/// p with p·`part` = `whole`; None where an element of the ring in `part` is
/// not there to be taken off.
fn taken_off_the_end(whole: &[Power], part: &[Power]) -> Option<Word> {
    let mut left = times(whole, &[]);
    for p in part.iter().rev() {
        if !there_to_take(left.last(), p) {
            return None;
        }
        left = times(&left, &[negated(p)]);
    }
    Some(left)
}

/// q with `part`·q = `whole`, as `taken_off_the_end`.
fn taken_off_the_front(whole: &[Power], part: &[Power]) -> Option<Word> {
    let mut left = times(whole, &[]);
    for p in part {
        if !there_to_take(left.first(), p) {
            return None;
        }
        left = times(&[negated(p)], &left);
    }
    Some(left)
}
