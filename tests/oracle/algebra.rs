//! Claims for `algebra`: an expression in letters set equal to what it
//! expands to, or to that with one coefficient moved. The oracle is the
//! test's own expansion to a polynomial, which shares no code with the
//! normaliser; two sides are one claim exactly when they expand alike
//! (`METHODS.md`, algebra: with no cited equation, `L − R` normalises to 0).

use std::cmp::Reverse;
use std::collections::BTreeMap;

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

use parley::formula::grammar::Grammar;

use crate::gen::{made, term, Drawn, Expr};
use crate::judge::Verdict;
use crate::shared::Random;

/// The letters a claim is written in, each said real by a `let` line.
pub const LETTERS: [&str; 3] = ["x", "y", "z"];

/// A product of letters, each with its power, in the order of `LETTERS`.
pub type Monomial = Vec<(&'static str, u32)>;

/// A polynomial: each monomial with its coefficient, none of them 0.
pub type Poly = BTreeMap<Monomial, BigRational>;

pub fn constant(c: BigRational) -> Poly {
    let mut p = Poly::new();
    if !c.is_zero() {
        p.insert(Vec::new(), c);
    }
    p
}

pub fn sum(a: &Poly, b: &Poly, sign: i32) -> Poly {
    let mut out = a.clone();
    for (m, c) in b {
        let c = if sign < 0 { -c.clone() } else { c.clone() };
        let total = out.get(m).cloned().unwrap_or_else(BigRational::zero) + c;
        if total.is_zero() {
            out.remove(m);
        } else {
            out.insert(m.clone(), total);
        }
    }
    out
}

pub fn times(a: &Poly, b: &Poly) -> Poly {
    let mut out = Poly::new();
    for (ma, ca) in a {
        for (mb, cb) in b {
            let mut powers: BTreeMap<&'static str, u32> = BTreeMap::new();
            for (x, k) in ma.iter().chain(mb) {
                *powers.entry(x).or_default() += k;
            }
            let m: Monomial = LETTERS
                .iter()
                .filter_map(|x| powers.get(x).map(|k| (*x, *k)))
                .collect();
            out = sum(&out, &BTreeMap::from([(m, ca * cb)]), 1);
        }
    }
    out
}

/// What an expression expands to: letters, numerals, sums, products,
/// whole powers, and division by a numeral other than 0, which is all a
/// drawn expression holds.
fn expanded(e: &Expr) -> Poly {
    match e {
        Expr::Num(n) => constant(BigRational::from_integer(n.clone())),
        Expr::Letter(x) => BTreeMap::from([(vec![(*x, 1)], BigRational::one())]),
        Expr::Neg(a) => sum(&Poly::new(), &expanded(a), -1),
        Expr::Add(a, b) => sum(&expanded(a), &expanded(b), 1),
        Expr::Sub(a, b) => sum(&expanded(a), &expanded(b), -1),
        Expr::Mul(a, b) => times(&expanded(a), &expanded(b)),
        Expr::Div(a, b) => {
            let Expr::Num(d) = &**b else {
                unreachable!("an algebra claim divides only by a numeral")
            };
            let scale = constant(BigRational::new(BigInt::one(), d.clone()));
            times(&expanded(a), &scale)
        }
        Expr::Pow(a, k) => {
            let base = expanded(a);
            (0..*k).fold(constant(BigRational::one()), |acc, _| times(&acc, &base))
        }
        Expr::Mod(..) => unreachable!("an algebra claim holds no remainder"),
    }
}

/// The value of a term with no letter in it; None where it has one.
fn closed(e: &Expr) -> Option<BigRational> {
    let mut seen = Vec::new();
    letters_in(e, &mut seen);
    seen.is_empty().then(|| at(&expanded(e), &BTreeMap::new()))
}

/// Whether the one membership rule puts `e` in ℕ (`READERS.md`): a numeral
/// above 0, a term a cited equation puts beside one (`in_n`, x of `x = 2`
/// and −z of `−z = 2`), and their sums, products and powers.
fn positive_by_rule(e: &Expr, in_n: &[&Expr]) -> bool {
    if let Some(v) = closed(e) {
        return v.is_integer() && v.is_positive();
    }
    if in_n.contains(&e) {
        return true;
    }
    match e {
        Expr::Add(a, b) | Expr::Mul(a, b) => {
            positive_by_rule(a, in_n) && positive_by_rule(b, in_n)
        }
        Expr::Pow(a, _) => positive_by_rule(a, in_n),
        _ => false,
    }
}

/// Whether a divisor goes without a line saying it is not 0 (`SYNTAX.md`,
/// a membership is said once): numerals whose value is not 0, a positive
/// integer by the rule, or a product, a quotient, a negation or a power
/// whose parts are each not 0 so. `z + 3` where a cited line says z = 1;
/// not `5 + x` where it says x = −1, which puts x in ℤ alone.
fn apart_by_rule(e: &Expr, in_n: &[&Expr]) -> bool {
    if let Some(v) = closed(e) {
        return !v.is_zero();
    }
    positive_by_rule(e, in_n)
        || match e {
            Expr::Mul(a, b) | Expr::Div(a, b) => {
                apart_by_rule(a, in_n) && apart_by_rule(b, in_n)
            }
            Expr::Neg(a) | Expr::Pow(a, _) => apart_by_rule(a, in_n),
            _ => false,
        }
}

/// A small numeral, 1 to 5, or of either sign where `signed`.
pub fn small(r: &mut Random, signed: bool) -> BigInt {
    let n = BigInt::from(1 + r.below(5));
    if signed && r.below(3) == 0 {
        -n
    } else {
        n
    }
}

/// An expression in the letters, at most `depth` deep.
fn drawn(r: &mut Random, depth: u32) -> Expr {
    if depth == 0 || r.below(4) == 0 {
        return match r.below(3) {
            0 => Expr::Num(small(r, true)),
            _ => Expr::Letter(LETTERS[r.below(3) as usize]),
        };
    }
    let sub = |r: &mut Random| Box::new(drawn(r, depth - 1));
    match r.below(7) {
        0 => Expr::Neg(sub(r)),
        1 | 2 => Expr::Add(sub(r), sub(r)),
        3 => Expr::Sub(sub(r), sub(r)),
        4 => Expr::Mul(sub(r), sub(r)),
        5 => Expr::Pow(sub(r), 2 + r.below(2) as i32),
        _ => Expr::Div(sub(r), Box::new(Expr::Num(small(r, false) + 1))),
    }
}

pub fn letters_in(e: &Expr, out: &mut Vec<&'static str>) {
    match e {
        Expr::Letter(x) => {
            if !out.contains(x) {
                out.push(x);
            }
        }
        Expr::Num(_) => {}
        Expr::Neg(a) | Expr::Pow(a, _) => letters_in(a, out),
        Expr::Add(a, b)
        | Expr::Sub(a, b)
        | Expr::Mul(a, b)
        | Expr::Div(a, b)
        | Expr::Mod(a, b) => {
            letters_in(a, out);
            letters_in(b, out);
        }
    }
}

/// A polynomial written out: its terms by degree, highest first, each a
/// coefficient and its letters; a coefficient of 1 is not written, nor a
/// power of 1.
pub fn written_out(p: &Poly) -> Expr {
    let mut terms: Vec<(&Monomial, &BigRational)> = p.iter().collect();
    terms.sort_by_key(|(m, _)| Reverse(m.iter().map(|(_, k)| k).sum::<u32>()));
    let mut out: Option<Expr> = None;
    for (m, c) in terms {
        let size = c.abs();
        let mut product: Option<Expr> = None;
        for (x, k) in m {
            let factor = if *k == 1 {
                Expr::Letter(x)
            } else {
                Expr::Pow(Box::new(Expr::Letter(x)), *k as i32)
            };
            product = Some(match product {
                None => factor,
                Some(p) => Expr::Mul(Box::new(p), Box::new(factor)),
            });
        }
        let coefficient = if size.is_integer() {
            Expr::Num(size.to_integer())
        } else {
            Expr::Div(
                Box::new(Expr::Num(size.numer().clone())),
                Box::new(Expr::Num(size.denom().clone())),
            )
        };
        let term = match product {
            None => coefficient,
            Some(p) if size.is_one() => p,
            Some(p) => Expr::Mul(Box::new(coefficient), Box::new(p)),
        };
        out = Some(match (out, c.is_negative()) {
            (None, false) => term,
            (None, true) => Expr::Neg(Box::new(term)),
            (Some(o), false) => Expr::Add(Box::new(o), Box::new(term)),
            (Some(o), true) => Expr::Sub(Box::new(o), Box::new(term)),
        });
    }
    out.unwrap_or(Expr::Num(BigInt::zero()))
}

/// The value of a polynomial at a point, each letter a whole number.
pub fn at(p: &Poly, point: &BTreeMap<&'static str, BigInt>) -> BigRational {
    p.iter()
        .map(|(m, c)| {
            m.iter().fold(c.clone(), |acc, (x, k)| {
                acc * BigRational::from_integer(point[x].pow(*k))
            })
        })
        .sum()
}

/// An expression that is not a constant once expanded, in `letters` alone
/// where they are given.
fn not_constant(
    r: &mut Random,
    depth: u32,
    letters: Option<&[&'static str]>,
) -> (Expr, Poly) {
    loop {
        let e = drawn(r, depth);
        let p = expanded(&e);
        let mut seen = Vec::new();
        letters_in(&e, &mut seen);
        let within = letters.is_none_or(|l| seen.iter().all(|x| l.contains(x)));
        if within && p.keys().any(|m| !m.is_empty()) {
            return (e, p);
        }
    }
}

/// How `algebra` refuses a claim that does not follow from what it cites,
/// and one that multiplies two cited equations by a term.
pub const NOT_ONE_STEP: &str =
    "added and subtracted with at most one equation multiplied by a term";

/// A claim `algebra` derives from cited equations (`METHODS.md`, algebra:
/// `L − R` is a sum of the cited `lᵢ − rᵢ`, each times a polynomial, at
/// most one of which has a letter in it), or one that cannot follow.
///
/// Each cited equation says what a polynomial is at a point p of whole
/// numbers, so all of them hold at p. A claim made true is a polynomial
/// with the cited polynomials added on one side, one times a polynomial and
/// the other times a numeral, and their values on the other; a claim made
/// false is that one more, which fails at p while every cited line holds
/// there, so nothing it cites gives it.
///
/// Where both are multiplied by a term, the first by one in x and y and the
/// second by one in z, the claim is not one step: the two polynomials share
/// no letter, so neither multiplier is a number plus a multiple of the
/// other equation, and no sum with one multiplier a number makes the claim.
pub fn derived(r: &mut Random, g: &Grammar) -> Drawn {
    let point: BTreeMap<&'static str, BigInt> = LETTERS
        .iter()
        .map(|x| (*x, BigInt::from(r.below(7)) - 3))
        .collect();
    // The first equation in x and y, the second in z alone, so that neither
    // follows from the other and a step citing both uses both.
    let cited = 1 + r.below(2) as usize;
    let mut equations: Vec<(Expr, Poly, BigRational)> = Vec::new();
    for i in 0..cited {
        let letters: &[&'static str] = if i == 0 { &["x", "y"] } else { &["z"] };
        let (e, p) = not_constant(r, 2, Some(letters));
        let value = at(&p, &point);
        equations.push((e, p, value));
    }
    // Which equation a term multiplies, or both.
    let multiplied = r.below(cited as u64 + 1) as usize;
    let both = cited == 2 && multiplied == 2;
    let base = expanded(&drawn(r, 2));
    let mut left = base.clone();
    let mut right = base;
    for (i, (_, p, value)) in equations.iter().enumerate() {
        // With two cited, a multiplier is in its own equation's letters: one
        // the other equation divides would make that one the first's
        // multiple, and the claim would follow from the first alone.
        let own: &[&'static str] = if i == 0 { &["x", "y"] } else { &["z"] };
        let factor = if i == multiplied.min(cited - 1) || both {
            not_constant(r, 1, (cited == 2).then_some(own)).1
        } else {
            constant(BigRational::from_integer(small(r, true)))
        };
        left = sum(&left, &times(&factor, p), 1);
        right = sum(&right, &times(&factor, &constant(value.clone())), 1);
    }
    let holds = both || r.below(2) == 0;
    if !holds {
        right = sum(&right, &constant(BigRational::one()), 1);
    }
    let (left, right) = (written_out(&left), written_out(&right));
    let mut letters = Vec::new();
    letters_in(&left, &mut letters);
    letters_in(&right, &mut letters);
    for (e, _, _) in &equations {
        letters_in(e, &mut letters);
    }
    letters.sort_by_key(|x| LETTERS.iter().position(|l| l == x));
    let mut header: Vec<String> =
        letters.iter().map(|x| format!("let {x} ∈ ℝ")).collect();
    let mut labels = Vec::new();
    for (e, _, value) in &equations {
        let value = written_out(&constant(value.clone()));
        let node = made(g, "_ = _", vec![term(g, e), term(g, &value)]);
        header.push(format!("assume {}", g.print(&node)));
        labels.push(format!("H{}", header.len()));
    }
    let node = made(g, "_ = _", vec![term(g, &left), term(g, &right)]);
    Drawn {
        header,
        written: g.print(&node),
        justification: format!("algebra, from {}", labels.join(", ")),
        verdict: if both {
            Verdict::Refused(vec![NOT_ONE_STEP])
        } else {
            Verdict::Holds(holds)
        },
        shown: format!(
            "{left:?} = {right:?}, from {:?} at {point:?}",
            equations
                .iter()
                .map(|(e, _, v)| format!("{e:?} = {v}"))
                .collect::<Vec<_>>()
        ),
    }
}

/// A claim of `algebra`'s that divides by a term in the letters, which a
/// line assumes is not 0 and the step's `requires` line cites
/// (`METHODS.md`, algebra: every denominator is nonzero, and a step that
/// divides writes the condition), unless the one membership rule shows it
/// not 0 from the cited equations (`apart_by_rule`).
///
/// As in [`derived`], the claim is a polynomial with up to two cited
/// equations added, one times a polynomial and the other times a numeral,
/// and their values at p; made false, it is one more. Its two sides are
/// then each divided by the term, or each divided with a polynomial added,
/// or the right side is multiplied by the term and divided by it again: a
/// division of both sides is not a second thing the step does, and two
/// equations stay one step. The term is not 0 at p, so a claim made false
/// fails there.
pub fn divided(r: &mut Random, g: &Grammar) -> Drawn {
    let point: BTreeMap<&'static str, BigInt> = LETTERS
        .iter()
        .map(|x| (*x, BigInt::from(r.below(7)) - 3))
        .collect();
    // As in `derived`: the first in x and y, the second in z, each
    // multiplier in its own equation's letters where two are cited.
    let cited = r.below(3) as usize;
    let own = |i: usize| -> &'static [&'static str] {
        if i == 0 {
            &["x", "y"]
        } else {
            &["z"]
        }
    };
    let mut equations: Vec<(Expr, Poly, BigRational)> = Vec::new();
    for i in 0..cited {
        let (e, p) = not_constant(r, 2, Some(own(i)));
        let value = at(&p, &point);
        equations.push((e, p, value));
    }
    let (divisor, _) = loop {
        let (e, p) = not_constant(r, 1, None);
        if !at(&p, &point).is_zero() {
            break (e, p);
        }
    };
    let base = expanded(&drawn(r, 2));
    let mut left = base.clone();
    let mut right = base;
    let multiplied = r.below(cited.max(1) as u64) as usize;
    for (i, (_, p, value)) in equations.iter().enumerate() {
        let factor = if i == multiplied {
            not_constant(r, 1, (cited == 2).then(|| own(i))).1
        } else {
            constant(BigRational::from_integer(small(r, true)))
        };
        left = sum(&left, &times(&factor, p), 1);
        right = sum(&right, &times(&factor, &constant(value.clone())), 1);
    }
    let holds = r.below(2) == 0;
    if !holds {
        right = sum(&right, &constant(BigRational::one()), 1);
    }
    let (left, right) = (written_out(&left), written_out(&right));
    let over = |e: Expr| Expr::Div(Box::new(e), Box::new(divisor.clone()));
    let (left, right) = match r.below(3) {
        0 => (over(left), over(right)),
        1 => {
            let beside = written_out(&expanded(&drawn(r, 1)));
            (
                Expr::Add(Box::new(over(left)), Box::new(beside.clone())),
                Expr::Add(Box::new(over(right)), Box::new(beside)),
            )
        }
        _ => (
            left,
            over(Expr::Mul(Box::new(right), Box::new(divisor.clone()))),
        ),
    };
    let mut letters = Vec::new();
    letters_in(&left, &mut letters);
    letters_in(&right, &mut letters);
    for (e, _, _) in &equations {
        letters_in(e, &mut letters);
    }
    letters.sort_by_key(|x| LETTERS.iter().position(|l| l == x));
    let mut header: Vec<String> =
        letters.iter().map(|x| format!("let {x} ∈ ℝ")).collect();
    let mut labels = Vec::new();
    for (e, _, value) in &equations {
        let value = written_out(&constant(value.clone()));
        let node = made(g, "_ = _", vec![term(g, e), term(g, &value)]);
        header.push(format!("assume {}", g.print(&node)));
        labels.push(format!("H{}", header.len()));
    }
    let cites = if labels.is_empty() {
        String::new()
    } else {
        format!(", from {}", labels.join(", "))
    };
    // A divisor the one membership rule shows not 0 from the cited lines
    // needs no line saying so, and one would do no work (`apart_by_rule`).
    // Any other divisor's line is assumed and required.
    let in_n: Vec<&Expr> = equations
        .iter()
        .filter(|(_, _, v)| v.is_integer() && v.is_positive())
        .map(|(e, _, _)| e)
        .collect();
    let mut justification = format!("algebra{cites}");
    if !apart_by_rule(&divisor, &in_n) {
        let apart = g.print(&made(
            g,
            "_ ≠ _",
            vec![term(g, &divisor), term(g, &Expr::Num(BigInt::zero()))],
        ));
        header.push(format!("assume {apart}"));
        justification
            .push_str(&format!("\n    requires {apart}: from H{}", header.len()));
    }
    let node = made(g, "_ = _", vec![term(g, &left), term(g, &right)]);
    Drawn {
        header: header.clone(),
        written: g.print(&node),
        justification,
        verdict: Verdict::Holds(holds),
        shown: format!(
            "{left:?} = {right:?}, from {:?} at {point:?}",
            equations
                .iter()
                .map(|(e, _, v)| format!("{e:?} = {v}"))
                .collect::<Vec<_>>()
        ),
    }
}

/// An identity of `algebra`'s, or one coefficient away from one.
pub fn claim(r: &mut Random, g: &Grammar) -> Drawn {
    let left = loop {
        let e = drawn(r, 3);
        let mut seen = Vec::new();
        letters_in(&e, &mut seen);
        if !seen.is_empty() {
            break e;
        }
    };
    let mut right_poly = expanded(&left);
    if r.below(2) == 0 {
        // One term's coefficient moved by one, or a term added.
        let keys: Vec<Monomial> = right_poly.keys().cloned().collect();
        let moved = if keys.is_empty() || r.below(3) == 0 {
            vec![(LETTERS[r.below(3) as usize], 1)]
        } else {
            keys[r.below(keys.len() as u64) as usize].clone()
        };
        right_poly = sum(
            &right_poly,
            &BTreeMap::from([(moved, BigRational::one())]),
            1,
        );
    }
    let right = written_out(&right_poly);
    let (left, right) = if r.below(4) == 0 {
        (right, left)
    } else {
        (left, right)
    };
    let mut letters = Vec::new();
    letters_in(&left, &mut letters);
    letters_in(&right, &mut letters);
    letters.sort_by_key(|x| LETTERS.iter().position(|l| l == x));
    let verdict = Verdict::Holds(expanded(&left) == expanded(&right));
    let node = made(g, "_ = _", vec![term(g, &left), term(g, &right)]);
    Drawn {
        header: letters.iter().map(|x| format!("let {x} ∈ ℝ")).collect(),
        written: g.print(&node),
        justification: "algebra".to_string(),
        verdict,
        shown: format!("{left:?} = {right:?}"),
    }
}
