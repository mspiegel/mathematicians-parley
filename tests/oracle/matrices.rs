//! Claims of `algebra` between matrices (`METHODS.md`, "Matrices"), and
//! their oracle: the claim evaluated at whole-number 3 × 3 matrices.
//!
//! Each cited equation says a letter is a polynomial in A and B, C = P or
//! D = Q, so every cited line holds at any A and B once C and D are worked
//! out from them. A claim made true is a sum of matrices with the cited
//! letters added on one side, one times a matrix term on its left or right
//! and the other times a numeral, and their polynomials in the same places
//! on the other; a claim made false has one product of A and B more on one
//! side. The oracle does not take the construction's word: it works out
//! both sides at three points, A, B and t drawn and C and D computed, and
//! the claim holds where they agree at all three. Products are never
//! reordered on the way, so A·B and B·A stay apart.

use parley::formula::grammar::Grammar;

use super::gen::Drawn;
use super::judge::Verdict;
use super::shared::Random;

/// How `algebra` refuses a claim between matrices that does not follow.
pub const NOT_FOLLOWING: &str = "nor does it follow from what step 1 cites";

/// The size of the matrices the oracle evaluates at.
const SIZE: usize = 3;

type Matrix = [[i128; SIZE]; SIZE];

/// A number multiplying a matrix.
#[derive(Clone, Debug)]
enum Scalar {
    Numeral(i64),
    /// The number letter t.
    T,
}

/// A matrix term as the page writes it.
#[derive(Clone, Debug)]
enum Term {
    Letter(char),
    Identity,
    Scaled(Scalar, Box<Term>),
    Product(Box<Term>, Box<Term>),
    Sum(Box<Term>, Box<Term>),
    Difference(Box<Term>, Box<Term>),
    /// A letter to a numeral power.
    Power(char, u32),
}

/// What the letters are at one point.
struct Point {
    a: Matrix,
    b: Matrix,
    c: Matrix,
    d: Matrix,
    t: i128,
}

fn zero() -> Matrix {
    [[0; SIZE]; SIZE]
}

fn identity() -> Matrix {
    let mut m = zero();
    for (i, row) in m.iter_mut().enumerate() {
        row[i] = 1;
    }
    m
}

fn times(x: &Matrix, y: &Matrix) -> Matrix {
    let mut m = zero();
    for i in 0..SIZE {
        for j in 0..SIZE {
            m[i][j] = (0..SIZE).map(|k| x[i][k] * y[k][j]).sum();
        }
    }
    m
}

fn pointwise(x: &Matrix, y: &Matrix, sign: i128) -> Matrix {
    let mut m = *x;
    for i in 0..SIZE {
        for j in 0..SIZE {
            m[i][j] += sign * y[i][j];
        }
    }
    m
}

fn scaled(c: i128, x: &Matrix) -> Matrix {
    let mut m = *x;
    for row in m.iter_mut() {
        for e in row.iter_mut() {
            *e *= c;
        }
    }
    m
}

/// The value of `term` at `p`.
fn value(term: &Term, p: &Point) -> Matrix {
    match term {
        Term::Letter(x) => letter(*x, p),
        Term::Identity => identity(),
        Term::Scaled(c, x) => {
            let c = match c {
                Scalar::Numeral(n) => i128::from(*n),
                Scalar::T => p.t,
            };
            scaled(c, &value(x, p))
        }
        Term::Product(x, y) => times(&value(x, p), &value(y, p)),
        Term::Sum(x, y) => pointwise(&value(x, p), &value(y, p), 1),
        Term::Difference(x, y) => pointwise(&value(x, p), &value(y, p), -1),
        Term::Power(x, k) => (0..*k).fold(identity(), |m, _| times(&m, &letter(*x, p))),
    }
}

fn letter(x: char, p: &Point) -> Matrix {
    match x {
        'A' => p.a,
        'B' => p.b,
        'C' => p.c,
        _ => p.d,
    }
}

/// How tightly a term binds, for the parentheses it is printed in.
fn level(term: &Term) -> u8 {
    match term {
        Term::Sum(..) | Term::Difference(..) => 1,
        Term::Scaled(..) | Term::Product(..) => 2,
        Term::Letter(_) | Term::Identity | Term::Power(..) => 3,
    }
}

/// `term` printed as the page writes it, in parentheses where it binds
/// less tightly than `at`.
fn printed_at(term: &Term, at: u8) -> String {
    let text = printed(term);
    if level(term) < at {
        format!("({text})")
    } else {
        text
    }
}

fn printed(term: &Term) -> String {
    match term {
        Term::Letter(x) => x.to_string(),
        Term::Identity => "the n × n identity matrix".to_string(),
        Term::Power(x, k) => format!("{x}^{k}"),
        Term::Scaled(c, x) => {
            let c = match c {
                Scalar::Numeral(n) => n.to_string(),
                Scalar::T => "t".to_string(),
            };
            format!("{c} · {}", printed_at(x, 2))
        }
        Term::Product(x, y) => format!("{} · {}", printed_at(x, 2), printed_at(y, 3)),
        Term::Sum(x, y) => format!("{} + {}", printed_at(x, 1), printed_at(y, 2)),
        Term::Difference(x, y) => {
            format!("{} − {}", printed_at(x, 1), printed_at(y, 2))
        }
    }
}

/// A or B.
fn pick(r: &mut Random) -> char {
    if r.below(2) == 0 {
        'A'
    } else {
        'B'
    }
}

/// A matrix with entries from −3 to 3.
fn entries(r: &mut Random) -> Matrix {
    let mut m = zero();
    for row in m.iter_mut() {
        for e in row.iter_mut() {
            *e = r.below(7) as i128 - 3;
        }
    }
    m
}

/// A product of one or two of A and B, a letter twice a power.
fn word(r: &mut Random) -> Term {
    let first = pick(r);
    match r.below(3) {
        0 => Term::Letter(first),
        1 => Term::Power(first, 2 + r.below(2) as u32),
        _ => {
            let second = pick(r);
            if second == first {
                Term::Power(first, 2)
            } else {
                Term::Product(
                    Box::new(Term::Letter(first)),
                    Box::new(Term::Letter(second)),
                )
            }
        }
    }
}

/// A numeral from 2 to 4.
fn numeral(r: &mut Random) -> i64 {
    2 + r.below(3) as i64
}

/// A word, a number times one, or the number letter times one.
fn summand(r: &mut Random) -> Term {
    let w = word(r);
    match r.below(3) {
        0 => w,
        1 => Term::Scaled(Scalar::Numeral(numeral(r)), Box::new(w)),
        _ => Term::Scaled(Scalar::T, Box::new(w)),
    }
}

/// One to three summands, added or subtracted.
fn polynomial(r: &mut Random) -> Term {
    let mut out = summand(r);
    for _ in 0..r.below(3) {
        let next = summand(r);
        out = if r.below(2) == 0 {
            Term::Sum(Box::new(out), Box::new(next))
        } else {
            Term::Difference(Box::new(out), Box::new(next))
        };
    }
    out
}

/// A matrix term to multiply an equation by: a word, or a word less a
/// numeral times the identity.
fn multiplier(r: &mut Random) -> Term {
    let w = word(r);
    if r.below(2) == 0 {
        return w;
    }
    let shift = Term::Scaled(Scalar::Numeral(numeral(r)), Box::new(Term::Identity));
    Term::Difference(Box::new(w), Box::new(shift))
}

/// How an equation is multiplied in a claim.
enum Times {
    Left(Term),
    Right(Term),
    Numeral(i64),
}

/// `side` with `x` added, multiplied as `by` says.
fn added(side: Term, x: Term, by: &Times) -> Term {
    let x = Box::new(x);
    match by {
        Times::Left(m) => Term::Sum(
            Box::new(side),
            Box::new(Term::Product(Box::new(m.clone()), x)),
        ),
        Times::Right(m) => Term::Sum(
            Box::new(side),
            Box::new(Term::Product(x, Box::new(m.clone()))),
        ),
        Times::Numeral(n) if *n < 0 => Term::Difference(
            Box::new(side),
            Box::new(Term::Scaled(Scalar::Numeral(-n), x)),
        ),
        Times::Numeral(n) => Term::Sum(
            Box::new(side),
            Box::new(Term::Scaled(Scalar::Numeral(*n), x)),
        ),
    }
}

/// A point: A and B with entries from −3 to 3, t from −3 to 3, and C and D
/// what the cited lines make them.
fn point(r: &mut Random, cited: &[(char, Term)]) -> Point {
    let mut p = Point {
        a: entries(r),
        b: entries(r),
        c: zero(),
        d: zero(),
        t: r.below(7) as i128 - 3,
    };
    for (x, poly) in cited {
        let v = value(poly, &p);
        match x {
            'C' => p.c = v,
            _ => p.d = v,
        }
    }
    p
}

/// A claim between matrices `algebra` derives from cited equations, or one
/// that does not follow from them.
pub fn claim(r: &mut Random, _g: &Grammar) -> Drawn {
    let count = 1 + r.below(2) as usize;
    let cited: Vec<(char, Term)> = ['C', 'D']
        .into_iter()
        .take(count)
        .map(|x| (x, polynomial(r)))
        .collect();
    let multiplied = r.below(count as u64) as usize;
    let base = polynomial(r);
    let mut left = base.clone();
    let mut right = base;
    for (i, (x, poly)) in cited.iter().enumerate() {
        let by = if i == multiplied {
            let m = multiplier(r);
            if r.below(2) == 0 {
                Times::Left(m)
            } else {
                Times::Right(m)
            }
        } else {
            let n = numeral(r);
            Times::Numeral(if r.below(2) == 0 { n } else { -n })
        };
        left = added(left, Term::Letter(*x), &by);
        right = added(right, poly.clone(), &by);
    }
    if r.below(2) == 0 {
        right = Term::Sum(Box::new(right), Box::new(word(r)));
    }
    let points: Vec<Point> = (0..3).map(|_| point(r, &cited)).collect();
    let holds = points.iter().all(|p| value(&left, p) == value(&right, p));
    let mut header = vec!["let n ∈ ℕ".to_string(), "let t ∈ ℝ".to_string()];
    for x in ['A', 'B'].into_iter().chain(cited.iter().map(|(x, _)| *x)) {
        header.push(format!("let {x} be an n × n matrix over ℝ"));
    }
    let mut labels = Vec::new();
    for (x, poly) in &cited {
        header.push(format!("assume {x} = {}", printed(poly)));
        labels.push(format!("H{}", header.len()));
    }
    let written = format!("{} = {}", printed(&left), printed(&right));
    Drawn {
        header,
        written: written.clone(),
        justification: format!("algebra, from {}", labels.join(", ")),
        verdict: Verdict::Holds(holds),
        shown: written,
    }
}
