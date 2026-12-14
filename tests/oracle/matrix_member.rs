//! Claims of `membership` in a set of matrices (`METHODS.md`, membership,
//! "Sets of matrices"), and their oracle: what each atom's line says its
//! entries are, carried up the term.
//!
//! Every claim is written over one header: an n × n matrix A over ℂ and R
//! over ℝ, a map B from {0, …, n} into the n × n matrices over ℂ, and
//! number letters s ∈ ℝ, t ∈ ℂ, k ∈ {0, …, n} and j ∈ ℤ. A term is built
//! from A, R, B(k), B(j) and the identity and zero matrices by a sum, a
//! difference, a product, a number times a matrix, a power and an
//! adjugate, and claimed in the n × n matrices over ℝ or over ℂ.
//!
//! The oracle reads the header alone: A and B(k) are complex, R, the
//! identity and the zero matrix real; B(j) is in no set a line shows,
//! j not being in B's domain by anything said. A sum, a difference and a
//! product have the wider entries of their parts; a number times a matrix
//! the wider of the number's and the matrix's, a numeral and s being real
//! and t complex; a power's exponent is a numeral or k, in ℕ₀, or j, which
//! no line puts there; and adj(X) has X's entries. The claim holds where
//! the term's entries are shown and lie in the set's.

use parley::formula::grammar::Grammar;

use super::gen::Drawn;
use super::judge::Verdict;
use super::shared::Random;

/// How `membership` refuses a claim the cited lines do not show.
pub const NOT_BUILT: &str = "is not built from what step 1 cites";

/// What a term's entries are shown to be by the lines of the header.
#[derive(Clone, Copy, PartialEq, PartialOrd, Debug)]
enum Entries {
    Real,
    Complex,
}

/// A number multiplying a matrix.
#[derive(Clone, Copy, Debug)]
enum Scalar {
    Numeral(u64),
    /// s ∈ ℝ.
    S,
    /// t ∈ ℂ.
    T,
}

/// An exponent of a power.
#[derive(Clone, Copy, Debug)]
enum Exponent {
    Numeral(u64),
    /// k ∈ {0, …, n}, in ℕ₀.
    K,
    /// j ∈ ℤ, which no line puts in ℕ₀.
    J,
}

/// A matrix term as the page writes it.
#[derive(Clone, Debug)]
enum Term {
    /// A over ℂ.
    A,
    /// R over ℝ.
    R,
    /// B(k), k in B's domain.
    ValueAtK,
    /// B(j), j in no line's domain of B.
    ValueAtJ,
    Identity,
    Zero,
    Sum(Box<Term>, Box<Term>),
    Difference(Box<Term>, Box<Term>),
    Product(Box<Term>, Box<Term>),
    Scaled(Scalar, Box<Term>),
    Power(Box<Term>, Exponent),
    Adjugate(Box<Term>),
}

/// What the header shows `term`'s entries are; None where it shows none.
fn entries(term: &Term) -> Option<Entries> {
    let wider = |a: &Term, b: &Term| -> Option<Entries> {
        let (x, y) = (entries(a)?, entries(b)?);
        Some(if x > y { x } else { y })
    };
    match term {
        Term::A | Term::ValueAtK => Some(Entries::Complex),
        Term::R | Term::Identity | Term::Zero => Some(Entries::Real),
        Term::ValueAtJ => None,
        Term::Sum(a, b) | Term::Difference(a, b) | Term::Product(a, b) => wider(a, b),
        Term::Scaled(c, a) => {
            let own = entries(a)?;
            Some(match c {
                Scalar::T => Entries::Complex,
                Scalar::Numeral(_) | Scalar::S => own,
            })
        }
        Term::Power(a, e) => match e {
            Exponent::J => None,
            Exponent::Numeral(_) | Exponent::K => entries(a),
        },
        Term::Adjugate(a) => entries(a),
    }
}

/// Whether `term` writes B(k) or B(j), so that the claim cites B's type
/// and k's line.
fn values(term: &Term) -> bool {
    match term {
        Term::ValueAtK | Term::ValueAtJ => true,
        Term::A | Term::R | Term::Identity | Term::Zero => false,
        Term::Sum(a, b) | Term::Difference(a, b) | Term::Product(a, b) => {
            values(a) || values(b)
        }
        Term::Scaled(_, a) | Term::Power(a, _) | Term::Adjugate(a) => values(a),
    }
}

/// How tightly a term binds, for the parentheses it is printed in.
fn level(term: &Term) -> u8 {
    match term {
        Term::Sum(..) | Term::Difference(..) => 1,
        Term::Scaled(..) | Term::Product(..) => 2,
        _ => 3,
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
        Term::A => "A".to_string(),
        Term::R => "R".to_string(),
        Term::ValueAtK => "B(k)".to_string(),
        Term::ValueAtJ => "B(j)".to_string(),
        Term::Identity => "the n × n identity matrix".to_string(),
        Term::Zero => "the n × n zero matrix".to_string(),
        Term::Sum(a, b) => format!("{} + {}", printed_at(a, 1), printed_at(b, 2)),
        Term::Difference(a, b) => {
            format!("{} − {}", printed_at(a, 1), printed_at(b, 2))
        }
        Term::Product(a, b) => format!("{} · {}", printed_at(a, 2), printed_at(b, 3)),
        Term::Scaled(c, a) => {
            let c = match c {
                Scalar::Numeral(n) => n.to_string(),
                Scalar::S => "s".to_string(),
                Scalar::T => "t".to_string(),
            };
            format!("{c} · {}", printed_at(a, 3))
        }
        Term::Power(a, e) => {
            let e = match e {
                Exponent::Numeral(n) => n.to_string(),
                Exponent::K => "k".to_string(),
                Exponent::J => "j".to_string(),
            };
            format!("{}^{e}", printed_at(a, 4))
        }
        Term::Adjugate(a) => format!("adj({})", printed(a)),
    }
}

/// A matrix the header names: A and R most often, B(j) and the identity
/// and zero matrices least.
fn atom(r: &mut Random) -> Term {
    match r.below(10) {
        0..=2 => Term::A,
        3..=5 => Term::R,
        6 | 7 => Term::ValueAtK,
        8 => Term::ValueAtJ,
        _ => {
            if r.below(2) == 0 {
                Term::Identity
            } else {
                Term::Zero
            }
        }
    }
}

/// A term `depth` operations deep at most.
fn term(r: &mut Random, depth: u32) -> Term {
    if depth == 0 || r.below(3) == 0 {
        return atom(r);
    }
    let inner = |r: &mut Random| Box::new(term(r, depth - 1));
    match r.below(6) {
        0 => Term::Sum(inner(r), inner(r)),
        1 => Term::Difference(inner(r), inner(r)),
        2 => Term::Product(inner(r), inner(r)),
        3 => {
            let c = match r.below(3) {
                0 => Scalar::Numeral(2 + r.below(3)),
                1 => Scalar::S,
                _ => Scalar::T,
            };
            Term::Scaled(c, inner(r))
        }
        4 => {
            let e = match r.below(4) {
                0 | 1 => Exponent::Numeral(2 + r.below(2)),
                2 => Exponent::K,
                _ => Exponent::J,
            };
            // A power of a letter, so that a power reads without
            // parentheses as the page writes A^k.
            let base = if r.below(2) == 0 { Term::A } else { Term::R };
            Term::Power(Box::new(base), e)
        }
        _ => Term::Adjugate(inner(r)),
    }
}

/// A term of matrices claimed in the n × n matrices over ℝ or over ℂ.
pub fn claim(r: &mut Random, _g: &Grammar) -> Drawn {
    let t = term(r, 3);
    let set = if r.below(2) == 0 {
        Entries::Real
    } else {
        Entries::Complex
    };
    let holds = entries(&t).is_some_and(|own| own <= set);
    let header = vec![
        "let n ∈ ℕ".to_string(),
        "let s ∈ ℝ".to_string(),
        "let t ∈ ℂ".to_string(),
        "let k ∈ {0, …, n}".to_string(),
        "let j ∈ ℤ".to_string(),
        "let A be an n × n matrix over ℂ".to_string(),
        "let R be an n × n matrix over ℝ".to_string(),
        "let B : {0, …, n} → the n × n matrices over ℂ".to_string(),
    ];
    let over = match set {
        Entries::Real => "ℝ",
        Entries::Complex => "ℂ",
    };
    let written = format!("{} ∈ the n × n matrices over {over}", printed(&t));
    let justification = match values(&t) {
        // B's type, and k's line for k in B's domain, as a step citing a
        // function's type cites what puts its argument in the domain.
        true => "membership, from H4, H8".to_string(),
        false => "membership".to_string(),
    };
    Drawn {
        header,
        written: written.clone(),
        justification,
        verdict: Verdict::Holds(holds),
        shown: written,
    }
}
