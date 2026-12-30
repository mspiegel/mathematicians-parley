//! Whether two statements write one term in one form: what a citation's
//! item says once its letters are given, and the line it proves.
//!
//! The two are compared node by node. Where they part, the place is
//! reported if it is one of the forms the writer chooses: a count taken in
//! ℕ or in ℕ∞, a whole number taken to ℕ or not, a term cast to one type or
//! another. Any other parting, a sentence the item says otherwise than the
//! line, is no question of form and is not reported.

use super::super::sets::{is_same_function, is_univ};
use std::collections::{BTreeMap, BTreeSet};
use std::mem;

use indexmap::IndexMap;

use super::bridges::BridgeModule;
use super::term::{Arg, BoundForm, CountForm, LeanType, Op, Source, Term, TermKind};
use crate::lean::casts;
use crate::lean::casts::NUMERAL_CASTS;
use crate::lean::sets::SAME_FUNCTION;
use crate::lean::templates::Num;

/// One place two statements write a term in different forms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FormDifference {
    /// A count, `ncard` in one and `encard` in the other, of one set as each
    /// writes it, which may differ inside in form.
    Count {
        item: CountForm,
        line: CountForm,
        item_set: Term,
        line_set: Term,
    },
    /// A whole number taken to ℕ, `n.toNat`, in one and not the other:
    /// `term` is n, as the side without the `toNat` writes it.
    ToNat { in_item: bool, term: Term },
    /// A term cast to a type in one and not, or to another, in the other.
    Cast {
        item: Option<LeanType>,
        line: Option<LeanType>,
    },
}

impl FormDifference {
    /// What differs, in words.
    pub fn describe(&self) -> String {
        let count = |f: &CountForm| match f {
            CountForm::Natural => "a natural number (ncard)",
            CountForm::Extended => "in ℕ∞ (encard)",
        };
        let cast = |t: &Option<LeanType>| match t {
            Some(t) => format!("cast to {}", t.text()),
            None => "not cast".to_string(),
        };
        match self {
            FormDifference::Count { item, line, .. } => format!(
                "a count the item writes {} and the line {}",
                count(item),
                count(line)
            ),
            FormDifference::ToNat { in_item: true, .. } => {
                "a whole number the item takes to ℕ (.toNat) and the line does not"
                    .to_string()
            }
            FormDifference::ToNat { in_item: false, .. } => {
                "a whole number the line takes to ℕ (.toNat) and the item does not"
                    .to_string()
            }
            FormDifference::Cast { item, line } => format!(
                "a term the item writes {} and the line {}",
                cast(item),
                cast(line)
            ),
        }
    }
}

/// Every place the item's statement and the line write one term in
/// different forms; none where they agree. A cast is first taken down onto
/// the parts of what it casts on both sides, as `push_cast` takes it:
/// `((a - b : ℤ) : ℚ)` and `(a : ℚ) - (b : ℚ)` are one form, which Lean
/// moves between by that one tactic, and only a difference it leaves is a
/// form the writer chose. A relation one side states in a narrower type
/// than the other, sin(a + b) = … over ℂ cited by a line in ℝ, or an item
/// in ℤ cited by a row of a calculation in ℚ, is compared cast up to the
/// wider, as `exact_mod_cast` takes the one to the other.
///
/// `widen` gives the constant that is a library function at another type,
/// `Complex.cos` of `Real.cos` at ℂ (`Templates::same_function_at`): a
/// cast of the function's value is the function of the cast argument.
pub fn differences(item: &Term, line: &Term, widen: &Widen) -> Vec<FormDifference> {
    let mut out = Vec::new();
    let read = read_for_comparison(item, line, widen);
    compare(&read.item, &read.line, &mut out);
    out
}

/// A cited item's statement and the line citing it, each read as
/// `differences` compares them.
struct ReadForComparison {
    item: Term,
    line: Term,
}

/// The two read as `differences` compares them: each as Lean's notations
/// unfold, `a > b` as `b < a`, so that one relation written the two ways is
/// compared side by side; casts pushed down; a relation of natural numbers
/// cast up read in ℕ (`in_naturals`); and the narrower cast up to the wider.
fn read_for_comparison(item: &Term, line: &Term, widen: &Widen) -> ReadForComparison {
    let (item, line) = (unfolded(item), unfolded(line));
    let (item, line) = (pushed(&item, widen), pushed(&line, widen));
    let (item, line) = (in_naturals(&item), in_naturals(&line));
    let line = lifted(&line, &item, widen).unwrap_or(line);
    let item = lifted(&item, &line, widen).unwrap_or(item);
    ReadForComparison { item, line }
}

/// A relation between natural numbers cast to one type, `(a : ℤ) ≤ (b :
/// ℤ)` or `(a : ℕ∞) = (1 : ℕ∞)`, as the relation in ℕ itself, `a ≤ b`,
/// which `norm_cast` takes it to (`Nat.cast_le`, `Nat.cast_inj`); any
/// other term as it is.
fn in_naturals(term: &Term) -> Term {
    if let TermKind::Infix { op, lhs, rhs } = &bare(term).kind {
        if term.ty == Some(LeanType::Prop) {
            if let (Some(l), Some(r)) = (natural_side(lhs), natural_side(rhs)) {
                return Term::of(
                    TermKind::Infix {
                        op: *op,
                        lhs: Box::new(l),
                        rhs: Box::new(r),
                    },
                    LeanType::Prop,
                );
            }
        }
    }
    term.clone()
}

/// A side of a relation as a natural number, where it is one cast up: a
/// natural number cast, a numeral, or a sum or product of those, `(a : ℤ) *
/// (b : ℤ)` as `a * b`, which `Nat.cast_add` and `Nat.cast_mul` take it to.
/// None for any other term.
fn natural_side(t: &Term) -> Option<Term> {
    match &bare(t).kind {
        TermKind::Cast { inner, .. } if inner.ty == Some(LeanType::Num(Num::Nat)) => {
            Some((**inner).clone())
        }
        TermKind::Numeral(d) => Some(Term::of(
            TermKind::Numeral(d.clone()),
            LeanType::Num(Num::Nat),
        )),
        TermKind::Infix { op, lhs, rhs } if matches!(op.symbol, "+" | "*") => {
            let (l, r) = (natural_side(lhs)?, natural_side(rhs)?);
            Some(Term::of(
                TermKind::Infix {
                    op: *op,
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                },
                LeanType::Num(Num::Nat),
            ))
        }
        _ => None,
    }
}

/// An equation with its sides swapped; any other term as it is.
pub fn turned(term: &Term) -> Term {
    match &bare(term).kind {
        TermKind::Infix { op, lhs, rhs } => Term {
            kind: TermKind::Infix {
                op: *op,
                lhs: rhs.clone(),
                rhs: lhs.clone(),
            },
            ty: term.ty.clone(),
        },
        _ => term.clone(),
    }
}

/// The term with each count in ℕ∞ of one of the sets, `S.encard`, written
/// as its count in ℕ cast up, `(S.ncard : ℕ∞)`: what rewriting by
/// `Set.Finite.cast_ncard_eq` backwards makes of it.
pub fn with_natural_counts(term: &Term, sets: &[Term]) -> Term {
    let mut out = term.clone();
    if let TermKind::Count {
        set,
        form: CountForm::Extended,
    } = &term.kind
    {
        if sets.iter().any(|s| alike(s, set)) {
            let natural = Term::of(
                TermKind::Count {
                    set: set.clone(),
                    form: CountForm::Natural,
                },
                LeanType::Num(Num::Nat),
            );
            return Term::of(
                TermKind::Cast {
                    inner: Box::new(natural),
                    to: LeanType::ENat,
                },
                LeanType::ENat,
            );
        }
    }
    for child in out.children_mut() {
        *child = with_natural_counts(child, sets);
    }
    out
}

/// The term with each integer power to one of the exponents, `a ^ e` of an
/// `e` in ℤ, written as the natural power to its `toNat`, `a ^ e.toNat`:
/// what rewriting by `parley_zpow_toNat`, each exponent's `0 ≤ e` given,
/// makes of it. An integer power of a natural number cast up, `a ^ (k :
/// ℤ)`, is the natural power `a ^ k`, as `zpow_natCast` rewrites it.
pub fn with_natural_powers(term: &Term, exponents: &[Term]) -> Term {
    let mut out = term.clone();
    if let TermKind::Infix { op, lhs, rhs } = &mut out.kind {
        if let Some(k) = natural_cast_up(rhs).filter(|_| *op == Op::POWER) {
            **lhs = with_natural_powers(lhs, exponents);
            **rhs = k;
            return out;
        }
        if *op == Op::POWER
            && rhs.ty == Some(LeanType::Num(Num::Int))
            && exponents.iter().any(|e| alike(e, rhs))
        {
            let natural =
                Term::of(TermKind::ToNat(rhs.clone()), LeanType::Num(Num::Nat));
            **lhs = with_natural_powers(lhs, exponents);
            **rhs = natural;
            return out;
        }
    }
    for child in out.children_mut() {
        *child = with_natural_powers(child, exponents);
    }
    out
}

/// The term written in ℤ where it is built of integers alone: a numeral,
/// an integer or a natural number cast up, joined by +, − and ·, and
/// powers to natural exponents, `2 ^ e.toNat * (Rat.den x : ℤ)` of `(2 : ℚ)
/// ^ e.toNat * ((Rat.den x : ℤ) : ℚ)`. None where some part is no integer.
pub fn at_integers(term: &Term) -> Option<Term> {
    let int = LeanType::Num(Num::Int);
    let at = |kind: TermKind| Term {
        kind,
        ty: Some(int.clone()),
    };
    match &term.kind {
        TermKind::Paren(x) => at_integers(x),
        TermKind::Numeral(digits) if !digits.contains('.') => {
            Some(at(TermKind::Numeral(digits.clone())))
        }
        TermKind::Cast { inner, .. } => match inner.ty {
            Some(LeanType::Num(Num::Int)) => Some((**inner).clone()),
            Some(LeanType::Num(Num::Nat)) => Some(at(TermKind::Cast {
                inner: inner.clone(),
                to: int.clone(),
            })),
            _ => at_integers(inner),
        },
        TermKind::Infix { op, lhs, rhs } if *op == Op::POWER => {
            (rhs.ty == Some(LeanType::Num(Num::Nat))).then_some(())?;
            Some(at(TermKind::Infix {
                op: *op,
                lhs: Box::new(at_integers(lhs)?),
                rhs: rhs.clone(),
            }))
        }
        TermKind::Infix { op, lhs, rhs }
            if [Op::PLUS, Op::MINUS, Op::TIMES].contains(op) =>
        {
            Some(at(TermKind::Infix {
                op: *op,
                lhs: Box::new(at_integers(lhs)?),
                rhs: Box::new(at_integers(rhs)?),
            }))
        }
        _ if term.ty == Some(int.clone()) => Some(term.clone()),
        _ if term.ty == Some(LeanType::Num(Num::Nat)) => Some(at(TermKind::Cast {
            inner: Box::new(term.clone()),
            to: int.clone(),
        })),
        _ => None,
    }
}

/// An integer power inside a sum or product over a set whose exponent names
/// the letter the sum runs by: `y ^ (k - 1 + 1)` in
/// `∑ k ∈ Finset.Icc 1 (m + 1), …`. Its exponent is at least 0 only where
/// the letter is in the set, which a step can say only of every k in it.
#[derive(Clone, Debug)]
pub struct BoundPower {
    pub letter: String,
    pub letter_ty: LeanType,
    /// What the letter runs over, as the sum writes it.
    pub over: Term,
    /// The power, as written.
    pub power: Term,
    pub base: Term,
    pub exponent: Term,
}

/// Each integer power in a term that stands inside a sum or product and
/// whose exponent names the letter it runs by (`BoundPower`).
pub fn bound_integer_powers(term: &Term) -> Vec<BoundPower> {
    let mut out = Vec::new();
    if let TermKind::Bound {
        form: BoundForm::BigOp { set, .. },
        letter,
        letter_ty,
        body,
    } = &term.kind
    {
        for t in body.walk() {
            let TermKind::Infix { op, lhs, rhs } = &t.kind else {
                continue;
            };
            let names_letter = rhs
                .walk()
                .iter()
                .any(|p| matches!(&p.kind, TermKind::Letter(l) if l == letter));
            if *op == Op::POWER
                && rhs.ty == Some(LeanType::Num(Num::Int))
                && names_letter
            {
                out.push(BoundPower {
                    letter: letter.clone(),
                    letter_ty: letter_ty.clone(),
                    over: (**set).clone(),
                    power: t.clone(),
                    base: (**lhs).clone(),
                    exponent: (**rhs).clone(),
                });
            }
        }
    }
    for child in children(term) {
        out.extend(bound_integer_powers(child));
    }
    out
}

/// The natural number k of an exponent `(k : ℤ)`; None of any other.
fn natural_cast_up(exponent: &Term) -> Option<Term> {
    match &bare(exponent).kind {
        TermKind::Cast { inner, to }
            if *to == LeanType::Num(Num::Int)
                && inner.ty == Some(LeanType::Num(Num::Nat)) =>
        {
            Some((**inner).clone())
        }
        _ => None,
    }
}

/// Whether a term holds an integer power of a natural number cast up,
/// `a ^ (k : ℤ)`.
pub fn casts_natural_exponent(term: &Term) -> bool {
    if let TermKind::Infix { op, rhs, .. } = &term.kind {
        if *op == Op::POWER && natural_cast_up(rhs).is_some() {
            return true;
        }
    }
    children(term).into_iter().any(casts_natural_exponent)
}

/// The rewrites that take each `0` or `1` Lean writes cast up, `((1 : ℤ) :
/// ℚ)`, to the numeral in its own type: an identity element the checker
/// dropped, `1 / 1`, stands so where a function applied puts a numeral in
/// for a letter it casts, `(fun k => 1 / (k : ℚ)) 1`, and `div_one` meets
/// it only once the cast is gone.
pub fn cast_unit_lemmas(term: &Term) -> Vec<&'static str> {
    let mut out: Vec<&'static str> = term
        .walk()
        .iter()
        .filter_map(|n| {
            let TermKind::Cast { inner, .. } = &n.kind else {
                return None;
            };
            let TermKind::Numeral(digits) = &bare(inner).kind else {
                return None;
            };
            let Some(LeanType::Num(from)) = inner.ty.as_ref() else {
                return None;
            };
            NUMERAL_CASTS
                .iter()
                .find(|(n, d, _)| n == from && d == digits)
                .map(|(_, _, lemma)| *lemma)
        })
        .collect();
    out.sort_unstable();
    out.dedup();
    out
}

/// The term with each intersection that is one of its two sets taken as that
/// set, everywhere, as `simp only` with the lemmas put in `by` takes it:
/// `D ∩ D` by `Set.inter_self`, and `D ∩ Set.univ` by `Set.inter_univ`. The
/// writer writes the domain of functions combined at each point as the
/// common part of theirs (`Writer::the_domain`), and an item's function
/// letter by the set its `let` types it on, so the two write one set two
/// ways where the functions combined share a domain, or one is on all of ℝ.
fn with_intersections_dropped(term: &Term, by: &mut Vec<&'static str>) -> Term {
    let mut out = term.clone();
    for child in out.children_mut() {
        *child = with_intersections_dropped(child, by);
    }
    let TermKind::Infix { op, lhs, rhs } = &out.kind else {
        return out;
    };
    if op.symbol != "∩" {
        return out;
    }
    let (kept, lemma) = if bare(lhs).text() == bare(rhs).text() {
        (lhs, "Set.inter_self")
    } else if is_univ(bare(rhs)) {
        (lhs, "Set.inter_univ")
    } else if is_univ(bare(lhs)) {
        (rhs, "Set.univ_inter")
    } else {
        return out;
    };
    if !by.contains(&lemma) {
        by.push(lemma);
    }
    bare(kept).clone()
}

/// The lemmas that make the two one term by taking each `D ∩ D` and `D ∩
/// Set.univ` in them as `D`, where they are one so, as Lean compares terms:
/// `(0 : ℝ)` and a `0` of ℝ are one, however each is printed. None where
/// they are not, or hold no such intersection.
pub fn one_once_intersected(a: &Term, b: &Term) -> Option<Vec<&'static str>> {
    let mut by = Vec::new();
    let [a, b] = [a, b].map(|t| with_intersections_dropped(t, &mut by));
    (!by.is_empty() && one_term_once_set(&a, &b, &Values::new())).then_some(by)
}

/// The term with each identity element the rewrites `lemmas` drop taken
/// out, everywhere, as `simp only` with them takes it: `x - 0` as `x` by
/// `sub_zero`, `0 + x` as `x` by `zero_add`, and so for `add_zero`,
/// `mul_one`, `one_mul`, `div_one` and `pow_one`.
pub fn with_identities_dropped(term: &Term, lemmas: &[&str]) -> Term {
    let mut out = term.clone();
    for child in out.children_mut() {
        *child = with_identities_dropped(child, lemmas);
    }
    let is = |t: &Term, digits: &str| matches!(&bare(t).kind, TermKind::Numeral(d) if d == digits);
    if let TermKind::Infix { op, lhs, rhs } = &out.kind {
        let kept = match op.symbol {
            "+" if lemmas.contains(&"add_zero") && is(rhs, "0") => Some(lhs),
            "+" if lemmas.contains(&"zero_add") && is(lhs, "0") => Some(rhs),
            "-" if lemmas.contains(&"sub_zero") && is(rhs, "0") => Some(lhs),
            "*" if lemmas.contains(&"mul_one") && is(rhs, "1") => Some(lhs),
            "*" if lemmas.contains(&"one_mul") && is(lhs, "1") => Some(rhs),
            "/" if lemmas.contains(&"div_one") && is(rhs, "1") => Some(lhs),
            _ if *op == Op::POWER && lemmas.contains(&"pow_one") && is(rhs, "1") => {
                Some(lhs)
            }
            _ => None,
        };
        if let Some(kept) = kept {
            return (**kept).clone();
        }
    }
    out
}

/// The exponents of the integer powers in a term, `e` of each `a ^ e` with
/// `e` in ℤ.
pub fn integer_exponents(term: &Term) -> Vec<Term> {
    let mut out = Vec::new();
    if let TermKind::Infix { op, rhs, .. } = &term.kind {
        if *op == Op::POWER && rhs.ty == Some(LeanType::Num(Num::Int)) {
            out.push((**rhs).clone());
        }
    }
    for child in children(term) {
        out.extend(integer_exponents(child));
    }
    out
}

/// The constant that is a library function at another type.
pub type Widen<'a> = dyn Fn(&str, Num) -> Option<super::term::ConstRef> + 'a;

/// The relation with its sides cast up to the type the other's are in,
/// where both are one relation and the other's is wider, or both the
/// negation of one; None where they are not.
fn lifted(narrow: &Term, other: &Term, widen: &Widen) -> Option<Term> {
    if let (TermKind::Not(n), TermKind::Not(o)) =
        (&bare(narrow).kind, &bare(other).kind)
    {
        return lifted(n, o, widen).map(|t| Term {
            kind: TermKind::Not(Box::new(t)),
            ty: narrow.ty.clone(),
        });
    }
    // Two statements joined alike, `a ∨ b` beside `c ∨ d`: each part cast up
    // beside its own, the parts already in the other's type kept.
    if let (
        TermKind::Infix {
            op: b,
            lhs: nl,
            rhs: nr,
        },
        TermKind::Infix {
            op: a,
            lhs: ol,
            rhs: or,
        },
    ) = (&bare(narrow).kind, &bare(other).kind)
    {
        if a == b && matches!(a.symbol, "∧" | "∨" | "↔" | "→") {
            let (l, r) = (lifted(nl, ol, widen), lifted(nr, or, widen));
            if l.is_none() && r.is_none() {
                return None;
            }
            return Some(Term {
                kind: TermKind::Infix {
                    op: *b,
                    lhs: Box::new(l.unwrap_or_else(|| (**nl).clone())),
                    rhs: Box::new(r.unwrap_or_else(|| (**nr).clone())),
                },
                ty: narrow.ty.clone(),
            });
        }
    }
    let (
        TermKind::Infix { op: b, lhs, rhs },
        TermKind::Infix {
            op: a,
            lhs: other_lhs,
            ..
        },
    ) = (&bare(narrow).kind, &bare(other).kind)
    else {
        return None;
    };
    let (Some(LeanType::Num(wide)), Some(LeanType::Num(own))) =
        (&other_lhs.ty, &lhs.ty)
    else {
        return None;
    };
    if a != b || own >= wide {
        return None;
    }
    let to = LeanType::Num(*wide);
    Some(Term {
        kind: TermKind::Infix {
            op: *b,
            lhs: Box::new(pushed(&cast_down(lhs, &to, widen), widen)),
            rhs: Box::new(pushed(&cast_down(rhs, &to, widen), widen)),
        },
        ty: narrow.ty.clone(),
    })
}

/// The term with every cast taken down as far as `push_cast` takes it.
fn pushed(term: &Term, widen: &Widen) -> Term {
    let mut out = match &term.kind {
        TermKind::Cast { inner, to } => cast_down(inner, to, widen),
        // A map given by its values applied, `(fun x => t) a`, is t at a,
        // as Lean reads it.
        TermKind::App { head, args, .. } => match (&bare(head).kind, args.as_slice()) {
            (
                TermKind::Quantified {
                    quant: super::term::Quant::Fun,
                    letter,
                    body,
                    ..
                },
                [Arg::Explicit(a)],
            ) => {
                let given = BTreeMap::from([(letter.clone(), a.clone())]);
                return pushed(&body.substituted(&given), widen);
            }
            _ => term.clone(),
        },
        // A numeral taken to ℕ is the numeral, `(3 : ℤ).toNat` 3, and a
        // natural number cast to ℤ and taken back is itself.
        TermKind::ToNat(inner) => match &bare(inner).kind {
            TermKind::Numeral(digits) => Term {
                kind: TermKind::Numeral(digits.clone()),
                ty: Some(LeanType::Num(Num::Nat)),
            },
            TermKind::Cast { inner: x, .. }
                if x.ty == Some(LeanType::Num(Num::Nat)) =>
            {
                (**x).clone()
            }
            _ => term.clone(),
        },
        _ => term.clone(),
    };
    for child in out.children_mut() {
        *child = pushed(child, widen);
    }
    out
}

/// `(x : to)` with the cast taken onto x's parts: a numeral is written at
/// `to`; a cast of a cast is one cast; through + · and ^ (onto the base),
/// through − and negation outside ℕ, whose subtraction stops at 0, through
/// / in a field, whose division is exact, and through a library function
/// that has a form at `to`.
fn cast_down(inner: &Term, to: &LeanType, widen: &Widen) -> Term {
    let at = |kind: TermKind| Term {
        kind,
        ty: Some(to.clone()),
    };
    let cast = |x: &Term| match x.ty.as_ref() == Some(to) {
        true => x.clone(),
        false => at(TermKind::Cast {
            inner: Box::new(x.clone()),
            to: to.clone(),
        }),
    };
    let from = inner.ty.as_ref();
    let natural = matches!(from, Some(LeanType::Num(Num::Nat)));
    let field = matches!(
        from,
        Some(LeanType::Num(Num::Rat | Num::Real | Num::Complex))
    );
    match &inner.kind {
        TermKind::Paren(x) | TermKind::Cast { inner: x, .. } => cast_down(x, to, widen),
        // A sum or product over a Finset, `∑ k ∈ s, t`, which a cast passes
        // into; `∑ᶠ` over a set is not.
        TermKind::Bound {
            form: form @ BoundForm::BigOp { finite: false, .. },
            letter,
            letter_ty,
            body,
        } => at(TermKind::Bound {
            form: form.clone(),
            letter: letter.clone(),
            letter_ty: letter_ty.clone(),
            body: Box::new(cast(body)),
        }),
        TermKind::App {
            head,
            args,
            explicit,
        } => {
            // `abs` is one function at every ordered type, ↑|a| = |↑a|
            // (`Int.cast_abs`, `Rat.cast_abs`).
            let wider = match (&head.kind, to) {
                (TermKind::Const(c), LeanType::Num(_)) if c.name == "abs" => {
                    Some(c.clone())
                }
                (TermKind::Const(c), LeanType::Num(n)) => widen(&c.name, *n),
                _ => None,
            };
            match wider {
                Some(c) => at(TermKind::App {
                    head: Box::new(Term {
                        kind: TermKind::Const(c),
                        ty: head.ty.clone(),
                    }),
                    args: args
                        .iter()
                        .map(|a| match a {
                            Arg::Explicit(t) => Arg::Explicit(cast(t)),
                            named => named.clone(),
                        })
                        .collect(),
                    explicit: *explicit,
                }),
                None => cast(inner),
            }
        }
        TermKind::Numeral(digits) => at(TermKind::Numeral(digits.clone())),
        TermKind::Infix { op, lhs, rhs }
            if *op == Op::PLUS
                || *op == Op::TIMES
                || (*op == Op::MINUS && !natural)
                || (*op == Op::DIVIDE && field) =>
        {
            at(TermKind::Infix {
                op: *op,
                lhs: Box::new(cast(lhs)),
                rhs: Box::new(cast(rhs)),
            })
        }
        // A real power, x ^ y of a real y, which the writer writes only of
        // an x the lines show at least 0, onto both (`Complex.ofReal_cpow`);
        // any other power onto its base.
        TermKind::Infix { op, lhs, rhs } if *op == Op::POWER => {
            let real_exponent = rhs.ty == Some(LeanType::Num(Num::Real));
            at(TermKind::Infix {
                op: *op,
                lhs: Box::new(cast(lhs)),
                rhs: Box::new(match real_exponent {
                    true => cast(rhs),
                    false => (**rhs).clone(),
                }),
            })
        }
        TermKind::Neg(x) if !natural => at(TermKind::Neg(Box::new(cast(x)))),
        _ => cast(inner),
    }
}

/// The term with brackets no precedence asks for taken off, and a type
/// given a term that has it already, `(2 : ℤ)` of an integer 2, which is
/// that term at its own type and no cast.
/// How a statement Lean has, what a tactic gives a hypothesis or a line
/// proves, stands to the statement a line writes for it, where the two
/// differ at most in a way one term moves between.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Meets {
    /// Written alike.
    Same,
    /// Alike once each is read as Lean reads it: `a ≠ b` as `¬ a = b`,
    /// `x ∉ A` as `¬ x ∈ A`, `a ≥ b` as `b ≤ a` and `a > b` as `b < a`, and
    /// each letter a `set` names as its value. Lean takes the two as one
    /// statement, and the one stands for the other as it is.
    Unfolded,
    /// The one's equation or congruence turned round, or its negation's:
    /// `.symm` of it, or `Ne.symm` where `negated`.
    Turned { negated: bool },
    /// Alike once the identity elements are dropped, `x + 0` as `x`, by the
    /// rewrites named: `simpa only [..] using` it.
    Identities(Vec<&'static str>),
    /// Alike once each entry of a matrix written entry by entry, `entry
    /// (ofEntries f) i j`, is read as `f i j`: a matrix a define of two
    /// gives, cited where a line says its entries written out. Lean's entry
    /// is `f i j` only for i and j in range, which the "for all"s the two
    /// are under say: `simpa +contextual only [entry_ofEntries] using` it.
    Entries,
    /// Alike once each integer range the one writes as a finite set,
    /// `Finset.Icc a b`, is read as the set the other writes, `Set.Icc a
    /// b`: `simpa only [Finset.mem_Icc, Set.mem_Icc] using` it.
    Ranges,
    /// Alike once the whole of a type is read away as `simp` reads it by
    /// `Set.mem_univ`: `∀ x ∈ Set.univ, P` as `∀ x, P`, `∃ x ∈ Set.univ, P`
    /// as `∃ x, P` and `{x ∈ Set.univ | P}` as `{x | P}`, with the identity
    /// elements dropped where `rules` names them, and the letters whose
    /// `set` equations `through` names put as their values: `simpa only
    /// [..] using` it, by the rewrites `universe_rules` names.
    Universe {
        rules: Vec<&'static str>,
        through: Vec<String>,
    },
    /// Alike once casts are pushed down onto the parts they cast, as
    /// `push_cast` takes them, the letters whose `set` equations `through`
    /// names put as their values first, which `push_cast` does not look
    /// through. `lift` where the two state their relation in different
    /// types, a line in ℤ for a statement in ℚ, which `exact_mod_cast`
    /// takes up.
    Casts { through: Vec<String>, lift: bool },
}

/// The type a statement's relation is stated in, `ℚ` of `(a : ℚ) ≤ b`, its
/// negation's included; None for a statement of another shape, or one whose
/// sides carry no type.
pub fn relation_type(term: &Term) -> Option<LeanType> {
    match &term.kind {
        TermKind::Paren(inner) | TermKind::Not(inner) => relation_type(inner),
        // Both sides are in one type: a number type either names, before
        // an item's general type, which the citation makes that type, the
        // `0` of `0 < (n : ℚ)`.
        TermKind::Infix { op, lhs, rhs }
            if matches!(op.symbol, "=" | "≠" | "<" | ">" | "≤" | "≥" | "∣") =>
        {
            let named = |t: &Term| t.ty.clone().filter(|ty| *ty != LeanType::General);
            named(lhs)
                .or_else(|| named(rhs))
                .or_else(|| lhs.ty.clone().or_else(|| rhs.ty.clone()))
        }
        // A membership or a subset is stated of the type of its member or
        // of its sets.
        TermKind::Infix { op, lhs, .. }
            if matches!(op.symbol, "∈" | "∉" | "⊆" | "⊂") =>
        {
            lhs.ty.clone()
        }
        _ => None,
    }
}

/// Whether the two state their relation in one type as far as their trees
/// say: both in the same type, or neither giving one. A statement whose
/// type is known on one side alone, as an item's printed with its letters'
/// types left to Lean, is not known to be in the other's.
pub fn relation_types_agree(a: &Term, b: &Term) -> bool {
    match (relation_type(a), relation_type(b)) {
        (Some(x), Some(y)) => x == y || x.open() || y.open(),
        (None, None) => true,
        // Lean takes a member's type from its set, so a membership whose
        // member one side alone ascribes, `(∅ : Set α) ∈ F` beside `∅ ∈
        // F`, is in the other's; and a membership of a set-builder is what
        // the set-builder says of the member (`unfolded`), compared as that.
        _ => is_membership(a) || is_membership(b),
    }
}

/// Whether the statement is a membership or its negation, `x ∈ S`, `x ∉ S`.
fn is_membership(term: &Term) -> bool {
    match &term.kind {
        TermKind::Paren(inner) | TermKind::Not(inner) => is_membership(inner),
        TermKind::Infix { op, .. } => matches!(op.symbol, "∈" | "∉"),
        _ => false,
    }
}

/// Whether the two state their relation in two types their trees both
/// give, `1 ≤ 1/2` in ℝ beside it in ℚ. A type an item leaves for its
/// citation to give (`LeanType::open`) is apart from none.
pub fn relation_types_apart(a: &Term, b: &Term) -> bool {
    matches!(
        (relation_type(a), relation_type(b)),
        (Some(x), Some(y)) if x != y && !x.open() && !y.open()
    )
}

/// Whether two statements of one shape state a relation inside them, under
/// a "for all", an "and" or an "if", in two types: `∀ n, a n ≤ b n` in ℚ
/// beside it in ℝ, which are written alike and are not one to Lean.
pub fn relations_inside_apart(a: &Term, b: &Term) -> bool {
    match (&a.kind, &b.kind) {
        (TermKind::Paren(a), _) => relations_inside_apart(a, b),
        (_, TermKind::Paren(b)) => relations_inside_apart(a, b),
        (TermKind::Not(a), TermKind::Not(b)) => relations_inside_apart(a, b),
        (
            TermKind::Quantified { body: a, .. },
            TermKind::Quantified { body: b, .. },
        ) => relations_inside_apart(a, b),
        (
            TermKind::Infix {
                op,
                lhs: a_lhs,
                rhs: a_rhs,
            },
            TermKind::Infix {
                lhs: b_lhs,
                rhs: b_rhs,
                ..
            },
        ) if matches!(op.symbol, "∧" | "∨" | "→" | "↔") => {
            relations_inside_apart(a_lhs, b_lhs) || relations_inside_apart(a_rhs, b_rhs)
        }
        _ => relation_types_apart(a, b),
    }
}

/// How `given` stands to `line` (`Meets`), each letter of `values` read as
/// its value; None where they differ in more.
pub fn meets(given: &Term, line: &Term, values: &Values) -> Option<Meets> {
    let (given_written, line_written) = (given, line);
    let lift = relation_types_apart(given, line);
    if lift {
        // A fact of numerals alone in another type, (1 : ℚ)/4 > 0 for one in
        // ℝ, is worked out where it is asked: `norm_cast` does not take
        // every such fact across, ℚ's order to ℝ's among them.
        let lettered = |t: &Term| {
            t.walk()
                .iter()
                .any(|n| matches!(n.kind, TermKind::Letter(_)))
        };
        if !lettered(given_written) && !lettered(line_written) {
            return None;
        }
        return casts_alike(given_written, line_written, values, true);
    }
    // Alike as written, they are one to Lean only in one type. A group the
    // statement binds is in the types inside it, `= (1 : Q)`, by its letter,
    // so the two are asked with their bound letters renamed.
    let in_one_type = |met: Meets| {
        let (given, line) = (bound_renamed(given_written), bound_renamed(line_written));
        (!relations_inside_apart(&given, &line)).then_some(met)
    };
    let (given, line) = (given.untyped(), line.untyped());
    if given == line
        || ascriptions_dropped(given_written) == ascriptions_dropped(line_written)
    {
        return in_one_type(Meets::Same);
    }
    let read = |t: &Term| {
        let unfolded = unfolded(&reduced(&with_values(t, values, 8)));
        renamed_bound(&unfolded, &mut 0).untyped()
    };
    let (given, line) = (read(given_written), read(line_written));
    // An ascription of a term to its own type is dropped beside a bound
    // letter named otherwise as well.
    let bare = |t: &Term| read(&ascriptions_dropped(t));
    if given == line || bare(given_written) == bare(line_written) {
        return in_one_type(Meets::Unfolded);
    }
    match (&given.kind, &line.kind) {
        (TermKind::Not(a), TermKind::Not(b)) if turned_pair(a, b) => {
            return Some(Meets::Turned { negated: true })
        }
        _ if turned_pair(&given, &line) => {
            return Some(Meets::Turned { negated: false })
        }
        _ => {}
    }
    let mut used = BTreeSet::new();
    let (dropped_given, dropped_line) = (
        identities_dropped(&given, &mut used),
        identities_dropped(&line, &mut used),
    );
    if dropped_given == dropped_line {
        // Each 0 or 1 Lean casts up is the numeral by its cast's rewrite.
        used.extend(cast_unit_lemmas(given_written));
        used.extend(cast_unit_lemmas(line_written));
        return Some(Meets::Identities(used.into_iter().collect()));
    }
    if ranges_as_sets(&given) == ranges_as_sets(&line) {
        return Some(Meets::Ranges);
    }
    let entries = |t: &Term| renamed_bound(&entries_read(t), &mut 0).untyped();
    let (given_entries, line_entries) = (entries(&given), entries(&line));
    if given_entries == line_entries && (given_entries != given || line_entries != line)
    {
        return Some(Meets::Entries);
    }
    // A member of a set-builder over the whole of a type is read as what
    // the set-builder says of it once the whole is read away.
    let whole = |t: &Term| {
        let dropped = universe_dropped(t);
        let changed = dropped != *t;
        (
            renamed_bound(&unfolded(&dropped), &mut 0).untyped(),
            changed,
        )
    };
    let ((given_whole, given_changed), (line_whole, line_changed)) =
        (whole(&given), whole(&line));
    if given_changed || line_changed {
        // Alike with every identity element kept, none is dropped: the 0 − 0
        // both write of a constant 0.
        let mut used = BTreeSet::new();
        if given_whole == line_whole
            || identities_dropped(&given_whole, &mut used)
                == identities_dropped(&line_whole, &mut used)
        {
            return Some(Meets::Universe {
                rules: universe_rules(given_written, line_written, values, used),
                through: equations_named(given_written, line_written, values),
            });
        }
    }
    casts_alike(given_written, line_written, values, false)
        .or_else(|| casts_opened(given_written, line_written, values))
}

/// The rewrites that read the whole of a type away where `given` or `line`
/// ranges over it, as Lean writes a "for all" over a number system the page
/// names as a set, `∀ x ∈ Set.univ, P` (`universe_dropped`), and the `set`
/// equations of the letters either names, as `Meets::Universe` has them,
/// with no identity rules: what Lean's writing alone adds to a meeting the
/// checker recorded. None where neither ranges over a whole type.
pub fn universe_read(given: &Term, line: &Term, values: &Values) -> Option<Meets> {
    let whole = |t: &Term| {
        let valued = with_values(t, values, 8);
        universe_dropped(&valued) != valued
    };
    if !whole(given) && !whole(line) {
        return None;
    }
    Some(Meets::Universe {
        rules: universe_rules(given, line, values, BTreeSet::new()),
        through: equations_named(given, line, values),
    })
}

/// The term with each integer range Lean writes as a finite set,
/// `Finset.Icc a b`, read as the set it is, `Set.Icc a b`, a set's
/// ascription to its own type taken off.
fn ranges_as_sets(term: &Term) -> Term {
    let is_set_range = |t: &Term| match &t.kind {
        TermKind::App { head, .. } => {
            matches!(&head.kind, TermKind::Const(c) if c.name == "Set.Icc")
        }
        _ => false,
    };
    let mut out = term.clone();
    for c in out.children_mut() {
        *c = ranges_as_sets(c);
    }
    match &mut out.kind {
        TermKind::Cast { inner, .. } if is_set_range(inner) => {
            return (**inner).clone()
        }
        TermKind::Const(c) if c.name == "Finset.Icc" => c.name = "Set.Icc".to_string(),
        _ => {}
    }
    out
}

/// Whether the term is the whole of its type, `(Set.univ : Set ℤ)`.
fn is_universe(term: &Term) -> bool {
    match &bare(term).kind {
        TermKind::Const(c) => c.name == "Set.univ",
        TermKind::Cast { inner, .. } => is_universe(inner),
        _ => false,
    }
}

/// Whether the statement is a membership of the whole of a type, the
/// guard `x ∈ Set.univ`.
fn in_universe(term: &Term) -> bool {
    matches!(&bare(term).kind, TermKind::Infix { op, rhs, .. }
        if op.symbol == "∈" && is_universe(rhs))
}

/// The term with the whole of a type read away, as `simp` reads it by
/// `Set.mem_univ`: `∀ x ∈ Set.univ, P` as `∀ x, P`, `∃ x ∈ Set.univ, P`
/// as `∃ x, P`, and `{x ∈ Set.univ | P}` as `{x | P}`.
fn universe_dropped(term: &Term) -> Term {
    let mut out = term.clone();
    for c in out.children_mut() {
        *c = universe_dropped(c);
    }
    match &mut out.kind {
        TermKind::Quantified { guard, bounded, .. }
            if guard.as_deref().is_some_and(in_universe) =>
        {
            *guard = None;
            *bounded = false;
        }
        TermKind::Bound { form, .. } if matches!(&*form, BoundForm::SetOfMember { set } if is_universe(set)) =>
        {
            *form = BoundForm::SetOf;
        }
        // `x ∈ Set.univ ∧ P` as `P`: a member of a set-builder over the
        // whole of a type, as `unfolded` reads one.
        TermKind::Infix { op, lhs, rhs } if op.symbol == "∧" && in_universe(lhs) => {
            return (**rhs).clone();
        }
        _ => {}
    }
    out
}

/// The rewrites that read `given` and `line`, each letter `values_put`
/// gives put as its value, alike as `universe_dropped` reads them, the identity rules
/// `identities` after them: `Set.mem_univ` with `forall_const` for a "for
/// all" over the whole of a type and `true_and` for a "there is",
/// `Set.sep_univ` for a set-builder over it, `Set.mem_ofPred_eq` for a
/// member of a set-builder, and `gt_iff_lt` and `ge_iff_le` for an order
/// Lean writes the other way.
fn universe_rules(
    given: &Term,
    line: &Term,
    values: &Values,
    identities: BTreeSet<&'static str>,
) -> Vec<&'static str> {
    let mut rules = Vec::new();
    let mut add = |rule: &'static str| {
        if !rules.contains(&rule) {
            rules.push(rule);
        }
    };
    let put = values_put(given, line, values);
    for side in [given, line] {
        for t in with_values(side, &put, 8).walk() {
            match &t.kind {
                TermKind::Quantified { quant, guard, .. }
                    if guard.as_deref().is_some_and(in_universe) =>
                {
                    add("Set.mem_univ");
                    add(match quant {
                        super::term::Quant::Exists => "true_and",
                        _ => "forall_const",
                    });
                }
                TermKind::Bound { form, .. } => match form {
                    BoundForm::SetOfMember { set } if is_universe(set) => {
                        add("Set.sep_univ");
                        add("Set.mem_ofPred_eq");
                    }
                    BoundForm::SetOf => add("Set.mem_ofPred_eq"),
                    _ => {}
                },
                TermKind::Infix { op, lhs, .. }
                    if op.symbol == "∧" && in_universe(lhs) =>
                {
                    add("Set.mem_univ");
                    add("true_and");
                }
                TermKind::Infix { op, .. } if op.symbol == ">" => add("gt_iff_lt"),
                TermKind::Infix { op, .. } if op.symbol == "≥" => add("ge_iff_le"),
                _ => {}
            }
        }
    }
    rules.extend(identities);
    rules
}

/// The `set` equations of the letters `values_put` gives.
fn equations_named(given: &Term, line: &Term, values: &Values) -> Vec<String> {
    values_put(given, line, values)
        .values()
        .map(|v| v.equation.clone())
        .collect()
}

/// The letters of `values` that `given` and `line` name a different number
/// of times: where one writes the letter and the other its value. A letter
/// the two name alike, `g x = g y` beside `g s = g t`, is met as it stands,
/// and its value is no part of the meeting.
fn values_put(given: &Term, line: &Term, values: &Values) -> Values {
    values
        .iter()
        .filter(|(name, _)| letter_count(given, name) != letter_count(line, name))
        .map(|(name, v)| (name.clone(), v.clone()))
        .collect()
}

/// How many times `term` names `letter` free: a binder of that name, the
/// `s` of `∀ s ∈ Set.univ` beside a `set s := …`, is renamed out of the
/// way first.
fn letter_count(term: &Term, letter: &str) -> usize {
    let free = Term {
        kind: TermKind::Letter(letter.to_string()),
        ty: None,
    };
    term.binders_clear_of([&free])
        .walk()
        .iter()
        .filter(|t| matches!(&t.kind, TermKind::Letter(l) if l == letter))
        .count()
}

/// One step two statements open with alike (`opened_alike`).
pub enum Opening {
    /// A "for all" of `letter`, of type `ty`; `guarded` where each states
    /// the same condition on it, `∀ x ∈ S`, which is taken as a hypothesis.
    Letter {
        letter: String,
        ty: LeanType,
        guarded: bool,
    },
    /// The same "if" on both, `0 < n →`, taken as a hypothesis.
    Condition,
}

/// Two statements opened by the "for all"s and "if"s both begin with.
pub struct Opened {
    /// The steps opened, outermost first.
    pub openings: Vec<Opening>,
    /// What the first statement says once opened, in the second's letters.
    pub given: Term,
    /// What the second says once opened.
    pub line: Term,
}

/// `given` and `line` opened by the "for all"s and "if"s both begin with,
/// each condition alike on the two (`Meets::Same` or `Meets::Unfolded`),
/// `given`'s letters put as `line`'s: `∀ j : ℤ, 0 < j → t j = j + 1`
/// beside `∀ k : ℤ, 0 < k → f k = k + 1` opens to `t k = k + 1` and `f k
/// = k + 1` by a letter and a condition.
pub fn opened_alike(given: &Term, line: &Term, values: &Values) -> Opened {
    let mut openings = Vec::new();
    let (mut g, mut l) = (opened_from(given).clone(), opened_from(line).clone());
    loop {
        let next = match (&g.kind, &l.kind) {
            (
                TermKind::Quantified {
                    quant: super::term::Quant::ForAll,
                    letter: theirs,
                    guard: their_guard,
                    body: their_body,
                    ..
                },
                TermKind::Quantified {
                    quant: super::term::Quant::ForAll,
                    letter,
                    letter_ty,
                    guard,
                    body,
                    ..
                },
            ) => {
                let x = Term::letter(letter.clone(), letter_ty.clone());
                let at = BTreeMap::from([(theirs.clone(), x)]);
                let guarded = match (their_guard, guard) {
                    (None, None) => false,
                    (Some(a), Some(b))
                        if alike_condition(&a.substituted(&at), b, values) =>
                    {
                        true
                    }
                    _ => break,
                };
                openings.push(Opening::Letter {
                    letter: letter.clone(),
                    ty: letter_ty.clone(),
                    guarded,
                });
                (their_body.substituted(&at), (**body).clone())
            }
            (
                TermKind::Infix {
                    op: their_op,
                    lhs: their_lhs,
                    rhs: their_rhs,
                },
                TermKind::Infix { op, lhs, rhs },
            ) if op.symbol == "→"
                && their_op.symbol == "→"
                && alike_condition(their_lhs, lhs, values) =>
            {
                openings.push(Opening::Condition);
                ((**their_rhs).clone(), (**rhs).clone())
            }
            _ => break,
        };
        (g, l) = (opened_from(&next.0).clone(), opened_from(&next.1).clone());
    }
    Opened {
        openings,
        given: g,
        line: l,
    }
}

/// Whether a condition of `given` is the one `line` states, written alike
/// or alike once read as Lean reads both.
fn alike_condition(given: &Term, line: &Term, values: &Values) -> bool {
    matches!(
        meets(given, line, values),
        Some(Meets::Same | Meets::Unfolded)
    )
}

/// The statement inside its brackets and ascriptions.
fn opened_from(term: &Term) -> &Term {
    match &term.kind {
        TermKind::Paren(inner) | TermKind::Cast { inner, .. } => opened_from(inner),
        _ => term,
    }
}

/// `Meets::Casts` where the two open with the same "for all"s and "if"s
/// (`opened_alike`) and what each then says is apart only in casts: Lean
/// takes each opened in turn and meets the two by their casts. None where
/// they open with none, or differ in more.
fn casts_opened(given: &Term, line: &Term, values: &Values) -> Option<Meets> {
    let opened = opened_alike(given, line, values);
    if opened.openings.is_empty() {
        return None;
    }
    match meets(&opened.given, &opened.line, values)? {
        casts @ Meets::Casts { .. } => Some(casts),
        _ => None,
    }
}

/// `Meets::Casts` where the two are alike once their casts are pushed
/// down, as written or with the letters of `values` put as their values;
/// None where they are not.
fn casts_alike(
    given: &Term,
    line: &Term,
    values: &Values,
    lift: bool,
) -> Option<Meets> {
    let none = |_: &str, _: Num| None;
    // Taken across types, the narrower statement has no casts where the
    // wider has them on its letters, `10 * N k` beside `10 * (N k : ℚ)`:
    // the two are compared with every cast dropped once pushed down.
    let cast = |t: &Term| {
        let pushed = pushed(&unfolded(&reduced(t)), &none);
        let pushed = match lift {
            true => casts_dropped(&pushed),
            false => pushed,
        };
        renamed_bound(&pushed, &mut 0).untyped()
    };
    if cast(given) == cast(line) {
        return Some(Meets::Casts {
            through: Vec::new(),
            lift,
        });
    }
    let valued = |t: &Term| cast(&with_values(t, values, 8));
    if valued(given) != valued(line) {
        return None;
    }
    Some(Meets::Casts {
        through: equations_named(given, line, values),
        lift,
    })
}

/// The term as `simp` reads it, each function written by its rule applied
/// taken as its body at the value (`reduced`): what `push_cast` and
/// `norm_cast`, both `simp` sets, see.
pub fn beta_reduced(term: &Term) -> Term {
    reduced(term)
}

/// A statement with each `set` map it applies given by its rule, `f i = f j`
/// of `set f := fun i => (L i, M i)` as `(L i, M i) = (L j, M j)`, worked
/// out as `simp` reads it, and the equations of those maps. None where it
/// applies no such map.
pub fn maps_opened(term: &Term, values: &Values) -> Option<MapsOpened> {
    let applied: BTreeSet<String> = term
        .walk()
        .into_iter()
        .filter_map(|n| match &n.kind {
            TermKind::App { head, .. } => match &head.kind {
                TermKind::Letter(l) => Some(l.clone()),
                _ => None,
            },
            _ => None,
        })
        .collect();
    let maps: Values = values
        .iter()
        .filter(|(name, v)| {
            applied.contains(*name)
                && matches!(
                    v.value.kind,
                    TermKind::Quantified {
                        quant: super::term::Quant::Fun,
                        ..
                    }
                )
        })
        .map(|(name, v)| (name.clone(), v.clone()))
        .collect();
    if maps.is_empty() {
        return None;
    }
    Some(MapsOpened {
        says: reduced(&with_values(term, &maps, 1)),
        equations: maps.values().map(|v| v.equation.clone()).collect(),
    })
}

/// A statement with the `set` maps it applies given by their rules
/// (`maps_opened`).
pub struct MapsOpened {
    /// What it says once they are.
    pub says: Term,
    /// The equations of the maps, which `simp only` rewrites by.
    pub equations: Vec<String>,
}

/// The term with each `entry (ofEntries f) i j` read as `f i j` and reduced,
/// as `entry_ofEntries` rewrites it for i and j in range (`Meets::Entries`).
fn entries_read(term: &Term) -> Term {
    let mut out = term.clone();
    for c in out.children_mut() {
        *c = entries_read(c);
    }
    let named =
        |t: &Term, name: &str| matches!(&t.kind, TermKind::Const(c) if c.name == name);
    let TermKind::App { head, args, .. } = &out.kind else {
        return out;
    };
    let [Arg::Explicit(matrix), i, j] = args.as_slice() else {
        return out;
    };
    if !named(head, "LeanBridges.Matrices.entry") {
        return out;
    }
    let mut matrix = matrix.clone();
    while let TermKind::Paren(inner) = matrix.kind {
        matrix = *inner;
    }
    let TermKind::App {
        head: of_entries,
        args: rule,
        ..
    } = &matrix.kind
    else {
        return out;
    };
    let [Arg::Explicit(f)] = rule.as_slice() else {
        return out;
    };
    if !named(of_entries, "LeanBridges.Matrices.ofEntries") {
        return out;
    }
    reduced(&Term {
        kind: TermKind::App {
            head: Box::new(f.clone()),
            args: vec![i.clone(), j.clone()],
            explicit: false,
        },
        ty: out.ty.clone(),
    })
}

/// The term with each function written by its rule applied, `(fun k => b) t`,
/// as its body at `t`, and each application of an application taken as
/// one, `(f a) b` as `f a b`: as Lean reduces both.
fn reduced(term: &Term) -> Term {
    let mut out = term.clone();
    for c in out.children_mut() {
        *c = reduced(c);
    }
    let TermKind::App {
        head,
        args,
        explicit,
    } = &out.kind
    else {
        return out;
    };
    let mut head = (**head).clone();
    while let TermKind::Paren(inner) = head.kind {
        head = *inner;
    }
    match head.kind {
        TermKind::App {
            head: inner,
            args: first,
            ..
        } => {
            let mut all = first;
            all.extend(args.iter().cloned());
            reduced(&Term {
                kind: TermKind::App {
                    head: inner,
                    args: all,
                    explicit: *explicit,
                },
                ty: out.ty.clone(),
            })
        }
        TermKind::Quantified {
            quant: super::term::Quant::Fun,
            letter,
            body,
            ..
        } => {
            let Some(Arg::Explicit(value)) = args.first() else {
                return out;
            };
            let applied = substituted(&body, &letter, value);
            match args.len() {
                1 => applied,
                _ => reduced(&Term {
                    kind: TermKind::App {
                        head: Box::new(applied),
                        args: args[1..].to_vec(),
                        explicit: *explicit,
                    },
                    ty: out.ty.clone(),
                }),
            }
        }
        _ => out,
    }
}

/// The term with its bound letters renamed in order (`renamed_bound`), so
/// that two terms apart only in those letters write alike.
pub fn bound_renamed(term: &Term) -> Term {
    renamed_bound(term, &mut 0)
}

/// The term with each letter a binder binds renamed in the order the
/// binders stand, `∑ j ∈ s, f j` and `∑ k ∈ s, f k` alike: a quantifier's
/// letter, the letters of a `fun`, and the letter a notation binds after
/// its mark, `∑`, `∏`, `∀`, `∃` or a set-builder's `{`.
fn renamed_bound(term: &Term, next: &mut usize) -> Term {
    let fresh = |next: &mut usize| {
        *next += 1;
        format!("·{next}")
    };
    match &term.kind {
        TermKind::Quantified {
            quant,
            letter,
            letter_ty,
            guard,
            body,
            ..
        } => {
            let new = fresh(next);
            // A group's letter is named in types too, `(1 : P)`, and is put
            // there as a group (`Term::with_groups_in_types`).
            let as_new = Term {
                kind: TermKind::Letter(new.clone()),
                ty: matches!(letter_ty, LeanType::Universe | LeanType::Carrier(_))
                    .then(|| letter_ty.clone()),
            };
            let guard = guard.as_ref().map(|g| {
                Box::new(renamed_bound(&substituted(g, letter, &as_new), next))
            });
            let body =
                Box::new(renamed_bound(&substituted(body, letter, &as_new), next));
            Term {
                kind: TermKind::Quantified {
                    quant: *quant,
                    letter: new,
                    letter_ty: letter_ty.clone(),
                    guard,
                    body,
                    // Compared as the one term Lean reads either way.
                    bounded: false,
                },
                ty: term.ty.clone(),
            }
        }
        // What the letter runs over is outside its scope, and renamed as it
        // stands; the body is renamed with the letter.
        TermKind::Bound {
            form,
            letter,
            letter_ty,
            body,
        } => {
            let mut form = form.clone();
            for o in form.over_mut() {
                *o = renamed_bound(o, next);
            }
            let new = fresh(next);
            let as_new = Term {
                kind: TermKind::Letter(new.clone()),
                ty: None,
            };
            let body =
                Box::new(renamed_bound(&substituted(body, letter, &as_new), next));
            Term {
                kind: TermKind::Bound {
                    form,
                    letter: new,
                    letter_ty: letter_ty.clone(),
                    body,
                },
                ty: term.ty.clone(),
            }
        }
        // A function whose letters Lean finds the types of, `fun y => …`,
        // as a `fun y : ℝ => …` is: each letter in order.
        TermKind::Lambda { letters, body } => {
            let mut body = (**body).clone();
            let mut renamed = Vec::with_capacity(letters.len());
            for letter in letters {
                let new = fresh(next);
                let as_new = Term {
                    kind: TermKind::Letter(new.clone()),
                    ty: None,
                };
                body = substituted(&body, letter, &as_new);
                renamed.push(new);
            }
            Term {
                kind: TermKind::Lambda {
                    letters: renamed,
                    body: Box::new(renamed_bound(&body, next)),
                },
                ty: term.ty.clone(),
            }
        }
        _ => {
            let mut out = term.clone();
            for c in out.children_mut() {
                *c = renamed_bound(c, next);
            }
            out
        }
    }
}

/// The term with every cast taken off what it casts, and no bracket the
/// writer kept.
pub fn casts_dropped(term: &Term) -> Term {
    match &term.kind {
        TermKind::Paren(inner) | TermKind::Cast { inner, .. } => {
            return casts_dropped(inner)
        }
        _ => {}
    }
    let mut out = term.clone();
    for c in out.children_mut() {
        *c = casts_dropped(c);
    }
    out.untyped()
}

/// The term untyped, with no bracket the writer kept or a sum's set would
/// need, and no ascription of a term to its own type, `(2 : ℝ)` of a real 2:
/// what Lean reads alike.
pub fn ascriptions_dropped(term: &Term) -> Term {
    match &term.kind {
        TermKind::Paren(inner) => return ascriptions_dropped(inner),
        TermKind::Cast { inner, to } if inner.ty.as_ref() == Some(to) => {
            return ascriptions_dropped(inner)
        }
        _ => {}
    }
    let mut out = term.clone();
    for c in out.children_mut() {
        *c = ascriptions_dropped(c);
    }
    // What brackets the set a sum runs over would need is how it is laid
    // out: ∅ put for a letter there reads as ∅ written there.
    if let TermKind::Bound {
        form: BoundForm::BigOp { need, .. },
        ..
    } = &mut out.kind
    {
        *need = 0;
    }
    out.untyped()
}

/// A letter a proof names by `set`: its value, and the name of the
/// equation `set … with` gives.
#[derive(Clone, Debug)]
pub struct Value {
    pub value: Term,
    pub equation: String,
}

/// The letters a proof names by `set`, by their Lean names.
pub type Values = IndexMap<String, Value>;

/// The term with each letter of `values` put as its value, to `depth`
/// levels of values naming other letters. A letter bound in the term is
/// none of them, whatever it is called: the x of `∏ x ∈ S, x` beside a `set
/// x := …`; and one a value names is renamed first, so the value's letter
/// is not taken by it, the `s` of `g`'s value `… 5 ^ s q` put in `∀ s, g s`.
pub fn with_values(term: &Term, values: &Values, depth: usize) -> Term {
    let put: BTreeMap<String, Term> = values
        .iter()
        .map(|(name, v)| (name.clone(), v.value.clone()))
        .collect();
    let names = |t: &Term| {
        t.walk().into_iter().any(
            |n| matches!(&n.kind, TermKind::Letter(l) if put.contains_key(l.as_str())),
        )
    };
    let mut out = term.clone();
    for _ in 0..depth {
        if !names(&out) {
            break;
        }
        out = substituted_all(&out, &put);
    }
    out
}

/// The term with each identity element dropped where Lean's rewrite of that
/// name drops it, `x + 0`, `0 + x`, `x - 0`, `x * 1`, `1 * x`, `x ^ 1`, and
/// each numeral taken to ℕ as the numeral, the rewrites used put in `used`.
/// What `simp only` must be told to work out the numerals the writer takes
/// to ℕ in `term`, `(0 + 1).toNat`: `Int.reduceToNat` and each operation's
/// own procedure, which it uses only where named.
pub fn to_nat_rules(term: &Term) -> BTreeSet<&'static str> {
    let mut used = BTreeSet::new();
    for t in term.walk() {
        let TermKind::ToNat(inner) = &t.kind else {
            continue;
        };
        if inner.lettered() {
            continue;
        }
        used.insert("Int.reduceToNat");
        for n in inner.walk() {
            if let TermKind::Infix { op, .. } = &n.kind {
                used.extend(arithmetic_rules(op.symbol).iter().copied());
            }
        }
    }
    used
}

/// The procedures `simp only` works an operation on numerals out by, in ℤ
/// and in ℕ.
fn arithmetic_rules(symbol: &str) -> &'static [&'static str] {
    match symbol {
        "+" => &["Int.reduceAdd", "Nat.reduceAdd"],
        "-" => &["Int.reduceSub", "Nat.reduceSub"],
        "*" => &["Int.reduceMul", "Nat.reduceMul"],
        "^" => &["Int.reducePow", "Nat.reducePow"],
        _ => &[],
    }
}

/// Whether Lean takes the one statement for the other as it is: alike but
/// for type ascriptions, or once each letter a `set` names is read as its
/// value, bound letters renamed.
pub fn taken_as_is(given: &Term, line: &Term, values: &Values) -> bool {
    if written_alike(given, line) {
        return true;
    }
    let valued = |t: &Term| {
        renamed_bound(&unfolded(&reduced(&with_values(t, values, 8))), &mut 0).untyped()
    };
    valued(given) == valued(line)
}

/// Whether the term casts a numeral up to ℝ or ℂ, `((0 : ℤ) : ℝ)`: a cast
/// Lean does not work out when it compares two terms, as it works out
/// `(0 : ℤ).toNat`, since the reals' operations are not unfolded.
pub fn casts_numeral_to_reals(term: &Term) -> bool {
    term.walk().iter().any(|n| match &n.kind {
        TermKind::Cast { inner, to } => {
            matches!(to, LeanType::Num(Num::Real | Num::Complex))
                && matches!(&bare(inner).kind, TermKind::Numeral(_))
                && inner.ty.as_ref() != Some(to)
        }
        _ => false,
    })
}

/// Where the two differ only in how the writer placed their casts: the
/// `set` equations to rewrite by first, and whether the one is in a
/// narrower type than the other. None where they are written alike, or
/// differ in more than casts.
pub fn casts_differ(given: &Term, line: &Term, values: &Values) -> Option<CastsApart> {
    if taken_as_is(given, line, values) {
        return None;
    }
    let lift = relation_types_apart(given, line);
    let Meets::Casts { through, lift } = casts_alike(given, line, values, lift)? else {
        return None;
    };
    let named_in = |t: &Term| -> Vec<String> {
        let names: BTreeSet<String> = t
            .walk()
            .into_iter()
            .filter_map(|n| match &n.kind {
                TermKind::Letter(l) => Some(l.clone()),
                _ => None,
            })
            .collect();
        values
            .iter()
            .filter(|(name, v)| names.contains(*name) && through.contains(&v.equation))
            .map(|(_, v)| v.equation.clone())
            .collect()
    };
    Some(CastsApart {
        at_given: named_in(given),
        at_line: named_in(line),
        lift,
    })
}

/// How two statements that differ only in casts are taken the one to the
/// other (`casts_differ`): the `set` equations to rewrite the first by and
/// the second by, each where one of its letters stands, and whether the
/// first is in a narrower type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CastsApart {
    pub at_given: Vec<String>,
    pub at_line: Vec<String>,
    pub lift: bool,
}

/// A statement turned round: an equation's sides swapped, one of functions
/// on sets among them (`SameFunction`), a congruence's, or those of the equation a negation denies.
pub fn turned_statement(term: &Term) -> Term {
    match &term.kind {
        TermKind::Paren(inner) => turned_statement(inner),
        TermKind::Not(inner) => negation(&turned_statement(inner)),
        TermKind::ModEq { a, b, n } => Term {
            kind: TermKind::ModEq {
                a: b.clone(),
                b: a.clone(),
                n: n.clone(),
            },
            ty: term.ty.clone(),
        },
        TermKind::App { .. } if is_same_function(term) => same_function_turned(term),
        _ => turned(term),
    }
}

/// `SameFunction f g A B` turned round, `SameFunction g f B A`, as its
/// `.symm` states it: each function goes with its own domain.
fn same_function_turned(term: &Term) -> Term {
    let mut out = term.clone();
    if let TermKind::App { args, .. } = &mut out.kind {
        for pair in args.as_chunks_mut::<2>().0 {
            pair.swap(0, 1);
        }
    }
    out
}

/// The statements an "and", an "or", an "if", an "if and only if" or a "not"
/// joins, in order, with Lean's congruence of it; None of any other
/// statement, and of a denied equation, which is turned as one.
pub fn connective(term: &Term) -> Option<(&'static str, Vec<&Term>)> {
    match &term.kind {
        TermKind::Paren(inner) => connective(inner),
        TermKind::Not(inner) if !denies_equation(term) => {
            Some(("not_congr", vec![&**inner]))
        }
        TermKind::Infix { op, lhs, rhs } => {
            let congruence = match op.symbol {
                "∧" => "and_congr",
                "∨" => "or_congr",
                "→" => "imp_congr",
                "↔" => "iff_congr",
                _ => return None,
            };
            Some((congruence, vec![&**lhs, &**rhs]))
        }
        _ => None,
    }
}

/// The statement with each equation at a place in `turns` turned, a place
/// being a path through what `connective` takes apart.
pub fn turned_statement_at(term: &Term, turns: &[Vec<usize>]) -> Term {
    if let TermKind::Paren(inner) = &term.kind {
        return turned_statement_at(inner, turns);
    }
    let parts = connective(term).map_or(0, |(_, parts)| parts.len());
    if turns.is_empty() {
        return term.clone();
    }
    if parts == 0 || turns.iter().any(Vec::is_empty) {
        return turned_statement(term);
    }
    let mut out = term.clone();
    let mut sides: Vec<&mut Term> = match &mut out.kind {
        TermKind::Not(inner) => vec![&mut **inner],
        TermKind::Infix { lhs, rhs, .. } => vec![&mut **lhs, &mut **rhs],
        _ => Vec::new(),
    };
    for (k, side) in sides.iter_mut().enumerate() {
        **side = turned_statement_at(side, &places_under(turns, k));
    }
    out
}

/// Those of `turns` in the `k`-th part, each from that part's top.
pub fn places_under(turns: &[Vec<usize>], k: usize) -> Vec<Vec<usize>> {
    turns
        .iter()
        .filter(|place| place.first() == Some(&k))
        .map(|place| place[1..].to_vec())
        .collect()
}

/// Whether Lean writes the two alike once each letter a `set` names is read
/// as its value, applied where it is a function, and bound letters renamed.
/// Types are not compared, a bound letter's among them
/// (`one_term_once_set` compares them).
pub fn alike_once_set(a: &Term, b: &Term, values: &Values) -> bool {
    let valued = |t: &Term| {
        renamed_bound(&unfolded(&reduced(&with_values(t, values, 8))), &mut 0).untyped()
    };
    valued(a) == valued(b)
}

/// Whether Lean takes the two as one term: `alike_once_set`, and each
/// numeral and letter of the one in the type of the other's in its place,
/// which definitional equality asks and `alike_once_set` does not look at:
/// `|(0 : ℤ)| = 0` and `|(0 : ℝ)| = 0` are written alike and are two. A
/// type Lean fills in where an item is cited, its α, agrees with any.
pub fn one_term_once_set(a: &Term, b: &Term, values: &Values) -> bool {
    // An integer's `toNat` of a natural number cast up is that number, which
    // Lean computes so: `((↑a * ↑b : ℤ)).toNat` is `a * b`, and `N.toNat` is
    // |S| of a letter N set to be |S| in ℤ.
    let read = |t: &Term| naturals_read(&with_values(t, values, 8));
    let (a, b) = (&read(a), &read(b));
    if !alike_once_set(a, b, values) {
        return false;
    }
    // A relation between terms of one type and one of another, `1 ≤ 1/2`
    // in ℝ beside it in ℚ, whatever the leaves carry.
    if let (Some(x), Some(y)) = (relation_type(a), relation_type(b)) {
        if x != y && x.fixed() && y.fixed() {
            return false;
        }
    }
    let leaves = |t: &Term| -> Vec<Option<LeanType>> {
        renamed_bound(&unfolded(&reduced(&with_values(t, values, 8))), &mut 0)
            .walk()
            .into_iter()
            .filter_map(|n| match &n.kind {
                TermKind::Numeral(_) | TermKind::Letter(_) => Some(n.ty.clone()),
                // A bound letter's type, `∀ y : ℝ`.
                TermKind::Quantified { letter_ty, .. } => Some(Some(letter_ty.clone())),
                _ => None,
            })
            .collect()
    };
    let (one, other) = (leaves(a), leaves(b));
    one.len() == other.len()
        && one.iter().zip(&other).all(|(x, y)| match (x, y) {
            // A type Lean fills in where the item is cited, an item's
            // α or K (`LeanType::fixed`), takes the other's.
            (Some(x), Some(y)) => x == y || !x.fixed() || !y.fixed(),
            _ => true,
        })
}

/// The term with each `toNat` of a natural number cast up read as that
/// number (`casts::as_natural`).
fn naturals_read(term: &Term) -> Term {
    let mut out = term.clone();
    for c in out.children_mut() {
        *c = naturals_read(c);
    }
    let natural = match &out.kind {
        TermKind::ToNat(inner) => casts::as_natural(inner),
        _ => None,
    };
    natural.unwrap_or(out)
}

/// The procedures `simp only` needs, beside the `set` equations, to work
/// out the numerals the values put under a `toNat` (`to_nat_rules`): `t ^
/// Int.toNat 0` of `fun k => t ^ k.toNat` at 0.
pub fn set_values_worked_out(
    a: &Term,
    b: &Term,
    values: &Values,
) -> BTreeSet<&'static str> {
    let mut out = to_nat_rules(&reduced(&with_values(a, values, 8)));
    out.extend(to_nat_rules(&reduced(&with_values(b, values, 8))));
    out
}

/// Whether Lean casts a letter a `set` names, or a term with one in it, to
/// another type somewhere in `term`, `(S 1 : ℚ)`.
pub fn casts_set_letter(term: &Term, values: &Values) -> bool {
    term.walk().iter().any(|t| match &t.kind {
        TermKind::Cast { inner, to } if inner.ty.as_ref() != Some(to) => inner
            .walk()
            .iter()
            .any(|n| matches!(&n.kind, TermKind::Letter(l) if values.contains_key(l))),
        _ => false,
    })
}

/// Whether a function a `set` names, read at its argument, casts that
/// argument whole, a sum or a product of letters or a numeral: `((n + 1 : ℤ)
/// : ℝ)` of `d (n + 1)` and `((0 : ℤ) : ℝ)` of `d 0`, d a function whose
/// rule casts its letter.
pub fn casts_an_argument(term: &Term, values: &Values) -> bool {
    let compound = |t: &Term| {
        t.walk().iter().any(|n| match &n.kind {
            TermKind::Cast { inner, to } => {
                inner.ty.as_ref() != Some(to)
                    && matches!(
                        &bare(inner).kind,
                        TermKind::Infix { .. } | TermKind::Numeral(_)
                    )
            }
            _ => false,
        })
    };
    !compound(term) && compound(&reduced(&with_values(term, values, 8)))
}

/// Whether Lean writes the two alike, an ascription of a term to its own
/// type and the writer's brackets aside.
pub fn written_alike(a: &Term, b: &Term) -> bool {
    ascriptions_dropped(a) == ascriptions_dropped(b)
}

/// Whether the statement denies an equation, `a ≠ b` or `¬ a = b`: one
/// turned round by `Ne.symm`.
pub fn denies_equation(term: &Term) -> bool {
    matches!(&unfolded(term).kind, TermKind::Not(inner)
        if matches!(&inner.kind, TermKind::Infix { op, .. } if op.symbol == "="))
}

fn identities_dropped(term: &Term, used: &mut BTreeSet<&'static str>) -> Term {
    let mut out = term.clone();
    for c in out.children_mut() {
        *c = identities_dropped(c, used);
    }
    let numeral =
        |t: &Term, n: &str| matches!(&bare(t).kind, TermKind::Numeral(x) if x == n);
    // Numerals taken to ℕ, `(2 * 0).toNat`, are what they work out to in ℕ,
    // as simp's arithmetic on numerals works them out.
    if let TermKind::ToNat(inner) = &out.kind {
        if !inner.lettered() {
            // `simp only` works the arithmetic out only by the procedures
            // named: each operation's, in ℤ under the `toNat` and in ℕ where
            // the other side writes it so.
            used.insert("Int.reduceToNat");
            for t in inner.walk() {
                if let TermKind::Infix { op, .. } = &t.kind {
                    used.extend(arithmetic_rules(op.symbol).iter().copied());
                }
            }
            return (**inner).clone();
        }
    }
    // A 0 or 1 cast up, `((0 : ℤ) : ℝ)`, is the numeral before an identity
    // is dropped beside it; the cast's rewrite is named from the typed term
    // (`meets`, `cast_unit_lemmas`).
    if let TermKind::Cast { inner, .. } = &out.kind {
        if let TermKind::Numeral(n) = &bare(inner).kind {
            if n == "0" || n == "1" {
                return Term {
                    kind: TermKind::Numeral(n.clone()),
                    ty: out.ty.clone(),
                };
            }
        }
    }
    if let TermKind::Infix { op, lhs, rhs } = &out.kind {
        let kept = match op.symbol {
            "+" if numeral(rhs, "0") => Some((lhs, "add_zero")),
            "+" if numeral(lhs, "0") => Some((rhs, "zero_add")),
            "-" if numeral(rhs, "0") => Some((lhs, "sub_zero")),
            "*" if numeral(rhs, "1") => Some((lhs, "mul_one")),
            "*" if numeral(lhs, "1") => Some((rhs, "one_mul")),
            "^" if numeral(rhs, "1") => Some((lhs, "pow_one")),
            _ => None,
        };
        if let Some((kept, rule)) = kept {
            used.insert(rule);
            return (**kept).clone();
        }
    }
    if let TermKind::Paren(inner) = &out.kind {
        return (**inner).clone();
    }
    out
}

/// The term with `value` put for the letter `letter` wherever it is free,
/// as Lean puts an induction's value into its motive: a cast of the letter
/// stays a cast of the value, `↑(k + 1)`. A binder whose letter the value
/// names is renamed first (`Term::binders_clear_of`).
pub fn substituted(term: &Term, letter: &str, value: &Term) -> Term {
    let given = BTreeMap::from([(letter.to_string(), value.clone())]);
    let clear = term.binders_clear_of([value]).with_groups_in_types(&given);
    substituted_free(&clear, letter, value)
}

fn substituted_free(term: &Term, letter: &str, value: &Term) -> Term {
    match &term.kind {
        TermKind::Letter(l) if l == letter => return value.clone(),
        TermKind::Quantified { letter: bound, .. } if bound == letter => {
            return term.clone()
        }
        TermKind::Lambda { letters, .. } if letters.iter().any(|l| l == letter) => {
            return term.clone()
        }
        // The proof an `if` names: put in its condition only.
        TermKind::DependentIf {
            proof,
            cond,
            yes,
            no,
        } if proof == letter => {
            return Term {
                kind: TermKind::DependentIf {
                    proof: proof.clone(),
                    cond: Box::new(substituted_free(cond, letter, value)),
                    yes: yes.clone(),
                    no: no.clone(),
                },
                ty: term.ty.clone(),
            };
        }
        // The letter bound here: put in what it runs over only.
        TermKind::Bound {
            form,
            letter: bound,
            letter_ty,
            body,
        } if bound == letter => {
            let mut form = form.clone();
            for o in form.over_mut() {
                *o = substituted_free(o, letter, value);
            }
            return Term {
                kind: TermKind::Bound {
                    form,
                    letter: bound.clone(),
                    letter_ty: letter_ty.clone(),
                    body: body.clone(),
                },
                ty: term.ty.clone(),
            };
        }
        _ => {}
    }
    let mut out = term.clone();
    for c in out.children_mut() {
        *c = substituted_free(c, letter, value);
    }
    out
}

/// The term with each letter of `values` put as its value at once, as Lean
/// puts a citation's arguments into the cited statement: a value is not
/// itself put into again. A binder whose letter a value names is renamed
/// first (`Term::binders_clear_of`).
pub fn substituted_all(term: &Term, values: &BTreeMap<String, Term>) -> Term {
    let clear = term
        .binders_clear_of(values.values())
        .with_groups_in_types(values);
    all_substituted_free(&clear, values)
}

fn all_substituted_free(term: &Term, values: &BTreeMap<String, Term>) -> Term {
    match &term.kind {
        TermKind::Letter(l) => {
            if let Some(v) = values.get(l) {
                return v.clone();
            }
        }
        TermKind::Quantified { letter, .. } if values.contains_key(letter) => {
            let mut inner = values.clone();
            inner.remove(letter);
            let mut out = term.clone();
            for c in out.children_mut() {
                *c = all_substituted_free(c, &inner);
            }
            return out;
        }
        TermKind::Lambda { letters, body } => {
            let mut inner = values.clone();
            for l in letters {
                inner.remove(l);
            }
            return Term {
                kind: TermKind::Lambda {
                    letters: letters.clone(),
                    body: Box::new(all_substituted_free(body, &inner)),
                },
                ty: term.ty.clone(),
            };
        }
        TermKind::DependentIf {
            proof,
            cond,
            yes,
            no,
        } => {
            let mut inner = values.clone();
            inner.remove(proof);
            return Term {
                kind: TermKind::DependentIf {
                    proof: proof.clone(),
                    cond: Box::new(all_substituted_free(cond, values)),
                    yes: Box::new(all_substituted_free(yes, &inner)),
                    no: Box::new(all_substituted_free(no, &inner)),
                },
                ty: term.ty.clone(),
            };
        }
        // What the letter runs over takes every value; its body all but the
        // letter's.
        TermKind::Bound { letter, .. } if values.contains_key(letter) => {
            let mut inner = values.clone();
            inner.remove(letter);
            let mut out = term.clone();
            if let TermKind::Bound { form, body, .. } = &mut out.kind {
                for o in form.over_mut() {
                    *o = all_substituted_free(o, values);
                }
                **body = all_substituted_free(body, &inner);
            }
            return out;
        }
        _ => {}
    }
    let mut out = term.clone();
    for c in out.children_mut() {
        *c = all_substituted_free(c, values);
    }
    out
}

/// `¬ p`.
pub fn negation(term: &Term) -> Term {
    Term {
        kind: TermKind::Not(Box::new(term.clone())),
        ty: Some(LeanType::Prop),
    }
}

/// What a negation denies: `p` of `¬ p`, `a = b` of `a ≠ b`, `x ∈ A` of
/// `x ∉ A`; None for a statement that is no negation.
pub fn denied(term: &Term) -> Option<Term> {
    match &unfolded(term).kind {
        TermKind::Not(inner) => Some((**inner).clone()),
        _ => None,
    }
}

/// The term with no bracket the writer kept, each `a ≠ b` written
/// `¬ a = b`, each `x ∉ A` written `¬ x ∈ A`, and each `a ≥ b` and `a > b`
/// written `b ≤ a` and `b < a`, as Lean's notations unfold; and each
/// membership Mathlib defines as a statement written as that statement,
/// `A ⊆ B` of `A ∈ 𝒫 B` and `0 < n` of `n ∈ {n : ℤ | 0 < n}`.
pub fn unfolded(term: &Term) -> Term {
    match &term.kind {
        TermKind::Paren(inner) => return unfolded(inner),
        // `(t : T)` of a t already in T says only what t is.
        TermKind::Cast { inner, to } if inner.ty.as_ref() == Some(to) => {
            return unfolded(inner)
        }
        _ => {}
    }
    let mut out = term.clone();
    for c in out.children_mut() {
        *c = unfolded(c);
    }
    if let TermKind::Infix { op, lhs, rhs } = &out.kind {
        if op.symbol == "∈" {
            match &bare(rhs).kind {
                // Mathlib defines a member of a power set as a part.
                TermKind::Prefix {
                    mark: super::term::PrefixMark::Powerset,
                    inner,
                } => {
                    if let Some(subset) = Op::of("⊆") {
                        return Term {
                            kind: TermKind::Infix {
                                op: subset,
                                lhs: lhs.clone(),
                                rhs: inner.clone(),
                            },
                            ty: out.ty.clone(),
                        };
                    }
                }
                TermKind::Bound {
                    form: super::term::BoundForm::SetOf,
                    letter,
                    body,
                    ..
                } => {
                    let given = BTreeMap::from([(letter.clone(), (**lhs).clone())]);
                    return unfolded(&body.substituted(&given));
                }
                // Mathlib defines a member of `{t ∈ S | P t}` as `x ∈ S ∧
                // P x`.
                TermKind::Bound {
                    form: super::term::BoundForm::SetOfMember { set },
                    letter,
                    body,
                    ..
                } => {
                    let given = BTreeMap::from([(letter.clone(), (**lhs).clone())]);
                    let member = Term {
                        kind: TermKind::Infix {
                            op: *op,
                            lhs: lhs.clone(),
                            rhs: set.clone(),
                        },
                        ty: out.ty.clone(),
                    };
                    let both = Term {
                        kind: TermKind::Infix {
                            op: Op::AND,
                            lhs: Box::new(member),
                            rhs: Box::new(body.substituted(&given)),
                        },
                        ty: out.ty.clone(),
                    };
                    return unfolded(&both);
                }
                _ => {}
            }
        }
    }
    if let TermKind::Infix { op, lhs, rhs } = &out.kind {
        let flipped = match op.symbol {
            "≥" => Some(Op::AT_MOST),
            ">" => Op::of("<"),
            _ => None,
        };
        if let Some(op) = flipped {
            return Term {
                kind: TermKind::Infix {
                    op,
                    lhs: rhs.clone(),
                    rhs: lhs.clone(),
                },
                ty: out.ty.clone(),
            };
        }
    }
    let positive = match &out.kind {
        TermKind::Infix { op, .. } if op.symbol == "≠" => Op::EQUALS,
        TermKind::Infix { op, .. } if op.symbol == "∉" => match Op::of("∈") {
            Some(member) => member,
            None => return out,
        },
        _ => return out,
    };
    let TermKind::Infix { lhs, rhs, .. } = out.kind else {
        return out;
    };
    negation(&Term {
        kind: TermKind::Infix {
            op: positive,
            lhs,
            rhs,
        },
        ty: Some(LeanType::Prop),
    })
}

/// Whether `b` is the equation or the congruence `a` with its sides
/// swapped, and not the same one.
fn turned_pair(a: &Term, b: &Term) -> bool {
    match (&a.kind, &b.kind) {
        (
            TermKind::ModEq {
                a: al,
                b: ar,
                n: an,
            },
            TermKind::ModEq {
                a: bl,
                b: br,
                n: bn,
            },
        ) => an == bn && al == br && ar == bl && al != bl,
        (
            TermKind::Infix {
                op: x,
                lhs: al,
                rhs: ar,
            },
            TermKind::Infix {
                op: y,
                lhs: bl,
                rhs: br,
            },
        ) => *x == Op::EQUALS && x == y && al == br && ar == bl && al != bl,
        _ => false,
    }
}

fn bare(term: &Term) -> &Term {
    match &term.kind {
        TermKind::Paren(inner) => bare(inner),
        TermKind::Cast { inner, to } if inner.ty.as_ref() == Some(to) => bare(inner),
        _ => term,
    }
}

/// Whether a natural number is the integer `x` taken to ℕ, written as it
/// stands: `x` read as the natural number it is (`casts::as_natural`) is
/// `natural`, as `naturals_read` reads it.
fn is_to_nat_of(x: &Term, natural: &Term) -> bool {
    if natural.ty != Some(LeanType::Num(Num::Nat)) {
        return false;
    }
    casts::as_natural(x).is_some_and(|n| {
        let mut parts = Vec::new();
        compare(&n, natural, &mut parts);
        parts.is_empty() && alike(&n, natural)
    })
}

fn compare(item: &Term, line: &Term, out: &mut Vec<FormDifference>) {
    let (item, line) = (bare(item), bare(line));
    match (&item.kind, &line.kind) {
        (TermKind::Count { set: a, form: f }, TermKind::Count { set: b, form: g }) => {
            if f != g {
                out.push(FormDifference::Count {
                    item: *f,
                    line: *g,
                    item_set: (**a).clone(),
                    line_set: (**b).clone(),
                });
            }
            compare(a, b, out);
        }
        (TermKind::ToNat(a), TermKind::ToNat(b)) => compare(a, b, out),
        // A cast or `toNat` on one side only is a form where taking it off
        // leaves one term on both; where it leaves two, the item says
        // something else there, which is no question of form.
        (TermKind::ToNat(a) | TermKind::Cast { inner: a, .. }, _)
            if !alike(a, line) => {}
        (_, TermKind::ToNat(b) | TermKind::Cast { inner: b, .. })
            if !alike(item, b) => {}
        // x.toNat beside a natural number y that cast to ℤ is x, as
        // `push_cast` writes it: ((2 : ℤ) ^ n).toNat beside 2 ^ n.
        (TermKind::ToNat(a), _) if is_to_nat_of(a, line) => {}
        (_, TermKind::ToNat(b)) if is_to_nat_of(b, item) => {}
        (TermKind::ToNat(a), _) => {
            out.push(FormDifference::ToNat {
                in_item: true,
                term: line.clone(),
            });
            compare(a, line, out);
        }
        (_, TermKind::ToNat(b)) => {
            out.push(FormDifference::ToNat {
                in_item: false,
                term: item.clone(),
            });
            compare(item, b, out);
        }
        (TermKind::Cast { inner: a, to: s }, TermKind::Cast { inner: b, to: t }) => {
            if s != t {
                out.push(FormDifference::Cast {
                    item: Some(s.clone()),
                    line: Some(t.clone()),
                });
            }
            compare(a, b, out);
        }
        (TermKind::Cast { inner: a, to }, _) => {
            out.push(FormDifference::Cast {
                item: Some(to.clone()),
                line: None,
            });
            compare(a, line, out);
        }
        (_, TermKind::Cast { inner: b, to }) => {
            out.push(FormDifference::Cast {
                item: None,
                line: Some(to.clone()),
            });
            compare(item, b, out);
        }
        _ => {
            if mem::discriminant(&item.kind) != mem::discriminant(&line.kind) {
                return;
            }
            let (a, b) = (children(item), children(line));
            if a.len() == b.len() {
                for (x, y) in a.into_iter().zip(b) {
                    compare(x, y, out);
                }
            }
        }
    }
}

/// Whether `wanted` leaves Lean a term to fill, `_`, and is `says` but for
/// what it leaves: each `_` stands for what `says` has there.
pub fn fills(says: &Term, wanted: &Term) -> bool {
    let elided = |t: &Term| matches!(t.kind, TermKind::Elided);
    wanted.walk().into_iter().any(elided) && filled_by(says, wanted)
}

fn filled_by(says: &Term, wanted: &Term) -> bool {
    if matches!(wanted.kind, TermKind::Elided) {
        return true;
    }
    let (xs, ys) = (children(says), children(wanted));
    // The nodes alone, their parts taken away.
    let alone = |t: &Term| {
        let mut t = t.clone();
        for c in t.children_mut() {
            *c = Term {
                kind: TermKind::Elided,
                ty: None,
            };
        }
        t.untyped()
    };
    xs.len() == ys.len()
        && alone(says) == alone(wanted)
        && xs.into_iter().zip(ys).all(|(x, y)| filled_by(x, y))
}

/// The functions from X to Y, in the bridges.
pub const FUNCTIONS_FROM: &str = "LeanBridges.Functions.functions_from";

/// The bridges' function f held to X, `heldTo f X`: the one of a set of
/// functions on X that f is.
pub const HELD_TO: &str = "LeanBridges.Functions.heldTo";

/// The permutations of X, in the bridges: functions on X itself.
pub const PERMUTATIONS: &str = "LeanBridges.Functions.permutations";

/// `heldTo f X`, and what it is applied to where it is, taken apart.
struct Held<'t> {
    function: &'t Term,
    on: &'t Term,
    applied_to: &'t [Arg],
}

/// A function held to a set, `heldTo f X` or `heldTo f X x`; None for any
/// other term.
fn held(term: &Term) -> Option<Held<'_>> {
    let TermKind::App { head, args, .. } = &bare(term).kind else {
        return None;
    };
    if let (
        TermKind::Const(c),
        [Arg::Explicit(function), Arg::Explicit(on), rest @ ..],
    ) = (&head.kind, args.as_slice())
    {
        return (c.name == HELD_TO).then_some(Held {
            function,
            on,
            applied_to: rest,
        });
    }
    let inner = held(head)?;
    inner.applied_to.is_empty().then_some(Held {
        applied_to: args,
        ..inner
    })
}

/// Two functions on one set X, `SameFunction f g X X`, with each side of an
/// equation of the two as members of the functions on X.
pub struct HeldEquation<'t> {
    /// f, and whether the equation writes it held, `heldTo f X`.
    pub left: (&'t Term, bool),
    /// g, and whether the equation writes it held.
    pub right: (&'t Term, bool),
}

/// `says`, `SameFunction f g X X`, and `wanted`, `f = heldTo g X`, one
/// equation of functions on X said of functions and of members of a set of
/// them; None for any other two.
pub fn held_equation<'t>(says: &'t Term, wanted: &Term) -> Option<HeldEquation<'t>> {
    let TermKind::App { head, args, .. } = &bare(says).kind else {
        return None;
    };
    let (
        TermKind::Const(c),
        [Arg::Explicit(f), Arg::Explicit(g), Arg::Explicit(a), Arg::Explicit(b)],
    ) = (&head.kind, args.as_slice())
    else {
        return None;
    };
    let TermKind::Infix { op, lhs, rhs } = &bare(wanted).kind else {
        return None;
    };
    if c.name != SAME_FUNCTION || op.symbol != "=" || !alike(a, b) {
        return None;
    }
    let side = |function: &'t Term, written: &Term| match held(written) {
        Some(h) if h.applied_to.is_empty() => {
            (alike(h.function, function) && alike(h.on, a)).then_some((function, true))
        }
        _ => alike(function, written).then_some((function, false)),
    };
    Some(HeldEquation {
        left: side(f, lhs)?,
        right: side(g, rhs)?,
    })
}

/// Whether `says`, `σ ∈ permutations X`, is of a member σ what `wanted`,
/// `heldTo σ X ∈ permutations X`, is of any function held to X.
pub fn permutation_held(says: &Term, wanted: &Term) -> bool {
    let member = |t: &Term| match &bare(t).kind {
        TermKind::Infix { op, lhs, rhs } if op.symbol == "∈" => {
            permuted(rhs).map(|on| (lhs.as_ref().clone(), on.clone()))
        }
        _ => None,
    };
    let (Some((one, x)), Some((other, y))) = (member(says), member(wanted)) else {
        return false;
    };
    let is_held = |h: Held<'_>| {
        h.applied_to.is_empty() && alike(h.function, &one) && alike(h.on, &x)
    };
    alike(&x, &y) && held(&one).is_none() && held(&other).is_some_and(is_held)
}

/// The set X of `permutations X`; None for any other term.
fn permuted(term: &Term) -> Option<&Term> {
    let TermKind::App { head, args, .. } = &bare(term).kind else {
        return None;
    };
    match (&head.kind, args.as_slice()) {
        (TermKind::Const(c), [Arg::Explicit(on)]) if c.name == PERMUTATIONS => Some(on),
        _ => None,
    }
}

/// The sets X and Y of `functions_from X Y`; None for any other term.
fn functions_between(term: &Term) -> Option<[&Term; 2]> {
    let TermKind::App { head, args, .. } = &bare(term).kind else {
        return None;
    };
    match (&head.kind, args.as_slice()) {
        (TermKind::Const(c), [Arg::Explicit(from), Arg::Explicit(to)])
            if c.name == FUNCTIONS_FROM =>
        {
            Some([from, to])
        }
        _ => None,
    }
}

/// The term with each function held to a set read as the function, `heldTo f
/// X` as f; its membership of the functions from X to Y as Lean says it of
/// f, `Set.MapsTo f X Y`; and two so held equal as `SameFunction f g X X`:
/// what the bridge's `reads_held` makes of it. None where it holds no
/// function so.
pub fn held_read(term: &Term) -> Option<Term> {
    term.walk()
        .into_iter()
        .any(|t| held(t).is_some())
        .then(|| functions_unheld(term))
}

fn functions_unheld(term: &Term) -> Term {
    if let TermKind::Infix { op, lhs, rhs } = &term.kind {
        match (op.symbol, held(lhs), held(rhs), functions_between(rhs)) {
            ("∈", Some(f), _, Some([from, to])) if f.applied_to.is_empty() => {
                return Term::applied(
                    "Set.MapsTo",
                    Source::Mathlib,
                    [f.function, from, to].map(functions_unheld).to_vec(),
                    LeanType::Prop,
                );
            }
            ("=", Some(f), Some(g), _)
                if f.applied_to.is_empty() && g.applied_to.is_empty() =>
            {
                return Term::applied(
                    SAME_FUNCTION,
                    Source::Bridge(BridgeModule::Functions),
                    [f.function, g.function, f.on, g.on]
                        .map(functions_unheld)
                        .to_vec(),
                    LeanType::Prop,
                );
            }
            _ => {}
        }
    }
    let mut out = term.clone();
    if let Some(f) = held(term) {
        let function = functions_unheld(f.function);
        if f.applied_to.is_empty() {
            return function;
        }
        out.kind = TermKind::App {
            head: Box::new(function),
            args: f.applied_to.to_vec(),
            explicit: false,
        };
        for c in out.children_mut().into_iter().skip(1) {
            *c = functions_unheld(c);
        }
        return out;
    }
    for c in out.children_mut() {
        *c = functions_unheld(c);
    }
    out
}

/// Whether two statements are one once each function held to a set is read
/// as the function (`held_read`), the one holding more so than the other.
pub fn alike_once_held(a: &Term, b: &Term) -> bool {
    let holds = |t: &Term| t.walk().into_iter().filter(|n| held(n).is_some()).count();
    let read = |t: &Term| held_read(t).unwrap_or_else(|| t.clone());
    holds(a) != holds(b) && alike(&read(a), &read(b))
}

/// Whether two terms are one term but for their forms: alike once every
/// cast, `toNat` and spare bracket is taken off, with a count alike in
/// either form, bound letters as any others, `{x ∈ V | …}` as `{b ∈ V | …}`,
/// and each as Lean's notations unfold, `b > 0` as `0 < b`.
pub fn alike(a: &Term, b: &Term) -> bool {
    let read = |t: &Term| bound_renamed(&unfolded(t));
    written_alike_but_forms(&read(a), &read(b))
}

/// `alike`, bound letters as written.
fn written_alike_but_forms(a: &Term, b: &Term) -> bool {
    let strip = |t: &Term| -> Term {
        let mut t = t.clone();
        while let TermKind::Paren(x)
        | TermKind::Cast { inner: x, .. }
        | TermKind::ToNat(x) = t.kind
        {
            t = *x;
        }
        t
    };
    let (a, b) = (strip(a), strip(b));
    let leaves_agree = match (&a.kind, &b.kind) {
        (TermKind::Letter(x), TermKind::Letter(y)) => x == y,
        (TermKind::Numeral(x), TermKind::Numeral(y)) => x == y,
        (TermKind::Const(x), TermKind::Const(y)) => x == y,
        (TermKind::Infix { op: x, .. }, TermKind::Infix { op: y, .. }) => x == y,
        (TermKind::Count { .. }, TermKind::Count { .. }) => true,
        // A pair's halves are two terms: f⁽ᵏ⁾ is `p.1`, and its domain `p.2`.
        (TermKind::Field { field: x, .. }, TermKind::Field { field: y, .. }) => x == y,
        (x, y) => mem::discriminant(x) == mem::discriminant(y),
    };
    let (xs, ys) = (children(&a), children(&b));
    leaves_agree
        && xs.len() == ys.len()
        && xs
            .into_iter()
            .zip(ys)
            .all(|(x, y)| written_alike_but_forms(x, y))
}

/// The terms directly inside a node, in order, as both sides are walked.
fn children(term: &Term) -> Vec<&Term> {
    match &term.kind {
        TermKind::App { args, .. } => args
            .iter()
            .map(|a| match a {
                Arg::Explicit(t) => t,
                Arg::Named { value, .. } => value,
            })
            .collect(),
        _ => term.children(),
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::super::term::Op;
    use super::*;

    /// `((↑a * ↑b : ℤ)).toNat` beside `a * b` of natural a and b: Lean
    /// computes the one as the other, so the two are one term
    /// (`one_term_once_set`), and the `toNat` is no form apart
    /// (`differences`).
    #[test]
    fn a_to_nat_of_naturals_cast_up_is_their_product() {
        let nat = LeanType::Num(Num::Nat);
        let int = LeanType::Num(Num::Int);
        let times = super::super::term::Op::of("*").expect("times");
        let (a, b) = (
            Term::letter("a", nat.clone()),
            Term::letter("b", nat.clone()),
        );
        let product = Term::infix(times, a.clone(), b.clone(), nat.clone());
        let cast_up = Term::infix(
            times,
            Term::cast(a, int.clone()),
            Term::cast(b, int.clone()),
            int,
        );
        let to_nat = Term::of(TermKind::ToNat(Box::new(cast_up)), nat);
        assert!(one_term_once_set(&to_nat, &product, &Values::new()));
        assert!(differences(&to_nat, &product, &none).is_empty());
    }

    /// A term of numerals alone holds no letter; one with a letter does.
    #[test]
    fn a_term_of_numerals_alone_is_not_lettered() {
        let int = LeanType::Num(Num::Int);
        let plus = super::super::term::Op::of("+").expect("plus");
        let two = Term::numeral("2", int.clone());
        let numerals = Term::infix(plus, two.clone(), two.clone(), int.clone());
        let lettered = Term::infix(plus, two, Term::letter("n", int.clone()), int);
        assert!(!numerals.lettered());
        assert!(lettered.lettered());
    }

    /// A numeral cast up from ℚ is taken to the numeral by its lemma, as
    /// one from ℕ or ℤ is (`casts::NUMERAL_CASTS`).
    #[test]
    fn a_cast_numeral_is_taken_to_the_numeral() {
        let rat = LeanType::Num(Num::Rat);
        let one = Term::cast(Term::numeral("1", rat), LeanType::Num(Num::Real));
        assert_eq!(cast_unit_lemmas(&one), vec!["Rat.cast_one"]);
    }

    /// Two relations in two known types are apart; one whose type is left
    /// to Lean is not.
    #[test]
    fn relations_in_two_known_types_are_apart() {
        let lt = super::super::term::Op::of("<").expect("less");
        let at = |ty: LeanType| {
            Term::infix(
                lt,
                Term::letter("x", ty.clone()),
                Term::letter("y", ty),
                LeanType::Prop,
            )
        };
        let (rat, real) = (LeanType::Num(Num::Rat), LeanType::Num(Num::Real));
        assert!(relation_types_apart(&at(rat.clone()), &at(real)));
        assert!(!relation_types_apart(&at(rat.clone()), &at(rat)));
    }

    /// `(2 : ℤ) ∣ N` and `2 ∣ N`: an ascription to the numeral's own type
    /// says nothing, and the two are written alike.
    #[test]
    fn an_ascription_to_its_own_type_meets_the_bare_term() {
        let int = LeanType::Num(Num::Int);
        let two = Term::of(TermKind::Numeral("2".to_string()), int.clone());
        let n = Term::letter("N", int.clone());
        let divides = super::super::term::Op::of("∣").expect("divides");
        let ascribed = Term::infix(
            divides,
            Term::cast(two.clone(), int.clone()),
            n.clone(),
            LeanType::Prop,
        );
        let bare = Term::infix(divides, two, n, LeanType::Prop);
        assert_eq!(meets(&bare, &ascribed, &Values::new()), Some(Meets::Same));
    }

    fn count(form: CountForm) -> Term {
        let set = Term::letter("d", LeanType::Set(Box::new(LeanType::Num(Num::Int))));
        Term::of(
            TermKind::Count {
                set: Box::new(set),
                form,
            },
            LeanType::ENat,
        )
    }

    #[test]
    fn one_count_in_two_forms_is_reported() {
        let found = differences(
            &count(CountForm::Extended),
            &count(CountForm::Natural),
            &none,
        );
        assert_eq!(
            found,
            [FormDifference::Count {
                item: CountForm::Extended,
                line: CountForm::Natural,
                item_set: Term::letter(
                    "d",
                    LeanType::Set(Box::new(LeanType::Num(Num::Int)))
                ),
                line_set: Term::letter(
                    "d",
                    LeanType::Set(Box::new(LeanType::Num(Num::Int)))
                ),
            }]
        );
    }

    /// No library functions.
    fn none(_: &str, _: Num) -> Option<super::super::term::ConstRef> {
        None
    }

    fn int_letter(name: &str) -> Term {
        Term::letter(name, LeanType::Num(Num::Int))
    }

    fn infix(op: super::super::term::Op, lhs: Term, rhs: Term, ty: Num) -> Term {
        Term::of(
            TermKind::Infix {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            },
            LeanType::Num(ty),
        )
    }

    fn to_rat(x: Term) -> Term {
        Term::of(
            TermKind::Cast {
                inner: Box::new(x),
                to: LeanType::Num(Num::Rat),
            },
            LeanType::Num(Num::Rat),
        )
    }

    #[test]
    fn a_cast_over_a_difference_is_the_difference_of_casts() {
        let whole =
            to_rat(infix(Op::MINUS, int_letter("a"), int_letter("b"), Num::Int));
        let parts = infix(
            Op::MINUS,
            to_rat(int_letter("a")),
            to_rat(int_letter("b")),
            Num::Rat,
        );
        assert!(differences(&whole, &parts, &none).is_empty());
    }

    #[test]
    fn a_cast_over_a_natural_difference_stays() {
        let nat = |n: &str| Term::letter(n, LeanType::Num(Num::Nat));
        let whole = to_rat(infix(Op::MINUS, nat("a"), nat("b"), Num::Nat));
        let parts = infix(Op::MINUS, to_rat(nat("a")), to_rat(nat("b")), Num::Rat);
        assert!(!differences(&whole, &parts, &none).is_empty());
    }

    #[test]
    fn a_term_in_one_form_on_both_sides_is_not() {
        assert!(differences(
            &count(CountForm::Natural),
            &count(CountForm::Natural),
            &none
        )
        .is_empty());
    }

    fn int() -> LeanType {
        LeanType::Num(Num::Int)
    }

    /// `∑ k ∈ Finset.Icc 1 k, f k`: the k of the range is the one outside,
    /// the k of the body the one the sum binds.
    fn sum_over_k() -> Term {
        let k = || Term::letter("k", int());
        let range = Term::applied(
            "Finset.Icc",
            super::super::term::Source::Mathlib,
            vec![Term::numeral("1", int()), k()],
            LeanType::Set(Box::new(int())),
        );
        let body = Term::of(
            TermKind::App {
                head: Box::new(Term::letter("f", int())),
                args: vec![Arg::Explicit(k())],
                explicit: false,
            },
            int(),
        );
        Term::of(
            TermKind::Bound {
                form: BoundForm::BigOp {
                    product: false,
                    finite: false,
                    set: Box::new(range),
                    need: 0,
                },
                letter: "k".to_string(),
                letter_ty: int(),
                body: Box::new(body),
            },
            int(),
        )
    }

    #[test]
    fn a_sum_prints_as_lean_writes_it() {
        assert_eq!(sum_over_k().text(), "∑ k ∈ Finset.Icc 1 k, f k");
    }

    #[test]
    fn a_value_for_a_bound_letter_reaches_only_what_it_runs_over() {
        let n = Term::letter("n", int());
        assert_eq!(
            substituted(&sum_over_k(), "k", &n).text(),
            "∑ k ∈ Finset.Icc 1 n, f k"
        );
        let mut values = BTreeMap::new();
        values.insert("k".to_string(), n);
        assert_eq!(
            substituted_all(&sum_over_k(), &values).text(),
            "∑ k ∈ Finset.Icc 1 n, f k"
        );
    }

    #[test]
    fn sums_apart_only_in_their_bound_letter_are_alike() {
        let renamed = Term::of(
            TermKind::Bound {
                form: BoundForm::BigOp {
                    product: false,
                    finite: false,
                    set: Box::new(Term::applied(
                        "Finset.Icc",
                        super::super::term::Source::Mathlib,
                        vec![Term::numeral("1", int()), Term::letter("k", int())],
                        LeanType::Set(Box::new(int())),
                    )),
                    need: 0,
                },
                letter: "j".to_string(),
                letter_ty: int(),
                body: Box::new(Term::of(
                    TermKind::App {
                        head: Box::new(Term::letter("f", int())),
                        args: vec![Arg::Explicit(Term::letter("j", int()))],
                        explicit: false,
                    },
                    int(),
                )),
            },
            int(),
        );
        assert!(alike_once_set(&sum_over_k(), &renamed, &Values::new()));
    }

    /// `∃ m : ℤ, 0 ≤ m ∧ m = n`, ℕ₀ as an item over any ring states it.
    fn some_natural_is_n() -> Term {
        let m = Term::letter("m", int());
        let at_least = Term::infix(
            super::super::term::Op::AT_MOST,
            Term::numeral("0", int()),
            m.clone(),
            LeanType::Prop,
        );
        let is_n = Term::infix(
            super::super::term::Op::EQUALS,
            m,
            Term::letter("n", int()),
            LeanType::Prop,
        );
        Term::of(
            TermKind::Quantified {
                quant: super::super::term::Quant::Exists,
                letter: "m".to_string(),
                letter_ty: int(),
                guard: Some(Box::new(at_least)),
                body: Box::new(is_n),
                bounded: false,
            },
            LeanType::Prop,
        )
    }

    #[test]
    fn a_value_naming_a_bound_letter_is_not_captured() {
        let m = Term::letter("m", int());
        let renamed = "∃ m' : ℤ, 0 ≤ m' ∧ m' = m";
        let put = substituted(&some_natural_is_n(), "n", &m);
        assert_eq!(put.text(), renamed);
        let mut values = BTreeMap::new();
        values.insert("n".to_string(), m);
        assert_eq!(
            substituted_all(&some_natural_is_n(), &values).text(),
            renamed
        );
        assert_eq!(some_natural_is_n().substituted(&values).text(), renamed);
    }

    #[test]
    fn a_function_keeps_its_own_letters() {
        let lambda = Term::of(
            TermKind::Lambda {
                letters: vec!["a".to_string(), "h".to_string()],
                body: Box::new(Term::letter("h", LeanType::Prop)),
            },
            LeanType::Prop,
        );
        let other = Term::letter("q", LeanType::Prop);
        assert_eq!(substituted(&lambda, "h", &other).text(), "fun a h => h");
        assert_eq!(substituted(&lambda, "a", &other).text(), "fun a h => h");
    }

    /// `2 ^ e = 1` with e an integer, beside `2 ^ e.toNat = 1`.
    struct PowersApart {
        /// The equation with the integer power.
        integer: Term,
        /// The equation with the natural power to the exponent's `toNat`.
        natural: Term,
        exponent: Term,
    }

    fn powers_apart() -> PowersApart {
        let e = infix(
            Op::MINUS,
            int_letter("n"),
            Term::numeral("1", int()),
            Num::Int,
        );
        let two = Term::numeral("2", LeanType::Num(Num::Rat));
        let one = Term::numeral("1", LeanType::Num(Num::Rat));
        let integer = infix(Op::POWER, two.clone(), e.clone(), Num::Rat);
        let to_nat = Term::of(
            TermKind::ToNat(Box::new(e.clone())),
            LeanType::Num(Num::Nat),
        );
        let natural = infix(Op::POWER, two, to_nat, Num::Rat);
        let equals = |l: Term| Term::infix(Op::EQUALS, l, one.clone(), LeanType::Prop);
        PowersApart {
            integer: equals(integer),
            natural: equals(natural),
            exponent: e,
        }
    }

    #[test]
    fn an_integer_power_of_an_exponent_shown_whole_meets_its_natural_power() {
        let none = |_: &str, _: Num| None;
        let PowersApart {
            integer,
            natural,
            exponent: e,
        } = powers_apart();
        assert_eq!(
            differences(&natural, &integer, &none),
            vec![FormDifference::ToNat {
                in_item: true,
                term: e.clone()
            }]
        );
        let exponents = [e];
        assert!(differences(
            &with_natural_powers(&natural, &exponents),
            &with_natural_powers(&integer, &exponents),
            &none
        )
        .is_empty());
    }

    #[test]
    fn an_integer_power_of_no_exponent_shown_whole_stays_apart() {
        let none = |_: &str, _: Num| None;
        let PowersApart {
            integer,
            natural,
            exponent,
        } = powers_apart();
        let other = [int_letter("m")];
        assert_eq!(
            differences(
                &with_natural_powers(&integer, &other),
                &with_natural_powers(&natural, &other),
                &none
            ),
            vec![FormDifference::ToNat {
                in_item: false,
                term: exponent
            }]
        );
    }

    #[test]
    fn a_to_nat_outside_an_exponent_stays_apart() {
        let none = |_: &str, _: Num| None;
        let n = int_letter("n");
        let m = Term::letter("m", LeanType::Num(Num::Nat));
        let to_nat = Term::of(
            TermKind::ToNat(Box::new(n.clone())),
            LeanType::Num(Num::Nat),
        );
        let natural = Term::infix(Op::EQUALS, to_nat, m.clone(), LeanType::Prop);
        let integer = Term::infix(Op::EQUALS, n.clone(), m, LeanType::Prop);
        let exponents = [n];
        assert!(!differences(
            &with_natural_powers(&natural, &exponents),
            &with_natural_powers(&integer, &exponents),
            &none
        )
        .is_empty());
    }

    #[test]
    fn an_if_keeps_its_proof_in_its_branches() {
        let cond = Term::letter("c", LeanType::Prop);
        let pick = Term::of(
            TermKind::DependentIf {
                proof: "h".to_string(),
                cond: Box::new(cond),
                yes: Box::new(Term::letter("h", int())),
                no: Box::new(Term::numeral("0", int())),
            },
            int(),
        );
        let other = Term::letter("q", int());
        assert_eq!(
            substituted(&pick, "h", &other).text(),
            "if h : c then h else 0"
        );
    }
}
