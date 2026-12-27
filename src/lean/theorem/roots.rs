//! A square root Lean writes in two forms. √a of a real a the lines show at
//! least 0 is `Real.sqrt a`, and of any other the complex power set.mm
//! reads it as, `(a : ℂ) ^ (1 / 2 : ℂ)`. Where one statement has the one form
//! and one the other, they are one root wherever `0 ≤ a`, which the record
//! shows of each root it has written as `Real.sqrt` (`Bound`).

use crate::lean::names::HELD;
use std::collections::BTreeSet;

use super::super::doc::{forms, LeanType, Source};
use super::super::templates::Num;
use super::super::{doc, tactics as t};
use super::*;

/// A square root that two statements write in the two forms.
pub(super) struct RootApart {
    /// `(a : ℂ) ^ (1 / 2 : ℂ)`.
    complex: Printed,
    /// `(Real.sqrt a : ℂ)`.
    real: Printed,
    /// The proof that the two are one.
    equation: Printed,
}

impl RootApart {
    /// `term` with the complex power read as the real root.
    fn read_in(&self, term: &Printed) -> Printed {
        super::terms::with_term_put(term, &self.complex, &self.real)
    }

    /// Whether `term` writes the complex power.
    fn stands_in(&self, term: &Printed) -> bool {
        writes(term, &self.complex)
    }
}

/// Whether `part` stands somewhere in `term`.
fn writes(term: &Printed, part: &Printed) -> bool {
    let part = part.untyped();
    term.walk().into_iter().any(|n| n.untyped() == part)
}

/// The term a run of brackets and casts holds.
fn uncast(term: &Printed) -> &Printed {
    match &term.kind {
        TermKind::Paren(inner) | TermKind::Cast { inner, .. } => uncast(inner),
        _ => term,
    }
}

/// What `term` is the power 1/2 of, its exponent of type `ty`: the a of
/// `(a : ℂ) ^ (1 / 2 : ℂ)` or `a ^ (1 / 2 : ℝ)`; None for any other term.
fn half_power(term: &Printed, ty: Num) -> Option<&Printed> {
    let TermKind::Infix { op, lhs, rhs } = &term.kind else {
        return None;
    };
    let half = matches!(&uncast(rhs).kind, TermKind::Infix { op, lhs, rhs }
        if *op == Op::DIVIDE
            && matches!(&uncast(lhs).kind, TermKind::Numeral(n) if n == "1")
            && matches!(&uncast(rhs).kind, TermKind::Numeral(n) if n == "2"));
    let typed = rhs.ty == Some(LeanType::Num(ty));
    (*op == Op::POWER && half && typed).then_some(uncast(lhs))
}

/// `term` where it is a letter.
fn a_letter(term: &Printed) -> Option<&Printed> {
    matches!(term.kind, TermKind::Letter(_)).then_some(term)
}

/// The letter `term` is the complex square root of, the a of `(a : ℂ) ^ (1 /
/// 2 : ℂ)`; None for any other term.
fn complex_root(term: &Printed) -> Option<&Printed> {
    half_power(term, Num::Complex).and_then(a_letter)
}

/// The letter `term` is the real power 1/2 of, the a of `a ^ (1 / 2 : ℝ)`,
/// which `Real.sqrt_eq_rpow` makes `Real.sqrt a`; None for any other term.
fn real_half_power(term: &Printed) -> Option<&Printed> {
    half_power(term, Num::Real).and_then(a_letter)
}

/// Whether `says` is the equation `claim` with each side cast from ℝ to ℂ,
/// `((L : ℝ) : ℂ) = ((R : ℝ) : ℂ)` of `L = R`.
fn sides_cast_to_complex(says: &Printed, claim: &Printed) -> bool {
    let sides = |p: &Printed| match &p.kind {
        TermKind::Infix { op, lhs, rhs } if *op == Op::EQUALS => {
            Some(((**lhs).clone(), (**rhs).clone()))
        }
        _ => None,
    };
    let real_cast = |p: &Printed| match &p.kind {
        TermKind::Cast {
            inner,
            to: LeanType::Num(Num::Complex),
        } if inner.ty == Some(LeanType::Num(Num::Real)) => {
            Some(forms::ascriptions_dropped(inner))
        }
        _ => None,
    };
    let (Some((l, r)), Some((cl, cr))) = (sides(says), sides(claim)) else {
        return false;
    };
    let real = |p: &Printed| Some(forms::ascriptions_dropped(p));
    real_cast(&l) == real(&cl) && real_cast(&r) == real(&cr)
}

/// `Real.sqrt a` of the letter a.
fn real_sqrt(letter: &Printed) -> Printed {
    Printed::applied(
        "Real.sqrt",
        Source::Mathlib,
        vec![letter.clone()],
        LeanType::Num(Num::Real),
    )
}

/// What `term` writes under `Real.sqrt`, each as it stands there.
fn real_radicands(term: &Printed) -> Vec<&Printed> {
    term.walk()
        .into_iter()
        .filter_map(|n| match &n.kind {
            TermKind::App { head, args, .. } if is_constant(head, "Real.sqrt") => {
                match args.as_slice() {
                    [doc::Arg::Explicit(of)] => Some(uncast(of)),
                    _ => None,
                }
            }
            _ => None,
        })
        .collect()
}

/// The letters of `term` that are written under `Real.sqrt`, by their names.
fn real_roots(term: &Printed) -> BTreeSet<String> {
    real_radicands(term)
        .into_iter()
        .filter_map(|of| match &of.kind {
            TermKind::Letter(name) => Some(name.clone()),
            _ => None,
        })
        .collect()
}

impl<'a> Proof<'a> {
    /// Each square root that `one` and `other` between them write in both
    /// forms, where the record shows what it is the root of at least 0: a
    /// letter, or a term such as Heron's s·(s − a)·…, the complex power's
    /// casts pushed in, `(↑s * (↑s - ↑a))`, against the real root's `s * (s -
    /// a)`, one term once its casts are dropped.
    pub(super) fn roots_apart(&self, one: &Printed, other: &Printed) -> Vec<RootApart> {
        let mut real = real_radicands(one);
        real.extend(real_radicands(other));
        let mut out: Vec<RootApart> = Vec::new();
        for root in one.walk().into_iter().chain(other.walk()) {
            let Some(radicand) = half_power(root, Num::Complex) else {
                continue;
            };
            let found = out.iter().any(|r| r.complex.untyped() == root.untyped());
            let dropped = forms::casts_dropped(radicand);
            let Some(&of) = real.iter().find(|r| forms::casts_dropped(r) == dropped)
            else {
                continue;
            };
            if found {
                continue;
            }
            let Some(nonneg) = self.radicand_nonneg(of) else {
                continue;
            };
            let real = Printed::cast(real_sqrt(of), LeanType::Num(Num::Complex));
            out.push(RootApart {
                equation: one_root(root, &real, nonneg),
                complex: root.clone(),
                real,
            });
        }
        out
    }

    /// That `of`, as Lean writes it in ℝ, is at least 0, where the record
    /// has a bound of it.
    fn radicand_nonneg(&self, of: &Printed) -> Option<Printed> {
        let of = of.untyped();
        self.writer
            .bounds
            .terms
            .iter()
            .filter(|b| b.least >= 0)
            .find(|b| {
                self.writer
                    .number_fixed(&b.term, Num::Real)
                    .built()
                    .is_some_and(|p| forms::ascriptions_dropped(&p) == of)
            })
            .and_then(|b| self.bound_nonneg(b))
    }

    /// That the letter of this Lean name is at least 0, where the record has
    /// a bound of it.
    fn root_nonneg(&self, name: &str) -> Option<Printed> {
        self.writer
            .bounds
            .terms
            .iter()
            .filter(|b| b.least >= 0 && b.term.is_name())
            .find(|b| super::super::names::letter(&b.term.text()) == name)
            .and_then(|b| self.bound_nonneg(b))
    }

    /// The proof of `wanted` from `proof` of `says`, the two apart in how
    /// they write a root (`roots_apart`): the complex power read as the real
    /// root in each, and the casts moved. None where they write no root
    /// apart, or the cast table does not say the casts of what is left move.
    pub(super) fn roots_crossed(
        &self,
        proof: &Printed,
        says: &Printed,
        wanted: &Printed,
    ) -> Option<Tactic> {
        let roots = self.roots_apart(says, wanted);
        let read =
            |term: &Printed| roots.iter().fold(term.clone(), |t, r| r.read_in(&t));
        // A real power 1/2 the claim writes is the real root, `a ^ (1 / 2 :
        // ℝ)` read as `Real.sqrt a`, by `Real.sqrt_eq_rpow` turned.
        let halves: Vec<Printed> = wanted
            .walk()
            .into_iter()
            .filter(|n| real_half_power(n).is_some())
            .cloned()
            .collect();
        let goal = halves.iter().fold(read(wanted), |t, half| {
            let letter = real_half_power(half).unwrap_or(half);
            super::terms::with_term_put(&t, half, &real_sqrt(letter))
        });
        // What is left meets by its casts: the claim's two sides each cast to
        // ℂ, as Heron's item states its area and root, is the claim by the
        // cast's injectivity, the casts of both pushed in;
        // else by the tactic the cast table gives, as a cited line's are
        // (`Proved::Cast`), `norm_cast` where it takes the one across to the
        // other, `push_cast` where it moves every cast of both.
        let read_says = read(says);
        let close = match () {
            _ if sides_cast_to_complex(&read_says, &goal) => {
                let pushed = doc::Proof::By(Tactic::Seq(vec![
                    t::push_cast(Some(t::at_h(true))),
                    Tactic::Exact(t::hyp(HELD)),
                ]));
                Tactic::Exact(Printed::applied(
                    "Complex.ofReal_injective",
                    Source::Mathlib,
                    vec![t::by_term(pushed)],
                    LeanType::Prop,
                ))
            }
            _ if super::super::casts::norm_cast_crosses(&read_says, &goal) => {
                t::exact_mod_cast(t::hyp(HELD))
            }
            _ if super::super::casts::push_cast_moves_all_in_sides(&read_says)
                && super::super::casts::push_cast_moves_all_in_sides(&goal) =>
            {
                Tactic::Seq(vec![
                    t::push_cast(Some(t::at_h(true))),
                    Tactic::Exact(t::hyp(HELD)),
                ])
            }
            _ => return None,
        };
        if roots.is_empty() {
            return None;
        }
        let rules = |term: &Printed| -> Vec<doc::Rule> {
            roots
                .iter()
                .filter(|r| r.stands_in(term))
                .map(|r| t::forwards(r.equation.clone()))
                .collect()
        };
        let mut steps = Vec::new();
        let in_line = rules(says);
        if !in_line.is_empty() {
            let at = TacticArg::At(vec![doc::Location::Hypothesis(HELD.to_string())]);
            steps.push(t::call("rw", vec![TacticArg::Rules(in_line), at]));
        }
        let in_goal = rules(wanted);
        if !halves.is_empty() {
            let turned = vec![t::backwards(t::lemma("Real.sqrt_eq_rpow"))];
            steps.push(t::call("rw", vec![TacticArg::Rules(turned)]));
            // `rw` closes a goal it leaves of two sides alike by `rfl`.
            let alike = matches!(&goal.kind, TermKind::Infix { op, lhs, rhs }
                if *op == Op::EQUALS && lhs.untyped() == rhs.untyped());
            if alike && in_goal.is_empty() {
                return Some(t::on_h(proof, steps));
            }
        }
        if !in_goal.is_empty() {
            steps.push(t::call("rw", vec![TacticArg::Rules(in_goal)]));
        }
        steps.push(close);
        Some(t::on_h(proof, steps))
    }

    /// The rewrites that put each root a claim writes in both forms
    /// (`roots_apart`) as the complex power, for a proof that has the claim
    /// from a statement that writes it so; none of a claim that writes each
    /// root in one form.
    pub(super) fn roots_as_powers(&self, claim: &Printed) -> Vec<doc::Rule> {
        self.roots_of_kinds(claim)
            .into_iter()
            .map(|r| t::backwards(r.equation))
            .collect()
    }

    /// Each letter's root `claim` writes under `Real.sqrt` where it writes
    /// another letter's as the complex power, and the record shows the
    /// letter at least 0.
    fn roots_of_kinds(&self, claim: &Printed) -> Vec<RootApart> {
        let Some(power) = claim.walk().into_iter().find(|n| complex_root(n).is_some())
        else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for name in real_roots(claim) {
            let Some(nonneg) = self.root_nonneg(&name) else {
                continue;
            };
            let letter = Printed::letter(&name, LeanType::Num(Num::Real));
            let complex = LeanType::Num(Num::Complex);
            let real = Printed::cast(
                Printed::applied(
                    "Real.sqrt",
                    Source::Mathlib,
                    vec![letter.clone()],
                    LeanType::Num(Num::Real),
                ),
                complex.clone(),
            );
            let TermKind::Infix { op, rhs, .. } = &power.kind else {
                continue;
            };
            let root = Printed::infix(
                *op,
                Printed::cast(letter, complex.clone()),
                (**rhs).clone(),
                complex,
            );
            out.push(RootApart {
                equation: one_root(&root, &real, nonneg),
                complex: root,
                real,
            });
        }
        out
    }
}

/// `(show (a : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt a : ℂ) by rw [Real.sqrt_eq_rpow,
/// Complex.ofReal_cpow h]; norm_num)`.
fn one_root(complex: &Printed, real: &Printed, nonneg: Printed) -> Printed {
    let says =
        Printed::infix(Op::EQUALS, complex.clone(), real.clone(), LeanType::Prop);
    let power = Printed::applied(
        "Complex.ofReal_cpow",
        Source::Mathlib,
        vec![nonneg],
        LeanType::Prop,
    );
    let rules = vec![
        t::forwards(t::lemma("Real.sqrt_eq_rpow")),
        t::forwards(power),
    ];
    shown(
        says,
        doc::Proof::By(Tactic::Seq(vec![
            t::call("rw", vec![TacticArg::Rules(rules)]),
            t::call("norm_num", vec![]),
        ])),
    )
}
