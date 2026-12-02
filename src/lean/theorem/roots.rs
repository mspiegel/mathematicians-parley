//! A square root Lean writes in two forms. √a of a real a the lines show at
//! least 0 is `Real.sqrt a`, and of any other the complex power set.mm
//! reads it as, `(a : ℂ) ^ (1 / 2 : ℂ)`. Where one statement has the one form
//! and one the other, they are one root wherever `0 ≤ a`, which the record
//! shows of each root it has written as `Real.sqrt` (`Bound`).

use std::collections::BTreeSet;

use super::super::doc::{LeanType, Source};
use super::super::templates::Num;
use super::super::{doc, tactics as t};
use super::*;

/// A letter's square root that two statements write in the two forms.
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

/// The letter `term` is the complex square root of, the a of `(a : ℂ) ^ (1 /
/// 2 : ℂ)`; None for any other term.
fn complex_root(term: &Printed) -> Option<&Printed> {
    let TermKind::Infix { op, lhs, rhs } = &term.kind else {
        return None;
    };
    let letter = uncast(lhs);
    let half = matches!(&uncast(rhs).kind, TermKind::Infix { op, lhs, rhs }
        if *op == Op::DIVIDE
            && matches!(&uncast(lhs).kind, TermKind::Numeral(n) if n == "1")
            && matches!(&uncast(rhs).kind, TermKind::Numeral(n) if n == "2"));
    let complex = rhs.ty == Some(LeanType::Num(Num::Complex));
    let is_letter = matches!(letter.kind, TermKind::Letter(_));
    (*op == Op::POWER && half && complex && is_letter).then_some(letter)
}

/// The letters of `term` that are written under `Real.sqrt`, by their names.
fn real_roots(term: &Printed) -> BTreeSet<String> {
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
        .filter_map(|of| match &of.kind {
            TermKind::Letter(name) => Some(name.clone()),
            _ => None,
        })
        .collect()
}

impl<'a> Proof<'a> {
    /// Each letter's square root that `one` and `other` between them write in
    /// both forms, where the record shows the letter at least 0.
    pub(super) fn roots_apart(&self, one: &Printed, other: &Printed) -> Vec<RootApart> {
        let mut real = real_roots(one);
        real.extend(real_roots(other));
        let mut out: Vec<RootApart> = Vec::new();
        for root in one.walk().into_iter().chain(other.walk()) {
            let Some(letter) = complex_root(root) else {
                continue;
            };
            let TermKind::Letter(name) = &letter.kind else {
                continue;
            };
            let found = out.iter().any(|r| r.complex.untyped() == root.untyped());
            if found || !real.contains(name) {
                continue;
            }
            let Some(nonneg) = self.root_nonneg(name) else {
                continue;
            };
            let real = Printed::cast(
                Printed::applied(
                    "Real.sqrt",
                    Source::Mathlib,
                    vec![letter.clone()],
                    LeanType::Num(Num::Real),
                ),
                LeanType::Num(Num::Complex),
            );
            out.push(RootApart {
                equation: one_root(root, &real, nonneg),
                complex: root.clone(),
                real,
            });
        }
        out
    }

    /// That the letter of this Lean name is at least 0, where the record has
    /// a bound of it.
    fn root_nonneg(&self, name: &str) -> Option<Printed> {
        self.writer
            .bounds
            .terms
            .iter()
            .filter(|b| b.least >= 0 && b.term.is_name())
            .find(|b| super::super::names::letter(&b.term.text) == name)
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
        let crosses =
            super::super::casts::norm_cast_crosses(&read(says), &read(wanted));
        if roots.is_empty() || !crosses {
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
            let at = TacticArg::At(vec![doc::Location::Hypothesis("h".to_string())]);
            steps.push(t::call("rw", vec![TacticArg::Rules(in_line), at]));
        }
        let in_goal = rules(wanted);
        if !in_goal.is_empty() {
            steps.push(t::call("rw", vec![TacticArg::Rules(in_goal)]));
        }
        steps.push(t::exact_mod_cast(t::hyp("h")));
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
