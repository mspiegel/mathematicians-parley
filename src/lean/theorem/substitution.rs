//! Proof methods: a recorded substitution written out.

use crate::lean::names::{outside_label, HELD};
use std::collections::{BTreeMap, BTreeSet};
use std::{iter, mem};

use super::super::congruence::PutAt;
use super::super::doc::{Arg, LeanType, Location, Op, TacticArg, TermKind};
use super::super::expr::{letter_type_of, NaturalForm};
use super::super::templates::Num;
use super::super::{doc, sets, tactics as t};
use super::*;
use crate::checker::record::{
    Besides, DomainSaid, ShownBy, Substituted, SubstitutedInto,
};
use crate::citing::bounds::Bound;
use crate::citing::finite;
use crate::corpus::proof;
use crate::corpus::skeleton::Source;
use crate::formula::symbol::Symbol;
use crate::lean::doc::{forms, CountForm};
use crate::matching;
use crate::matching::{Binding, Meeting};
use crate::notations::{
    APPLICATION, BY_CASES, CARDINALITY, EMPTY_SET, FINITE, FOR_ALL, LOGICAL_NOT,
    MEMBERSHIP, MOD, NUMBER_SYSTEMS, NUMERAL,
};
use crate::rules::System;

/// How an equation of functions on sets puts the one for the other where it
/// is applied (`Proof::agreeing_at`).
struct AgreeAt {
    /// The equation's value at each point a line or a `let` places in the
    /// domain, `e.value hc`.
    values: Vec<Printed>,
    /// Whether it is applied at a letter a "for all" or a "there is" gives.
    members: bool,
}

/// The equation of a putting, as what it is put into may take it
/// (`Proof::equation_put`).
struct EquationPut {
    proof: Printed,
    /// Whether it is of two functions on their domains, `SameFunction f g A
    /// B`, where Lean's equation of the page's two is of members of a set of
    /// functions.
    on_domains: bool,
}

/// Whether the function put for at `place` stands there applied, the f of
/// f(x).
fn applied_at(rec: &Substituted, place: &[usize]) -> bool {
    place.split_last().is_some_and(|(hole, above)| {
        *hole == 0
            && at_path(&rec.start, above).is_some_and(|n| n.notation() == APPLICATION)
    })
}

impl<'a> Proof<'a> {
    /// `substitute`: the claim is a line, or the left side of a calculation's
    /// link, with a term put for another by an equation, which a line says
    /// or arithmetic works out.
    /// A substitution as the checker recorded it (`CheckedTheorem::
    /// substituted`): what the equation is put into, written with each place
    /// it is put at as one fresh letter of the type the term put for has
    /// there, the motive; and the equation's proof, turned where the record
    /// puts its left side for its right. Put into a line, `Eq.subst` along
    /// the motive takes the line to the claim; put into a side of the claim
    /// `t = t′`, `congrArg` of the motive is the claim, turned where the side
    /// is its right. Either is closed by `exact_mod_cast`, as a numeral put
    /// where the claim writes it in a wider type is written with its cast.
    /// Declined where the record has none. A row of a `substitute` step
    /// (`SubstitutedInto::RowAbove`) is put into the row above as into a
    /// line, its change proved by its reason; a step's own equation from no
    /// line, by its proof (`GivenEquation`). A putting that meets the claim
    /// turned round (`Meeting::turned`), `b ≡ c` of the claim `c ≡ b`, turns
    /// the goal first, `symm`, and proves it as written; one with an equation
    /// turned inside it (`Meeting::turns`) is proved as the line has it, and
    /// the equation turned there.
    pub(super) fn substituted_by_record(
        &self,
        line: usize,
        sentence: Option<usize>,
        claim: &Node,
        row: Option<&GivenEquation>,
        writer: &Writer,
    ) -> Route<super::super::doc::Proof> {
        let recorded = self.substitution_record(
            line,
            sentence,
            row.is_some_and(|r| r.above.is_some()),
        );
        // An equation inside the claim turned round, one sentence's of "A. 5 =
        // f(x)": the claim with it as the line has it is proved, and that
        // equation turned at its place. A denial, `y ≠ x`, is turned whole.
        let inside = recorded.map(|r| &r.meeting).filter(|met| {
            claim.notation() != LOGICAL_NOT
                && !met.turns.is_empty()
                && !met.turns.iter().any(Vec::is_empty)
        });
        let turned_after = |met: &Meeting| {
            let Some(as_made) = met.with_turned(claim) else {
                return Route::no("a turned equation where the claim has none");
            };
            let says = match writer.formula(&as_made) {
                Route::Built(p) => p,
                Route::Declined(d) => return Route::Declined(d),
            };
            let made =
                self.substituted_as_written(line, sentence, &as_made, row, writer);
            let made = match made {
                Route::Built(p) => t::bracket(shown(says.clone(), p)),
                Route::Declined(d) => return Route::Declined(d),
            };
            match super::terms::turned_at(made, &says, &met.turns) {
                Some(p) => Route::Built(doc::Proof::Term(p)),
                None => Route::no("an equation turned where no lemma turns it"),
            }
        };
        if let Some(met) = inside {
            return turned_after(met);
        }
        let turned = recorded.is_some_and(|r| r.meeting.turned);
        let proof = self.substituted_as_written(line, sentence, claim, row, writer);
        // An equation what the putting makes is compared with as the claim
        // writes it, two counts of sets: the claim as the line has it, and
        // the whole of it turned.
        let whole = recorded.map(|r| &r.meeting).filter(|met| {
            proof.is_declined()
                && claim.notation() == EQUALITY
                && met.turns.iter().any(Vec::is_empty)
        });
        if let Some(met) = whole {
            return proof.or_try(|| turned_after(met));
        }
        match turned {
            false => proof,
            true => proof.map(|p| {
                let rest = match p {
                    doc::Proof::Term(t) => Tactic::Exact(t),
                    doc::Proof::By(t) => t,
                    // On one line, the `by` of a `have` takes in all that
                    // follows it, so it is bracketed.
                    doc::Proof::Block(ts) => Tactic::Seq(
                        ts.into_iter()
                            .map(super::conversions::have_bracketed)
                            .collect(),
                    ),
                };
                // `symm` turns a relation; a denial of an equation, `¬ y =
                // v j`, which `symm` does not take, is turned by `Ne.symm`.
                let denial = matches!(
                    (claim.notation(), claim.children()),
                    (LOGICAL_NOT, [inner])
                        if inner.notation() == EQUALITY
                );
                let turn = match denial {
                    true => super::super::tactics::call(
                        "apply",
                        vec![super::super::doc::TacticArg::Term(
                            super::super::tactics::lemma("Ne.symm"),
                        )],
                    ),
                    false => super::super::tactics::call("symm", vec![]),
                };
                doc::Proof::By(Tactic::Seq(vec![turn, rest]))
            }),
        }
    }

    /// What closes a recorded putting: the identity elements it leaves and
    /// the claim drops, and the casts back the step names. A putting that
    /// makes the claim only turned round, or with a listed set's members in
    /// another order (`Substituted::meeting`), is no motive's: the claim is
    /// not the line with the equation put in. Another spelling of the same
    /// notation, `0 < x` of `x > 0`, is one Lean writes alike or unfolds
    /// (`Meeting::respells`), and a bound letter named otherwise, `∏ k ∈ s, k`
    /// of `∏ x ∈ s, x`, is no difference to it. `natural_put_whole` is whether a natural
    /// number is put for a letter written by its `toNat`.
    pub(super) fn put_closing(
        &self,
        rec: &Substituted,
        [was, now]: [&Node; 2],
        (line, claim): (usize, &Node),
        cast_to_nat: bool,
        natural_put_whole: bool,
    ) -> Route<PutClosing> {
        let m = &rec.meeting;
        // Parts of a notation that stand in no order, put in another order
        // than the claim writes them: what the putting makes, turned to the
        // claim by the notation's swap lemmas (`PutClosing::made`).
        let turnable =
            !m.flips.is_empty() && super::terms::flips_turned(&self.writer, m);
        if m.permuted && !turnable {
            return Route::no("a putting that meets the claim other than as written");
        }
        let turn =
            match turnable {
                true => {
                    let put = matching::put_at_places(&rec.start, &rec.put.places, now);
                    // A line put into is a formula; a side of the claim, a
                    // number in the type it is computed in.
                    let made = self.writer.formula(&put).built().or_else(|| {
                        let at = self.writer.carrier(&put).built()?;
                        self.writer.number(&put, at).built()
                    });
                    // The checker met what the putting makes, first, with the
                    // claim (`Substituted::meeting`).
                    match made.and_then(|_| {
                        super::terms::flip_rewrites(
                            &self.writer,
                            &m.flips,
                            super::terms::Toward::FromFirst,
                        )
                    }) {
                        Some(rewrites) => rewrites,
                        None => return Route::no(
                            "a putting that meets the claim in an order no lemma turns",
                        ),
                    }
                }
                false => Vec::new(),
            };
        // The identity elements the putting leaves and the claim drops, as
        // the record names them, `1·x` as `x` by `one_mul`.
        let dropped: Option<Vec<&'static str>> =
            m.identities().map(identity_lemma).collect();
        let Some(mut dropped) = dropped else {
            return Route::no("an identity element dropped that no lemma names");
        };
        // A natural number put for a letter written by its `toNat` leaves
        // the `toNat` of its cast, which is it.
        if natural_put_whole {
            dropped.push("Int.toNat_natCast");
        }
        // Dropped with the casts pushed, as rewrites `push_cast` takes beside
        // its own: a numeral put where the claim has it in a wider type is
        // cast, `((1 : ℤ) : ℝ) * x`, which `one_mul` meets only as `1 * x`,
        // and `push_cast` may drop the identity itself.
        // Where a side holds a cast of a `toNat`, the casts back of the
        // whole numbers the step names (`Writer::whole_back`), which take
        // `((2^p − 1).toNat : ℤ)` in the goal to the integer the line says.
        let backs: Vec<Printed> = [was, now]
            .iter()
            .filter_map(|n| self.writer.whole_back(n))
            .collect();
        let wanted = self.claim_as_stated(line, claim);
        let turn_goal = !turn.is_empty()
            && wanted.as_ref().is_some_and(|w| {
                super::terms::writes_first_way(&self.writer, &m.flips, w)
            });
        Route::Built(PutClosing {
            cast_to_nat,
            dropped,
            backs,
            wanted,
            turn,
            turn_goal,
        })
    }

    /// How the places a recorded putting is made at are written: which of
    /// the exponents stay natural numbers, which are said whole, which are
    /// integers. `writer` is the step's, which knows how the lines and the
    /// claim write the terms where a natural number is wanted; `knowing` adds
    /// what the step's lines bound.
    pub(super) fn put_exponents(
        &self,
        rec: &Substituted,
        [left, right]: [&Node; 2],
        [was, now]: [&Node; 2],
        writer: &Writer,
        knowing: &Writer,
    ) -> PutExponents {
        // A side holding a cast of a `toNat`, `((2^p − 1).toNat : ℤ)`, which
        // `push_cast` moves only knowing the term is not negative: what the
        // motive makes is the claim as it stands, closed with no cast moved.
        // A `toNat` with no cast over it, an exponent's `2 ^ m.toNat`, is a
        // term like any other.
        let cast_to_nat = [left, right].iter().any(|side| {
            self.writer
                .formula(side)
                .built()
                .or_else(|| {
                    self.writer
                        .number(side, super::super::templates::Num::Int)
                        .built()
                })
                .is_some_and(|p| casts_a_to_nat(&p))
        });
        // A place that is an exponent is written by what the page says of
        // its term, `(−1)^m.toNat` of m said a whole number. Where the page
        // says so of the term put for and of the term put, and neither is a
        // natural-number letter written as it stands, the motive's letter is
        // said whole as well (`Writer::wholes`), and its exponent is written
        // as theirs are; any other exponent declines.
        let exponent = rec
            .put
            .places
            .iter()
            .any(|p| place_is_exponent(&rec.start, p));
        let form = |n: &Node| writer.natural_form(n);
        // An equation of natural numbers put at exponents, φ(n) = |S| put in
        // a^φ(n), or at a count of a finite set, |{a}| = 1 put in |{a}| ≤
        // |A|: Lean writes either as a natural number, so the equation is put
        // there in ℕ, stated so first (`e_nat`), and the motive's letter is
        // of ℕ. At a count the term put is a natural number as it stands: an
        // integer said whole, u of u = |T|, is its `toNat` in ℕ, which the
        // count's cast does not take back to u, so the equation is put as it
        // stands.
        let natural_place = |p: &Vec<usize>| {
            place_is_exponent(&rec.start, p)
                || (at_path(&rec.start, p)
                    .is_some_and(|n| self.writer.finite_count(n).is_some())
                    && natural_form_named(knowing, now) == NaturalForm::AsItIs)
        };
        let natural_exponent = !rec.put.places.is_empty()
            && rec.put.places.iter().all(natural_place)
            && form(was) == NaturalForm::AsItIs
            && natural_form_named(knowing, now) != NaturalForm::Integer;
        // Else the motive's letter is written as Lean writes the exponents
        // at both its values (`Writer::natural_form`): as its `toNat` where
        // both are, a numeral put counting so, since its `toNat` works out
        // (`Int.reduceToNat`), and a natural number put, the `toNat` of its
        // cast, which is it (`Int.toNat_natCast`); else an integer, its power
        // an integer one, converted to the claim's after (`int_exponent`,
        // `powers_converted_at`), each exponent's fact from the record. A
        // difference put for a whole letter, p − 1 for k, leaves it an
        // integer.
        let natural_put = form(now) == NaturalForm::AsItIs && now.notation() != NUMERAL;
        let now_to_nat =
            form(now) == NaturalForm::ToNat || now.notation() == NUMERAL || natural_put;
        // Put inside an exponent, 0 for j in (−1)^(j·k), where the exponent is
        // written as its `toNat` at both values: the motive's letter is said
        // whole, which makes its exponent one too where its build keeps a
        // whole number whole, j·k and not j − 1.
        let put = mark_places(&rec.start, &rec.put.places, now);
        let whole_inside = !rec.put.places.is_empty()
            && rec.put.places.iter().all(|p| {
                exponent_around(p, &rec.start).is_some_and(|up| {
                    [&rec.start, &put].into_iter().all(|at| {
                        at_path(at, up).is_some_and(|e| form(e) == NaturalForm::ToNat)
                    })
                })
            });
        let whole_was = whole_inside
            || exponent
                && !natural_exponent
                && form(was) == NaturalForm::ToNat
                && now_to_nat;
        PutExponents {
            cast_to_nat,
            natural_exponent,
            // Inside an exponent the `toNat` is of more than the term put.
            natural_put: natural_put && !whole_inside,
            whole_was,
            int_exponent: exponent && !natural_exponent && !whole_was,
        }
    }

    /// A putting at no place: the line it is put into is the claim once the
    /// theorem's outside defines are written out, as Lean has both
    /// (`Substituted::put`). Put into a side of the claim, the two sides are
    /// one term once a phrase is written out, `2 * ((x + y) / 2)` of
    /// `2·(the average of x and y)`, and the claim is its identity. Put into
    /// the row above, that row is the claim as Lean has both.
    fn put_at_no_place(
        &self,
        rec: &Substituted,
        line: usize,
        claim: &Node,
        row: Option<&GivenEquation>,
    ) -> Route<super::super::doc::Proof> {
        let Some(wanted) = self.claim_as_stated(line, claim) else {
            return Route::no("a claim Lean states no form of");
        };
        let ProofSays { proof, says } = match (&rec.into, row) {
            (SubstitutedInto::Line(at), _) => match self.line_says(at) {
                Route::Built(both) => both,
                Route::Declined(d) => return Route::Declined(d),
            },
            (SubstitutedInto::ClaimSide(_), _) => {
                return Route::Built(doc::Proof::Term(
                    super::super::sets::identity_proof(&wanted),
                ));
            }
            (
                SubstitutedInto::RowAbove,
                Some(GivenEquation {
                    above:
                        Some(super::super::algebra::Cited {
                            proof,
                            says: Some(says),
                            ..
                        }),
                    ..
                }),
            ) => ProofSays {
                proof: proof.clone(),
                says: says.clone(),
            },
            _ => return Route::no("a putting at no place into no line"),
        };
        match self.proof_meeting(proof, &says, &wanted) {
            Some(proved) => Route::Built(doc::Proof::By(Tactic::Exact(proved.term()))),
            None => Route::no(
                "a line put at no place that Lean states otherwise than the claim",
            ),
        }
    }

    /// Whether Lean writes the two sides of `equation` as one term, apart at
    /// most in the letters their binders bind: of two functions, each
    /// function and its domain (`Writer::function_equality`).
    fn one_term_in_lean(&self, equation: &Node) -> bool {
        let (EQUALITY, [left, right]) = (equation.notation(), equation.children())
        else {
            return false;
        };
        if self.writer.function_equality(equation).is_some() {
            let function = |side: &Node| self.writer.function_printed(side).built();
            let domain = |side: &Node| self.writer.the_domain(side).built();
            return written_alike(function(left), function(right))
                && written_alike(domain(left), domain(right));
        }
        let Route::Built(written) = self.writer.formula(equation) else {
            return false;
        };
        match &terms::bare_term(&written).kind {
            TermKind::Infix { op, lhs, rhs } if op.symbol == "=" => {
                written_alike(Some((**lhs).clone()), Some((**rhs).clone()))
            }
            _ => false,
        }
    }

    /// The equation a recorded putting uses, facing as the record puts it:
    /// the line's part the record names, turned where the line says it the
    /// other way round; a row's change, which its reason proves as the record
    /// writes it.
    pub(super) fn putting_equation(
        &self,
        rec: &Substituted,
        row: Option<&GivenEquation>,
    ) -> Route<PuttingEquation> {
        // Which way the equation's proof is used: as the record puts it, the
        // side put for on the left.
        let put_facing = |as_said: bool| match as_said != rec.put.turned {
            true => Facing::Straight,
            false => Facing::Turned,
        };
        match (&rec.from, row) {
            (Some(from), _) => {
                let part = match self.line_part(from) {
                    Route::Built(p) => p,
                    Route::Declined(d) => return Route::Declined(d),
                };
                // Which way round the line says the recorded equation
                // (`Substituted::line_facing`).
                let as_said = rec.line_facing != Some(Facing::Turned);
                // A line that writes the equation's terms in another order
                // of a notation's parts than the step does, |CA| for |AC|
                // (`Substituted::equation_flips`): its proof turned to the
                // step's equation, facing as the line does.
                let line_proof = match rec.equation_flips.is_empty() {
                    true => self
                        .counted_as_put(rec, &part, as_said)
                        .unwrap_or_else(|| part.proof.clone()),
                    false => {
                        let Route::Built(stated) = self.writer.formula(&rec.equation)
                        else {
                            return Route::no("an equation the writer does not state");
                        };
                        let to = match as_said {
                            true => stated,
                            false => {
                                super::super::doc::forms::turned_statement(&stated)
                            }
                        };
                        let Some(rewrites) = super::terms::flip_rewrites(
                            &self.writer,
                            &rec.equation_flips,
                            super::terms::Toward::FromSecond,
                        ) else {
                            return Route::no(
                                "an equation written in an order no lemma turns",
                            );
                        };
                        super::terms::rewritten_to(part.proof.clone(), rewrites, &to)
                    }
                };
                let equation = faced(line_proof, put_facing(as_said));
                Route::Built(PuttingEquation { part, equation })
            }
            (None, Some(row)) => {
                let equation = faced(row.change.proof.clone(), put_facing(true));
                Route::Built(PuttingEquation {
                    part: row.change.clone(),
                    equation,
                })
            }
            (None, None) => {
                let proof = self
                    .own_function_equation(rec)
                    .or_else(|| self.outside_equation(rec));
                let Some(proof) = proof else {
                    return Route::no("an equation the record takes from no line");
                };
                let part = super::super::algebra::Cited {
                    node: rec.equation.clone(),
                    proof: proof.clone(),
                    says: None,
                };
                let equation = faced(proof, put_facing(true));
                Route::Built(PuttingEquation { part, equation })
            }
        }
    }

    /// The recorded equation of a name a define of the theorem's file gives,
    /// `b = 1` of `define b := 1`, which stands on no line: the equation
    /// `define_outside` names. None where the equation is of no such name.
    fn outside_equation(&self, rec: &Substituted) -> Option<Printed> {
        let name = rec.equation.children().first().filter(|n| n.is_name())?;
        let (given, _) = self.rec.outside.iter().find(|(n, _)| **n == *name.text())?;
        Some(t::hyp(&outside_label(given)))
    }

    /// The recorded equation of a function the proof's own `let` gives by a
    /// rule, `d·j = g(j)` of `let g(j) = d·j`, which stands on no line: by the
    /// define's equation, whose function the proof holds as its value. None
    /// where the step takes its equation from no such define.
    fn own_function_equation(&self, rec: &Substituted) -> Option<Printed> {
        let step = &self.thm.steps[self.step_now.get()?];
        let Some(Source::At(place)) = &step.just.source else {
            return None;
        };
        let label = place.named();
        if self.header_function_named(label).is_some() {
            return None;
        }
        self.thm.defines.iter().find(|d| d.label == *label)?;
        let define = self.named.get(label)?.first()?;
        let says = self.writer.formula(&rec.equation).built()?;
        let rules = vec![t::forwards(t::hyp(define))];
        Some(t::bracket(super::conversions::shown(
            says,
            doc::Proof::By(t::simp_only(false, None, rules, None)),
        )))
    }

    /// The proof of a line that counts a set in ℕ∞, `A.encard = n`, as the
    /// equation in ℤ a putting takes, `(A.ncard : ℤ) = n`
    /// (`counted_between`), the way round the line says it. None where the
    /// line counts nothing so, or no line shows the set finite.
    fn counted_as_put(
        &self,
        rec: &Substituted,
        part: &super::super::algebra::Cited,
        as_said: bool,
    ) -> Option<Printed> {
        let says = self.line_statement(part).built()?;
        if !says.has_count(CountForm::Extended) {
            return None;
        }
        let stated = self.writer.formula(&rec.equation).built()?;
        let wanted = match as_said {
            true => stated,
            false => forms::turned_statement(&stated),
        };
        if wanted.has_count(CountForm::Extended) {
            return None;
        }
        self.counted_between(&part.proof, &says, &wanted, &[&part.node])
    }

    /// `substituted_by_record` of a putting that makes the claim as written,
    /// or turned round where the goal is turned already. `writer` is the
    /// step's, which knows what the step's lines say of its terms.
    pub(super) fn substituted_as_written(
        &self,
        line: usize,
        sentence: Option<usize>,
        claim: &Node,
        row: Option<&GivenEquation>,
        writer: &Writer,
    ) -> Route<super::super::doc::Proof> {
        let found = self.substitution_record(
            line,
            sentence,
            row.is_some_and(|r| r.above.is_some()),
        );
        let Some(rec) = found else {
            return Route::no("a substitution the checker recorded no way of");
        };
        // Put at no place: the line is the claim once the theorem's outside
        // defines are written out, as Lean has both (`Substituted::put`).
        // So too an equation Lean writes as one term on both sides, f′ =
        // (the map sending t ∈ S to E(t)) with f′ written out as its map:
        // what it puts in is what stood there.
        if rec.put.places.is_empty() || self.one_term_in_lean(&rec.equation) {
            return self.put_at_no_place(rec, line, claim, row);
        }
        let [left, right] = rec.equation.children() else {
            return Route::no("a recorded equation of no two sides");
        };
        let (was, now) = match rec.put.turned {
            false => (left, right),
            true => (right, left),
        };
        let PuttingEquation { part, equation } = match self.putting_equation(rec, row) {
            Route::Built(found) => found,
            Route::Declined(d) => return Route::Declined(d),
        };
        // A term put for that is no number, a set or a group's element: the
        // motive's letter is of its type, and there are no casts to move.
        // ∅ holds what the set put for it does.
        let of_members = match was.notation() == EMPTY_SET {
            true => self.member_letter(was).or_else(|| self.member_letter(now)),
            false => self.member_letter(was),
        };
        if let Some(letter_ty) = of_members {
            let put = PutTerms { was, now };
            return self
                .substituted_members(rec, letter_ty, put, equation, row, line, claim);
        }
        // The step's writer knowing what its own lines bound, its requires
        // lines among them, which an equation stated in ℕ may use, φ(p) =
        // (p − 1).toNat of the requires line p − 1 ∈ ℕ₀, as the checker
        // recorded it (`CheckedTheorem::step_bounds`).
        let Some(said) = self
            .step_now
            .get()
            .and_then(|i| self.rec.step_bounds.get(i))
        else {
            return Route::no(
                "a substitution in a step the checker recorded no bounds of",
            );
        };
        let mut knowing = writer.with_letters(writer.letters.clone());
        knowing.bounds = said.clone();
        let PutExponents {
            cast_to_nat,
            natural_exponent,
            natural_put,
            whole_was,
            int_exponent,
        } = self.put_exponents(rec, [left, right], [was, now], writer, &knowing);
        let whole_letter = |w: &mut Writer, letter: &str| {
            if whole_was {
                w.wholes.insert(
                    letter.to_string(),
                    super::super::expr::System::NonNegative,
                );
            }
        };
        // The motive's letter, of the type the equation's proof states it
        // in, the claim's where the line is widened to it, else the type
        // the term put for has where it stands; and fresh to what it is put
        // into.
        let stated = self
            .line_statement(&part)
            .built()
            .as_ref()
            .and_then(super::super::doc::forms::relation_type)
            .and_then(|t| match t {
                LeanType::Num(n) => Some(n),
                _ => None,
            });
        let ty = match (stated, self.writer.carrier(was)) {
            (Some(n), _) => n,
            (None, Route::Built(n)) => n,
            (None, Route::Declined(d)) => return Route::Declined(d),
        };
        let (ty, equation, in_nat) = match natural_exponent {
            false => (ty, equation, None),
            true => match self.nat_equation(was, now, &equation, &knowing) {
                Route::Built(have) => (
                    super::super::templates::Num::Nat,
                    t::hyp("e_nat"),
                    Some(have),
                ),
                Route::Declined(d) => return Route::Declined(d),
            },
        };
        // What every way out states before its proof: `e_nat`, and `e_w`
        // where the equation is widened (`haves_then`).
        let haves: Vec<Tactic> = in_nat.into_iter().collect();
        let Some(letter) = self.motive_letter(&rec.start) else {
            return Route::no("no fresh letter for a substitution's motive");
        };
        let marked = mark_places(
            &rec.start,
            &rec.put.places,
            &Node::name(was.sort().clone(), letter),
        );
        let mut letters = self.writer.letters.clone();
        letters.insert(letter.to_string(), LetterType::Number(ty));
        let mut inner = self.writer.with_letters(letters);
        whole_letter(&mut inner, letter);
        self.motive_knows(&mut inner, letter, was, now);
        // The motive's letter standing in a slot of whole numbers in a wider
        // type, a range's member, is written as the whole number it is
        // (`Writer::wide_in_slot`), `∃ m : ℤ, (m : ℚ) = t ∧ P m`, where the
        // line Lean writes is so too, the slot's whole numbers. Where the
        // line holds the term as the integer it is, `w ≡ w % p` of a power
        // the step names by its integer, the letter is an integer, as the
        // slot's members are.
        let slot = self.writer.wide_in_slot(&rec.start).map(|(_, whole)| whole);
        let ty = match inner.wide_in_slot(&marked).is_some() && slot.is_none() {
            true => super::super::templates::Num::Int,
            false => ty,
        };
        let closing = match self.put_closing(
            rec,
            [was, now],
            (line, claim),
            cast_to_nat,
            whole_was && natural_put,
        ) {
            Route::Built(closing) => closing,
            Route::Declined(d) => return Route::Declined(d),
        };
        let putting = Putting {
            rec,
            row,
            line,
            claim,
            was,
            now,
            ty,
            equation,
            haves,
            letter,
            marked,
            inner,
            slot,
            int_exponent,
            whole_was,
        };
        match &rec.into {
            SubstitutedInto::Unplaced => {
                Route::no("a putting into a statement no part of the line states")
            }
            SubstitutedInto::Line(_) | SubstitutedInto::RowAbove => {
                self.putting_into_line(putting, &closing)
            }
            SubstitutedInto::ClaimSide(side) if int_exponent => {
                self.putting_into_claim_by_int_exponent(putting, &closing, side)
            }
            SubstitutedInto::ClaimSide(side) => {
                let proof = self.putting_into_claim_side(putting, &closing, side);
                // A claim side that writes a place in another order of the
                // parts of a notation that stands in no order than the
                // equation's side, |AC| for |CA| (`Substituted::place_flips`):
                // the goal turned to the side's order first.
                if rec.place_flips.is_empty() {
                    return proof;
                }
                let Some(rewrites) = super::terms::flip_rewrites(
                    &self.writer,
                    &rec.place_flips,
                    super::terms::Toward::FromSecond,
                ) else {
                    return Route::no("a place written in an order no lemma turns");
                };
                proof.map(|p| {
                    if rewrites.is_empty() {
                        return p;
                    }
                    let rw = t::call(
                        "rw",
                        vec![TacticArg::Rules(
                            rewrites.into_iter().map(t::forwards).collect(),
                        )],
                    );
                    let rest = match p {
                        doc::Proof::Term(term) => vec![Tactic::Exact(term)],
                        doc::Proof::By(tactic) => vec![tactic],
                        doc::Proof::Block(tactics) => tactics,
                    };
                    doc::Proof::Block(iter::once(rw).chain(rest).collect())
                })
            }
        }
    }

    /// The putting made into a line, or into the row above: the equation put
    /// into that line by a motive over the places it is put at.
    pub(super) fn putting_into_line(
        &self,
        p: Putting<'_, 'a>,
        k: &PutClosing,
    ) -> Route<super::super::doc::Proof> {
        let Putting {
            rec,
            row,
            line,
            claim,
            was,
            now,
            ty,
            equation,
            mut haves,
            letter,
            marked,
            slot,
            int_exponent,
            whole_was,
            ..
        } = p;
        let close = |term: Printed| k.close(term);
        let close_as = |term: Printed, says: Option<Printed>| k.close_as(term, says);
        let in_arithmetic =
            |path: &Vec<usize>| self.place_in_line_type(&rec.start, path, ty);
        let whole_letter = |w: &mut Writer, letter: &str| {
            if whole_was {
                w.wholes.insert(
                    letter.to_string(),
                    super::super::expr::System::NonNegative,
                );
            }
        };
        let into = match (&rec.into, row) {
            (SubstitutedInto::Line(at), _) => match self.put_into_line(at) {
                Route::Built(p) => p,
                Route::Declined(d) => return Route::Declined(d),
            },
            (
                _,
                Some(GivenEquation {
                    above: Some(above), ..
                }),
            ) => above.clone(),
            _ => return Route::no("a row's substitution with no row above"),
        };
        // A line that writes a place in another order of the parts of a
        // notation that stands in no order than the equation's side, |BA|
        // for |AB| (`Substituted::place_flips`): turned to the side's order
        // at its places first, so that the motive meets it.
        let into = match rec.place_flips.is_empty() {
            true => into,
            false => {
                let toward = matching::put_at_places(&rec.start, &rec.put.places, was);
                let Route::Built(want) = self.writer.formula(&toward) else {
                    return Route::no("a line put into that the writer does not state");
                };
                let Some(rewrites) = super::terms::flip_rewrites(
                    &self.writer,
                    &rec.place_flips,
                    super::terms::Toward::FromSecond,
                ) else {
                    return Route::no("a place written in an order no lemma turns");
                };
                super::super::algebra::Cited {
                    proof: super::terms::rewritten_to(
                        into.proof.clone(),
                        rewrites,
                        &want,
                    ),
                    says: Some(want),
                    node: into.node,
                }
            }
        };
        // The type the line writes the term put for in. A term of
        // the line's arithmetic, a side or a part of a sum, product or
        // power's base, is written in the line's type, `2^k · 2` in a
        // line of ℚ; any other, a function's argument, in its own,
        // `factorial (4 − 2)` in ℤ, which is the equation's.
        // A line saying a term is a whole number Lean computes wider,
        // `∃ m : ℤ, (m : ℚ) = 2^(r!)·s(r)` of `2^(r!)·s(r) ∈ ℤ`, has its
        // arithmetic in that term's type.
        let member = match (rec.start.notation(), rec.start.children()) {
            (MEMBERSHIP, [term, set]) if set.notation() == NUMBER_SYSTEMS => {
                Some(term.clone())
            }
            _ => self.writer.wide_in_slot(&rec.start).map(|(term, _)| term),
        };
        // A line of relations joined, `a = b or c < d`, has its arithmetic
        // in the widest field its numbers are in. A "for all" or a "there
        // is" is read by what it says of its letter, as its places are.
        let stated = self.line_statement(&into).built();
        let joined = stated.as_ref().is_some_and(|s| {
            matches!(&bare_term(s).kind,
                super::super::doc::TermKind::Infix { op, .. } if matches!(op.symbol, "∨" | "∧"))
        });
        // A "for all" or an "if" the line opens with: the relation under
        // them, `s(i) ≤ s(r) + 2/t` of `∀ i, 0 < i → i ≥ r → …`.
        let under = stated.as_ref().map(|s| {
            let mut at = bare_term(s);
            loop {
                match &at.kind {
                    super::super::doc::TermKind::Quantified {
                        quant: super::super::doc::Quant::ForAll,
                        body,
                        ..
                    } => at = bare_term(body),
                    super::super::doc::TermKind::Infix { op, rhs, .. }
                        if op.symbol == "→" =>
                    {
                        at = bare_term(rhs)
                    }
                    _ => break at.clone(),
                }
            }
        });
        // Of relations joined, the one the places are in: down the first
        // place's path through the "and"s and "or"s to its relation.
        let relation_of_place = || {
            let path = rec.put.places.first()?;
            let mut at = &rec.start;
            for &k in path {
                let connective = at.sort().is("formula")
                    && !matches!(at.notation(), EQUALITY | ORDER | MEMBERSHIP);
                if !connective {
                    break;
                }
                at = at.children().get(k)?;
            }
            match self
                .writer
                .formula(at)
                .built()
                .as_ref()
                .and_then(super::super::doc::forms::relation_type)
            {
                Some(LeanType::Num(n)) => Some(n),
                _ => None,
            }
        };
        // Of a line whose statement relates no numbers at its top, a phrase
        // written out as its meaning, `h has derivative ((n − 1) + 1)·c^(n −
        // 1) at c` as "for all ε … |…| < ε": the type of the term the first
        // place is a part of, ((n − 1) + 1)·c^(n − 1) in ℝ, where it is
        // wider than the equation's.
        let around_place = || {
            let (_, up) = rec.put.places.first()?.split_last()?;
            let parent = at_path(&rec.start, up)?;
            self.writer.carrier(parent).built().filter(|n| *n > ty)
        };
        // Of such a line, the type of the innermost relation the place stands
        // in, read off the statement with the motive's letter there: 4·(1/n)
        // − t is in ℚ by its own parts, and in ℝ as Lean writes it in
        // `|4·(1/n) − t| < ε`.
        let relation_around = || {
            let mut letters = self.writer.letters.clone();
            letters.insert(letter.to_string(), LetterType::Number(ty));
            let mut w = self.writer.with_letters(letters);
            self.motive_knows(&mut w, letter, was, now);
            let said = w.formula(&marked).built()?;
            let named = super::super::names::letter(letter);
            let is_letter =
                |k: &TermKind| matches!(k, TermKind::Letter(l) if *l == named);
            said.walk()
                .into_iter()
                .filter(|t| t.has(is_letter))
                .filter_map(super::super::doc::forms::relation_type)
                .filter_map(|t| match t {
                    LeanType::Num(n) => Some(n),
                    _ => None,
                })
                .next_back()
        };
        // The type the statement casts what stands at every place to, exp(m ·
        // (n/m)) of a real exponential whose argument is computed in ℚ, `t`
        // of `Real.exp (t : ℝ)`: a compound term is written there in that
        // type, `(m : ℝ) * ((n : ℝ) / (m : ℝ))`, and not as the cast of one.
        let cast_at_places = || {
            if was.children().is_empty() || int_exponent || slot.is_some() {
                return None;
            }
            let mut letters = self.writer.letters.clone();
            letters.insert(letter.to_string(), LetterType::Number(ty));
            let mut w = self.writer.with_letters(letters);
            self.motive_knows(&mut w, letter, was, now);
            let said = w.formula(&marked).built()?;
            let named = super::super::names::letter(letter);
            let is_letter = |t: &Printed| matches!(&bare_term(t).kind, TermKind::Letter(l) if *l == named);
            let casts: BTreeSet<Num> = said
                .walk()
                .into_iter()
                .filter_map(|t| match &t.kind {
                    TermKind::Cast {
                        inner,
                        to: LeanType::Num(to),
                    } if is_letter(inner) => Some(*to),
                    _ => None,
                })
                .collect();
            let bare = said
                .walk()
                .into_iter()
                .filter(|t| matches!(&t.kind, TermKind::Letter(l) if *l == named));
            let cast = said.walk().into_iter().filter(
                |t| matches!(&t.kind, TermKind::Cast { inner, .. } if is_letter(inner)),
            );
            match casts.into_iter().collect::<Vec<_>>().as_slice() {
                [one] if *one > ty && bare.count() == cast.count() => Some(*one),
                _ => None,
            }
        };
        let line_type = match under
            .as_ref()
            .and_then(super::super::doc::forms::relation_type)
        {
            Some(LeanType::Num(n)) => Some(n),
            _ if joined => relation_of_place(),
            _ => member
                .and_then(|term| self.writer.carrier(&term).built())
                .or_else(|| {
                    let around = around_place()?;
                    Some(relation_around().map_or(around, |n| n.max(around)))
                }),
        };
        let line_type = line_type.or_else(cast_at_places);
        // Each place's type: the line's for one in its arithmetic,
        // its own for any other; places of one type take one motive.
        let types: BTreeSet<super::super::templates::Num> = rec
            .put
            .places
            .iter()
            .map(|p| match in_arithmetic(p) {
                true => line_type.unwrap_or(ty),
                false => ty,
            })
            .collect();
        // Every place in its own type, and cast up there.
        let types = match types.iter().eq([&ty]) {
            true => BTreeSet::from([cast_at_places().unwrap_or(ty)]),
            false => types,
        };
        let place_type = match types.into_iter().collect::<Vec<_>>().as_slice() {
            [one] => *one,
            // Places of two types, a function's argument in the
            // equation's own and a term of the line's arithmetic in its
            // wider one: the equation put in twice, at the argument as
            // it is, then widened (`e_w`) at the arithmetic of what
            // that makes.
            [own_type, wide] if *own_type == ty && Some(*wide) == line_type => {
                if int_exponent || slot.is_some() {
                    return Route::no(
                        "a substitution at places written in different types",
                    );
                }
                let wide = *wide;
                let (own, arith): (Vec<Vec<usize>>, Vec<Vec<usize>>) = rec
                    .put
                    .places
                    .iter()
                    .cloned()
                    .partition(|p| !in_arithmetic(p));
                let named = Node::name(was.sort().clone(), letter);
                let stage =
                    |start: &Node,
                     places: &[Vec<usize>],
                     at: super::super::templates::Num| {
                        let mut letters = self.writer.letters.clone();
                        letters.insert(letter.to_string(), LetterType::Number(at));
                        let mut w = self.writer.with_letters(letters);
                        // The letter stands for what stands at the places,
                        // as the line is written (`Writer::motive`).
                        w.motive = places
                            .first()
                            .and_then(|p| matching::node_at(start, p))
                            .map(|side| {
                                Rc::new(super::super::expr::Motive {
                                    letter: letter.to_string(),
                                    stands_for: side.clone(),
                                })
                            });
                        w.formula(&mark_places(start, places, &named))
                            .map(|body| lambda(letter, LeanType::Num(at), body))
                    };
                let first_motive = match stage(&rec.start, &own, ty) {
                    Route::Built(m) => m,
                    Route::Declined(d) => return Route::Declined(d),
                };
                let between = matching::put_at_places(&rec.start, &own, now);
                let second_motive = match stage(&between, &arith, wide) {
                    Route::Built(m) => m,
                    Route::Declined(d) => return Route::Declined(d),
                };
                match self.equation_widened(rec, was, now, ty, wide, &equation) {
                    Route::Built(have) => haves.push(have),
                    Route::Declined(d) => return Route::Declined(d),
                }
                let subst = |motive: Printed, eq: Printed, line: Printed| {
                    applied(
                        "Eq.subst",
                        vec![
                            super::super::doc::Arg::Named {
                                name: "motive".to_string(),
                                value: motive,
                            },
                            super::super::doc::Arg::Explicit(eq),
                            super::super::doc::Arg::Explicit(line),
                        ],
                    )
                };
                let first = subst(first_motive, equation, into.proof);
                let second = subst(second_motive, t::hyp("e_w"), first);
                return Route::Built(haves_then(haves, close(second)));
            }
            _ => {
                return Route::no("a substitution at places written in different types")
            }
        };
        // A line in a narrower type than the equation, `F (j + 1) =
        // G j` of ℤ for an equation of ℝ, is stated in the equation's
        // type first (`widened_to`); in a wider, the equation is
        // stated in the line's type, as `widened` states it.
        let (into, place_type) = match place_type < ty {
            false => (into, place_type),
            true => {
                match self.widened_to(
                    &into.node,
                    &into.proof,
                    place_type,
                    ty,
                    &self.writer,
                ) {
                    Route::Built(w) => {
                        haves.extend(w.have);
                        let widened = super::super::algebra::Cited {
                            proof: w.name,
                            says: None,
                            ..into
                        };
                        (widened, ty)
                    }
                    Route::Declined(d) => return Route::Declined(d),
                }
            }
        };
        let equation = match place_type > ty {
            false => equation,
            true => {
                match self.equation_widened(rec, was, now, ty, place_type, &equation) {
                    Route::Built(have) => haves.push(have),
                    Route::Declined(d) => return Route::Declined(d),
                }
                t::hyp("e_w")
            }
        };
        let mut letters = self.writer.letters.clone();
        letters.insert(letter.to_string(), LetterType::Number(place_type));
        let mut inner = self.writer.with_letters(letters);
        whole_letter(&mut inner, letter);
        self.motive_knows(&mut inner, letter, was, now);
        let body = match inner.formula(&marked) {
            Route::Built(b) => b,
            Route::Declined(d) => return Route::Declined(d),
        };
        // The claim is the motive at the new value only where the two
        // are written in one form: a line of a real term written as
        // the whole number it is, `∃ m : ℤ, (m : ℝ) = t ∧ …`, is not
        // the claim of an integer, `f k ∈ …`.
        // Nor the line it is put into: the motive at the old value
        // is that line.
        // A range member Lean computes wider, said as the integer that
        // is it (`wide_range_member`), made from a line that the
        // integer the equation puts for is in the range, at that
        // member alone: that integer, the equation and the line. A
        // line of a wider member too is said by a witness, which the
        // motive carries as any line.
        if wide_range_member(&self.writer, claim)
            && !wide_range_member(&self.writer, &rec.start)
            && rec.put.places == [vec![0]]
        {
            return Route::Built(haves_then(
                haves,
                doc::Proof::By(Tactic::Exact(range_member_made(equation, into.proof))),
            ));
        }
        let claimed = self.claim_as_stated(line, claim);
        let line_said = self.line_statement(&into).built();
        let in_form = |said: &Option<Printed>| {
            said.as_ref().is_some_and(|c| {
                mem::discriminant(&c.kind) == mem::discriminant(&body.kind)
            })
        };
        // A line of the whole number a term is, `∃ m : ℤ, (m : ℚ) =
        // 2 ^ p ∧ Even m`, put into, where the claim says it of the
        // whole number the new term is, `Even (3 ^ q.toNat)`: what
        // the motive gives is said of that number,
        // `parley_witness_at`.
        let witnessed = match (slot, in_form(&line_said), in_form(&claimed)) {
            (_, true, true) => None,
            (Some(whole), true, false) => Some(whole),
            // A line of the whole number a term is, `∃ m : ℤ, (m : ℝ)
            // = M ∧ m ∈ X`, put into where the equation puts an
            // integer for M, `M = (f a : ℝ)`, and the claim says it of
            // that integer, `f a ∈ X`: the line's m, which is f a by
            // the cast being one to one.
            (None, true, false) => {
                let same = Printed::applied(
                    "Int.cast_injective",
                    super::super::doc::Source::Mathlib,
                    vec![applied_to(
                        fields(t::hyp("hm"), &["trans"]),
                        equation.clone(),
                    )],
                    LeanType::Prop,
                );
                return Route::Built(haves_then(
                    haves,
                    doc::Proof::By(Tactic::Seq(vec![
                        Tactic::Obtain {
                            names: vec![
                                "m".to_string(),
                                "hm".to_string(),
                                "hk".to_string(),
                            ],
                            says: None,
                            from: into.proof.clone(),
                        },
                        t::call("rw", vec![TacticArg::Rules(vec![t::backwards(same)])]),
                        Tactic::Exact(t::hyp("hk")),
                    ])),
                ));
            }
            _ => {
                return Route::no(
                    "a motive written in another form than the claim or the line",
                )
            }
        };
        // A place in a slot that takes the term in its own form for the
        // equation's type, |f(p/q)| of a line in ℝ where the equation is in
        // ℂ: the line restated as the motive at the old term, `‖(f (p/q) :
        // ℂ)‖ ≤ …`, which its casts take it to (`exact_mod_cast`).
        let own_form = rec.put.places.iter().any(|p| {
            self.place_in_formula_type(&rec.start, p)
                && !self.place_in_line_type(&rec.start, p, ty)
        });
        // Or a compound term the statement casts up at one place and not at
        // another, `(j + 1 : ℤ)` of `j + 1 ∣ …` and `((j : ℝ) + 1) * N`: the
        // line writes the second in the wider type, and the motive casts its
        // letter.
        let named = super::super::names::letter(letter);
        let cast_up = !was.children().is_empty()
            && body.walk().into_iter().any(|t| {
                matches!(&t.kind, TermKind::Cast { inner, to: LeanType::Num(to) }
                    if *to > place_type
                        && matches!(&bare_term(inner).kind, TermKind::Letter(l) if *l == named))
            });
        let into =
            match cast_up || own_form && line_type.is_some_and(|l| l < place_type) {
                false => into,
                true => {
                    let was_at = match inner.number(was, place_type) {
                        Route::Built(w) => w,
                        Route::Declined(d) => return Route::Declined(d),
                    };
                    let restated = body.substituted(&BTreeMap::from([(
                        super::super::names::letter(letter),
                        was_at,
                    )]));
                    haves.push(Tactic::Have {
                        name: "e_line".to_string(),
                        says: restated,
                        proof: Box::new(doc::Proof::By(t::exact_mod_cast(
                            into.proof.clone(),
                        ))),
                    });
                    super::super::algebra::Cited {
                        proof: t::hyp("e_line"),
                        says: None,
                        ..into
                    }
                }
            };
        let motive = lambda(letter, LeanType::Num(place_type), body.clone());
        let put_in = applied(
            "Eq.subst",
            vec![
                super::super::doc::Arg::Named {
                    name: "motive".to_string(),
                    value: motive,
                },
                super::super::doc::Arg::Explicit(equation),
                super::super::doc::Arg::Explicit(into.proof),
            ],
        );
        if let Some(whole) = witnessed {
            if int_exponent {
                // The motive at the new term says it of an integer power, and
                // the claim of the natural one.
                let said = inner
                    .number_fixed(now, place_type)
                    .built()
                    .map(|n| super::super::doc::forms::substituted(&body, letter, &n));
                let shown =
                    || self.exponents_whole_in(&[claim, &rec.start, was, now], &[]);
                let (Some(said), Some(claimed)) = (said, claimed.as_ref()) else {
                    return Route::no(
                        "a substitution into an exponent of a whole number's line",
                    );
                };
                return self.powers_of_witness(&put_in, &said, claimed, shown).map(
                    |proof| haves_then(haves, doc::Proof::By(Tactic::Exact(proof))),
                );
            }
            let w = match inner.number_fixed(now, whole) {
                Route::Built(w) => w,
                Route::Declined(d) => return Route::Declined(d),
            };
            let lemma = match whole {
                super::super::templates::Num::Nat => "parley_witness_at_nat",
                _ => "parley_witness_at",
            };
            // That the witness is the new term: by its casts, or, a
            // whole number the step names (`named_specs`), by the
            // equation that names it: a line's witness, or a power written
            // out at its exponent's `toNat`, `a ^ (p - 1).toNat`.
            let named = w.names("Classical.choose")
                || w.walk()
                    .iter()
                    .any(|n| matches!(n.kind, super::super::doc::TermKind::ToNat(_)));
            let shows = match named && !self.named_specs.is_empty() {
                false => t::call("norm_cast", vec![]),
                true => Tactic::Seq(vec![
                    t::push_cast(None),
                    t::simp_only(
                        false,
                        None,
                        self.named_specs.iter().cloned().map(t::forwards).collect(),
                        None,
                    ),
                ]),
            };
            let said = Printed {
                kind: super::super::doc::TermKind::App {
                    head: Box::new(t::bridge_lemma(lemma, BridgeModule::PowerTactics)),
                    args: vec![
                        super::super::doc::Arg::Explicit(put_in),
                        super::super::doc::Arg::Explicit(w),
                        super::super::doc::Arg::Explicit(t::by_term(doc::Proof::By(
                            shows,
                        ))),
                    ],
                    explicit: false,
                },
                ty: Some(LeanType::Prop),
            };
            return Route::Built(haves_then(
                haves,
                doc::Proof::By(Tactic::Exact(said)),
            ));
        }
        let closed = match int_exponent {
            false => {
                let says = inner
                    .number(now, place_type)
                    .built()
                    .map(|n| super::super::doc::forms::substituted(&body, letter, &n));
                close_as(put_in, says)
            }
            // The motive at the new term, its power an integer one,
            // converted to the claim's natural power, the exponent's
            // fact from the record.
            true => {
                let now_written = match inner.number_fixed(now, place_type) {
                    Route::Built(p) => p,
                    Route::Declined(d) => return Route::Declined(d),
                };
                let given = BTreeMap::from([(
                    super::super::names::letter(letter),
                    now_written,
                )]);
                let result = body.substituted(&given);
                let met = claimed.as_ref().map(|c| {
                    self.powers_met(
                        &[claim, &rec.start, was, now],
                        &result,
                        c,
                        &put_in,
                        false,
                    )
                });
                match met {
                    Some(PowersMet::Converted(proof)) => *proof,
                    // Nothing left to convert: closed as any other.
                    Some(PowersMet::Alike) => close(put_in),
                    _ => {
                        return Route::no(
                            "a substitution into an exponent of no term said whole",
                        )
                    }
                }
            }
        };
        Route::Built(haves_then(haves, closed))
    }

    /// The putting made into a side of the claim, in an exponent whose term
    /// put for is not said whole: the motive's letter an integer, its power
    /// an integer one, in the calculation's field, and what `congrArg` gives
    /// converted to the claim's natural powers, each exponent's fact from the
    /// record (`powers_converted_at`).
    pub(super) fn putting_into_claim_by_int_exponent(
        &self,
        p: Putting<'_, 'a>,
        k: &PutClosing,
        side: &usize,
    ) -> Route<super::super::doc::Proof> {
        let Putting {
            rec,
            line,
            claim,
            was,
            now,
            ty,
            equation,
            haves,
            letter,
            marked,
            inner,
            whole_was,
            ..
        } = p;
        let close = |term: Printed| k.close(term);
        let at = match self.writer.carrier(&rec.start) {
            Route::Built(n) => n.max(ty).max(self.worked_in.get().unwrap_or(Num::Int)),
            Route::Declined(d) => return Route::Declined(d),
        };
        // An integer power is a field's.
        if !whole_was && at < Num::Rat {
            return Route::no("a substitution into an exponent of no term said whole");
        }
        let body = match inner.number(&marked, at) {
            Route::Built(b) => b,
            Route::Declined(d) => return Route::Declined(d),
        };
        let body = typed_body(&inner, &marked, body, at);
        let (Route::Built(was_written), Route::Built(now_written)) =
            (inner.number_fixed(was, ty), inner.number_fixed(now, ty))
        else {
            return Route::no("a substitution into an exponent of no term said whole");
        };
        let at_value = |v: Printed| {
            body.substituted(&BTreeMap::from([(
                super::super::names::letter(letter),
                v,
            )]))
        };
        let (before, after) = (at_value(was_written), at_value(now_written));
        let motive = lambda(letter, LeanType::Num(ty), body.clone());
        let made = applied(
            "congrArg",
            vec![
                super::super::doc::Arg::Explicit(motive),
                super::super::doc::Arg::Explicit(equation),
            ],
        );
        let (made, result) = match side {
            0 => (
                made,
                Printed::infix(Op::EQUALS, before, after, LeanType::Prop),
            ),
            _ => (
                t::symm(t::bracket(made)),
                Printed::infix(Op::EQUALS, after, before, LeanType::Prop),
            ),
        };
        let met = self.claim_as_stated(line, claim).map(|c| {
            self.powers_met(&[claim, &rec.start, was, now], &result, &c, &made, false)
        });
        match met {
            Some(PowersMet::Converted(proof)) => {
                Route::Built(haves_then(haves, *proof))
            }
            // Nothing left to convert: closed as any other.
            Some(PowersMet::Alike) => Route::Built(haves_then(haves, close(made))),
            _ => Route::no("a substitution into an exponent of no term said whole"),
        }
    }

    /// The putting made into a side of the claim, the equation put there by
    /// `congrArg` over the places it is put at.
    pub(super) fn putting_into_claim_side(
        &self,
        p: Putting<'_, 'a>,
        k: &PutClosing,
        side: &usize,
    ) -> Route<super::super::doc::Proof> {
        let Putting {
            rec,
            claim,
            was,
            now,
            ty,
            equation,
            mut haves,
            letter,
            marked,
            whole_was,
            ..
        } = p;
        let close_as = |term: Printed, says: Option<Printed>| k.close_as(term, says);
        let in_arithmetic =
            |path: &Vec<usize>| self.place_in_line_type(&rec.start, path, ty);
        let whole_letter = |w: &mut Writer, letter: &str| {
            if whole_was {
                w.wholes.insert(
                    letter.to_string(),
                    super::super::expr::System::NonNegative,
                );
            }
        };
        // Written in the wider of the claim side's type and the
        // equation's, and at least the type the claim's sides are computed
        // in, which `congrArg` must make: b ≥ 0 and nothing said of a, a
        // put for b in the real √b makes the complex power √a, so the
        // motive is complex. An equation in a narrower type put only at
        // places of the side's arithmetic is stated in the wider
        // first, as `widened` states it, and the motive's letter is of
        // the wider: cast inside the motive, it would be pushed onto
        // each division, which `push_cast` spells as `Rat.divInt` on
        // one side and not the other. At a place written in its own
        // type, an index or an exponent, the letter keeps the
        // equation's, and an equation of rationals is not put into a
        // wider field so. A side that is a set, {a, b} of "{a, b} =
        // {2kmn, b}", holds its members in their own type, the
        // equation's, and the motive is the set.
        let set_side = !self.writer.is_number(&rec.start);
        let at = match set_side {
            true => ty,
            false => match self.writer.carrier(&rec.start) {
                Route::Built(n) => claim
                    .children()
                    .iter()
                    .filter_map(|c| self.writer.carrier(c).built())
                    // A calculation's row, in the calculation's type.
                    .chain(self.worked_in.get())
                    .fold(n.max(ty), Ord::max),
                Route::Declined(d) => return Route::Declined(d),
            },
        };
        let arithmetic = rec.put.places.iter().all(in_arithmetic);
        if !arithmetic && ty == super::super::templates::Num::Rat && at > ty {
            return Route::no("an equation of rationals put into a wider field");
        }
        let letter_ty = match arithmetic {
            true => at,
            false => ty,
        };
        let equation = match at > ty && arithmetic {
            false => equation,
            true => {
                match self.equation_widened(rec, was, now, ty, at, &equation) {
                    Route::Built(have) => haves.push(have),
                    Route::Declined(d) => return Route::Declined(d),
                }
                t::hyp("e_w")
            }
        };
        let mut letters = self.writer.letters.clone();
        letters.insert(letter.to_string(), LetterType::Number(letter_ty));
        let mut wide = self.writer.with_letters(letters);
        whole_letter(&mut wide, letter);
        self.motive_knows(&mut wide, letter, was, now);
        // A side that is a matrix, t^(k + 1)·F(k + 1 − 1), is the motive
        // as a matrix of its type.
        let matrix_side = rec.start.sort().is("matrix");
        let body = match (matrix_side, set_side) {
            (true, _) => wide.matrix_term(&marked),
            (false, true) => wide.set_term(&marked),
            (false, false) => wide
                .number(&marked, at)
                .map(|body| typed_body(&wide, &marked, body, at)),
        };
        let body = match body {
            Route::Built(b) => b,
            Route::Declined(d) => return Route::Declined(d),
        };
        // What `congrArg` makes: the body at each term, the side the
        // equation is put into first.
        let at = |n: &Node| {
            wide.number(n, letter_ty)
                .built()
                .map(|v| super::super::doc::forms::substituted(&body, letter, &v))
        };
        let says = match (at(was), at(now)) {
            (Some(a), Some(b)) => {
                let (l, r) = match side {
                    0 => (a, b),
                    _ => (b, a),
                };
                Some(Printed::infix(
                    super::super::doc::Op::EQUALS,
                    l,
                    r,
                    LeanType::Prop,
                ))
            }
            _ => None,
        };
        let motive = lambda(letter, LeanType::Num(letter_ty), body);
        let made = applied(
            "congrArg",
            vec![
                super::super::doc::Arg::Explicit(motive),
                super::super::doc::Arg::Explicit(equation),
            ],
        );
        let closed = close_as(
            match side {
                0 => made,
                _ => t::symm(t::bracket(made)),
            },
            says,
        );
        Route::Built(haves_then(haves, closed))
    }

    /// The proof `made` of a claim that counts ∅, where the ∅ the equation
    /// puts is of Lean's `type_put` and the claim's ∅ of another type,
    /// `(f '' ∅).ncard = (∅ : Set α).ncard` with f's values in β: both
    /// counts of ∅ are 0. `made` itself where the claim has no other ∅.
    fn empties_met(
        &self,
        made: Printed,
        type_put: &LeanType,
        line: usize,
        claim: &Node,
    ) -> Printed {
        let other = |t: &Printed| {
            matches!(&t.kind, TermKind::Cast { inner, to }
                if inner.text() == "∅" && to != type_put)
        };
        let apart = self
            .claim_as_stated(line, claim)
            .is_some_and(|c| c.walk().into_iter().any(other));
        match apart {
            true => {
                t::by_term(doc::Proof::By(t::simpa_only(vec!["Set.ncard_empty"], made)))
            }
            false => made,
        }
    }

    /// The motive's writer `w` told what the lines say of both terms its
    /// letter stands for, `was` and `now`, so that the motive writes the
    /// letter as they are written: finite where the set put for is, so a
    /// count of it is `t.ncard`; at least the lesser of their bounds, √a =
    /// √b of a, b ≥ 0 written with Lean's real root.
    pub(super) fn motive_knows(
        &self,
        w: &mut Writer,
        letter: &str,
        was: &Node,
        now: &Node,
    ) {
        if let Some(why) = finite::finite_by(&self.writer.finite, was) {
            w.finite.insert(finite::name_key(letter), why);
        }
        if let (Some(a), Some(b)) = (self.writer.least(was), self.writer.least(now)) {
            w.bounds.terms.push(Bound {
                term: Node::name(was.sort().clone(), letter),
                least: a.min(b),
                said_by: None,
                said_at: None,
            });
        }
        w.motive = Some(Rc::new(super::super::expr::Motive {
            letter: letter.to_string(),
            stands_for: was.clone(),
        }));
    }

    /// A letter for a substitution's motive, fresh to `start`, what the
    /// equation is put into, and to the letters in scope.
    pub(super) fn motive_letter(&self, start: &Node) -> Option<&'static str> {
        let taken = start.names();
        // Where the page uses each of these for itself, t1, t2, ….
        let numbered = (1..).map(|n| Symbol::of(&format!("t{n}")).as_str());
        ["t", "u", "w", "s", "r", "v", "q", "z"]
            .into_iter()
            .chain(numbered)
            .find(|l| {
                !taken.iter().any(|n| n == l) && !self.writer.letters.contains_key(*l)
            })
    }

    /// The type of the term a substitution puts for, where it is no number:
    /// a function, a letter's by its type and a symbol given by recursion's
    /// by the function in its slot (`Writer::function_printed`); a set, by
    /// what it holds; or a member of one, a group's element among them.
    /// None for a number, and for a term the writer has no type for.
    pub(super) fn member_letter(&self, was: &Node) -> Option<LetterType> {
        let function = match self.writer.symbol_applied(was) {
            Some(applied) => applied.slot,
            None => was,
        };
        if function.is_name() {
            if let Some(ty @ (LetterType::Function { .. } | LetterType::Map { .. })) =
                self.writer.letters.get(function.text().as_str())
            {
                return Some(ty.clone());
            }
        }
        // A map given by its values, or a symbol with one in its slot,
        // (f′)⁽ᵐ⁾.
        if self.writer.is_function(was) {
            let printed = self.writer.function_printed(was).built()?;
            return printed.ty.as_ref().and_then(letter_type_of);
        }
        if self.writer.is_number(was) {
            return None;
        }
        if was.sort().is("matrix") {
            let held = self.writer.matrix_term(was).built()?;
            return held.ty.as_ref().and_then(letter_type_of);
        }
        self.writer
            .set_members(was)
            .map(LetterType::Set)
            .or_else(|| {
                self.writer
                    .member_kind(was)
                    .filter(|m| !matches!(m, super::super::expr::Members::Numbers(_)))
                    .map(LetterType::Member)
            })
    }

    /// Whether putting the function `now` for `was` puts another set too:
    /// Lean writes the two functions' domains apart, and `was` stands
    /// somewhere it is not applied, as in `the domain of f` or a phrase,
    /// where what Lean writes holds the domain. A motive's letter is a
    /// function alone, whose place it would take and leave the set.
    fn set_put_with_function(&self, rec: &Substituted, was: &Node, now: &Node) -> bool {
        if self.writer.function_equality(&rec.equation).is_none() {
            return false;
        }
        let domain = |side: &Node| self.writer.the_domain(side).built();
        !written_alike(domain(was), domain(now))
            && !rec.put.places.iter().all(|place| applied_at(rec, place))
    }

    /// The proof `equation` of `was = now`, as what is put where `was`
    /// stands may take it. Of a member of a set of functions and a function
    /// that is none, j(s) = σ, Lean's equation holds the second to its
    /// domain, `j s = heldTo σ X` (`Writer::function_member`). That is what
    /// is wanted where j(s) stands as a member. Where it is applied, at
    /// j(s)(x), the page puts σ(x), and the two are said to agree on X,
    /// `SameFunction (j s) σ X X`. Any other equation is as it was.
    fn equation_put(
        &self,
        rec: &Substituted,
        was: &Node,
        now: &Node,
        equation: Printed,
    ) -> Route<EquationPut> {
        let as_stated = |proof| EquationPut {
            proof,
            on_domains: false,
        };
        let lemma = match (
            self.writer.is_member_map(was),
            self.writer.is_member_map(now),
        ) {
            (true, false) => "LeanBridges.Functions.SameFunction.of_eq_heldTo",
            (false, true) => "LeanBridges.Functions.SameFunction.of_heldTo_eq",
            _ => return Route::Built(as_stated(equation)),
        };
        let applied = |place: &Vec<usize>| applied_at(rec, place);
        if !rec.put.places.iter().any(applied) {
            return Route::Built(as_stated(equation));
        }
        if !rec.put.places.iter().all(applied) {
            return Route::no(
                "a function put both where it is applied and as a member",
            );
        }
        let lemma = t::bridge_lemma(lemma, doc::bridges::BridgeModule::Functions);
        Route::Built(EquationPut {
            proof: applied_to(lemma, t::bracket(equation)),
            on_domains: true,
        })
    }

    /// The proof `equation` of the recorded equation `was = now`, facing
    /// with `was` on the left, as one a motive is carried along. An
    /// equation of two functions on sets (`Writer::function_equality`),
    /// `SameFunction f g A B`, says only that they agree on A, so a motive
    /// may take it only where A is all of the type: `funext fun t => e.2
    /// (Set.mem_univ t)`, or, where B is, by A = B, `funext fun t => e.2
    /// (e.1.symm.subset (Set.mem_univ t))`. Any other equation, of two
    /// functions on the whole type among them, is a plain one already.
    fn functions_equal_everywhere(
        &self,
        recorded: &Node,
        was: &Node,
        now: &Node,
        put: &EquationPut,
    ) -> Route<Printed> {
        let equation = put.proof.clone();
        let member = |side: &Node| self.writer.is_member_map(side);
        let of_members = !put.on_domains && (member(was) || member(now));
        if of_members || self.writer.function_equality(recorded).is_none() {
            return Route::Built(equation);
        }
        let univ = |side: &Node| match self.writer.the_domain(side) {
            Route::Built(d) => Route::Built(super::super::sets::is_univ(&d)),
            Route::Declined(d) => Route::Declined(d),
        };
        let (was_whole, now_whole) = match (univ(was), univ(now)) {
            (Route::Built(a), Route::Built(b)) => (a, b),
            (Route::Declined(d), _) | (_, Route::Declined(d)) => {
                return Route::Declined(d)
            }
        };
        let part = |field: &str| Printed {
            kind: TermKind::Field {
                inner: Box::new(t::bracket(equation.clone())),
                field: field.to_string(),
            },
            ty: None,
        };
        // A letter fresh to the equation and to the letters in scope, so
        // that the equation's own letters are not caught by it.
        let Some(at) = self.motive_letter(recorded) else {
            return Route::no(
                "no fresh letter for the points of an equation of functions",
            );
        };
        let point = Printed {
            kind: TermKind::Letter(at.to_string()),
            ty: None,
        };
        let in_univ = applied("Set.mem_univ", vec![Arg::Explicit(point)]);
        let in_domain = match (was_whole, now_whole) {
            (true, true) if !put.on_domains => return Route::Built(equation),
            (true, _) => in_univ,
            (false, true) => {
                let within = Printed {
                    kind: TermKind::Field {
                        inner: Box::new(t::symm(part("1"))),
                        field: "subset".to_string(),
                    },
                    ty: None,
                };
                Printed {
                    kind: TermKind::App {
                        head: Box::new(within),
                        args: vec![Arg::Explicit(in_univ)],
                        explicit: false,
                    },
                    ty: Some(LeanType::Prop),
                }
            }
            (false, false) => {
                return Route::no(
                    "an equation of functions on sets, neither all of its type, put in a motive",
                )
            }
        };
        let agree = Printed {
            kind: TermKind::App {
                head: Box::new(part("2")),
                args: vec![Arg::Explicit(in_domain)],
                explicit: false,
            },
            ty: Some(LeanType::Prop),
        };
        let everywhere = Printed {
            kind: TermKind::Lambda {
                letters: vec![at.to_string()],
                body: Box::new(agree),
            },
            ty: None,
        };
        Route::Built(applied("funext", vec![Arg::Explicit(everywhere)]))
    }

    /// `substituted_by_record` of a function put for another, `was`:
    /// `simpa only [↓def_has_derivative_congr_f (h' := e), e.value hc] using
    /// l`, the lemma of each phrase that says something of `was`
    /// (`Congruences::putting`) at the equation e, taken at the phrase
    /// before what is inside it, and e's value at each point `was` is
    /// applied at (`agreeing_at`), in the line put into and in the claim
    /// alike; of `the domain of f`, `e.1`, and of `f : D → ℝ`, `e.mapsTo` or
    /// `e.hasType` (`type_put`). Where a point is a letter a "for all" or a
    /// "there is" gives, the line is taken to the claim by the two said to be
    /// equivalent, `refine Iff.mp ?_ l`, and the bridge's
    /// `agrees_at_members`. Of a side
    /// of the claim, the two sides are then one term. An equation of
    /// functions on the whole type is Lean's own, and is rewritten with.
    /// Declined where `was` stands neither in a phrase nor applied.
    fn function_put(
        &self,
        rec: &Substituted,
        was: &Node,
        put: EquationPut,
        row: Option<&GivenEquation>,
        line: usize,
    ) -> Route<doc::Proof> {
        let equation = put.proof;
        let stated = match self.writer.function_equality(&rec.equation) {
            Some(Route::Built(s)) => s,
            Some(Route::Declined(d)) => return Route::Declined(d),
            None => return Route::no("an equation of no functions put in a function"),
        };
        // A side of the claim that is the function itself: the claim is the
        // equation, as f = g is what a row putting g for f in f(c) says of
        // the two.
        if let SubstitutedInto::ClaimSide(side) = rec.into {
            if rec.start.spelt_alike(was) {
                let proof = match side {
                    0 => equation,
                    _ => t::symm(t::bracket(equation)),
                };
                return Route::Built(doc::Proof::By(Tactic::Exact(proof)));
            }
        }
        let plain = !put.on_domains && matches!(stated.kind, TermKind::Infix { .. });
        if plain && matches!(rec.into, SubstitutedInto::ClaimSide(_)) {
            let rules = TacticArg::Rules(vec![t::forwards(equation)]);
            return Route::Built(doc::Proof::By(t::call("rw", vec![rules])));
        }
        // A page that writes no phrase is its own reading.
        let as_read = self.rec.page_as_read.as_ref().unwrap_or(&self.rec.page);
        let mut lemmas = BTreeMap::new();
        let mut points = Vec::new();
        let (mut domain, mut typed) = (false, false);
        for (key, read) in as_read.entries() {
            let Some(written) = self.rec.page.at(key) else {
                continue;
            };
            for part in read_as(read, written, &rec.start, self.writer.ctx) {
                let found =
                    self.sources
                        .congruences
                        .putting(&part, was, self.sources.grammar);
                let Some(found) = found else {
                    return Route::no(
                        "a function put for another neither in a phrase nor applied",
                    );
                };
                lemmas.extend(found.lemmas);
                points.extend(found.points);
                domain |= found.domain;
                typed |= found.typed;
            }
        }
        let AgreeAt { values, members } =
            match self.agreeing_at(line, was, &equation, &points) {
                Route::Built(at) => at,
                Route::Declined(d) => return Route::Declined(d),
            };
        if lemmas.is_empty() && values.is_empty() && !members && !domain && !typed {
            return Route::no("a function put for another nowhere it stands");
        }
        // Of the function's domain, the equation's own half, A = B; of its
        // type, that the two take the same set into the same set.
        let half = |field: &str| Printed {
            kind: TermKind::Field {
                inner: Box::new(t::bracket(equation.clone())),
                field: field.to_string(),
            },
            ty: None,
        };
        let mut whole = Vec::new();
        if domain {
            // The line and the claim are both rewritten, so either way round
            // makes them one. A set the other is written with, the D of the
            // domain of f⁽⁰⁾, is the one put: `simp` would rewrite it again
            // inside what it had put.
            let grows = sets::same_domain(&stated).is_some_and(|d| {
                let (from, to) = match rec.put.turned {
                    false => (d.of_left, d.of_right),
                    true => (d.of_right, d.of_left),
                };
                let from = bare_term(from).text();
                to.walk().iter().any(|part| part.text() == from)
                    && bare_term(to).text() != from
            });
            whole.push(match grows {
                true => t::backwards(half("1")),
                false => t::forwards(half("1")),
            });
        }
        if typed {
            match self.type_put(rec) {
                Route::Built(lemma) => whole.push(t::forwards(half(lemma))),
                Route::Declined(d) => return Route::Declined(d),
            }
        }
        let rules: Vec<_> = lemmas
            .into_values()
            .map(|l| {
                t::before(Printed {
                    kind: TermKind::App {
                        head: Box::new(Printed::head(
                            &l.decl,
                            doc::Source::Item(l.module),
                        )),
                        args: vec![Arg::Named {
                            name: l.hypothesis,
                            value: equation.clone(),
                        }],
                        explicit: false,
                    },
                    ty: None,
                })
            })
            .chain(values.into_iter().map(t::forwards))
            .chain(whole)
            .collect();
        let into = match (&rec.into, row) {
            (SubstitutedInto::ClaimSide(_), _) if members => {
                return Route::no("a function put at a letter bound inside a term")
            }
            // `simp` closes an equation of numbers whose sides it makes one;
            // one of functions on sets is left for `SameFunction.refl`.
            (SubstitutedInto::ClaimSide(_), _) => {
                let mut steps = vec![t::simp_only(false, None, rules, None)];
                if self.writer.is_function(&rec.start) {
                    steps.push(t::call("rfl", vec![]));
                }
                return Route::Built(doc::Proof::By(Tactic::Seq(steps)));
            }
            (SubstitutedInto::Line(at), _) => match self.put_into_line(at) {
                Route::Built(p) => p.proof,
                Route::Declined(d) => return Route::Declined(d),
            },
            (
                SubstitutedInto::RowAbove,
                Some(GivenEquation {
                    above: Some(above), ..
                }),
            ) => above.proof.clone(),
            _ => return Route::no("a function put into no line or side"),
        };
        if !members {
            return Route::Built(doc::Proof::By(t::call(
                "simpa",
                vec![
                    TacticArg::Only,
                    TacticArg::Rules(rules),
                    TacticArg::Using(into),
                ],
            )));
        }
        let open = Printed::of(TermKind::Open, LeanType::Prop);
        let iff = applied("Iff.mp", vec![Arg::Explicit(open), Arg::Explicit(into)]);
        let mut steps = vec![t::call("refine", vec![TacticArg::Term(iff)])];
        if !rules.is_empty() {
            steps.push(t::simp_only(false, None, rules, None));
        }
        // Where the domain is spoken of, the other function's has been put for
        // it, and each letter met runs over that.
        let value = Printed {
            kind: TermKind::Field {
                inner: Box::new(t::bracket(equation)),
                field: match domain {
                    true => "value_right",
                    false => "value",
                }
                .to_string(),
            },
            ty: None,
        };
        steps.push(Tactic::Call {
            tactic: doc::TacticRef::Bridge {
                name: "agrees_at_members",
                module: BridgeModule::Functions,
            },
            args: vec![TacticArg::Term(t::bracket(value))],
        });
        Route::Built(doc::Proof::By(Tactic::Seq(steps)))
    }

    /// The bridge's lemma that carries `f : D → ℝ` across f = g, by how Lean
    /// states what the substitution makes: `mapsTo` of `Set.MapsTo g D ℝ`,
    /// and `hasType` of a function whose definition gives its domain,
    /// `HasType g B D ℝ` (`Writer::own_domain`). Declined of a line that
    /// states f's own type so.
    fn type_put(&self, rec: &Substituted) -> Route<&'static str> {
        let [left, right] = rec.equation.children() else {
            return Route::no("a recorded equation of no two sides");
        };
        let now = match rec.put.turned {
            false => right,
            true => left,
        };
        let made = matching::put_at_places(&rec.start, &rec.put.places, now);
        let says_domain = |stated: &Printed| {
            let parts = stated.walk();
            parts.iter().any(|p| sets::has_type_args(p).is_some())
        };
        match (self.writer.formula(&rec.start), self.writer.formula(&made)) {
            (Route::Built(start), _) if says_domain(&start) => {
                Route::no("a function put for one whose own domain its type says")
            }
            (Route::Built(_), Route::Built(made)) => {
                Route::Built(match says_domain(&made) {
                    true => "hasType",
                    false => "mapsTo",
                })
            }
            (Route::Declined(d), _) | (_, Route::Declined(d)) => Route::Declined(d),
        }
    }

    /// How an equation of functions on sets, `equation`, puts another
    /// function for `was` at each of `points`, a substitution on `line`: by
    /// its value there, `e.value hc : f c = g c`, with c in the domain as
    /// the record says (`CheckedTheorem::functions_put`); or, at a letter a
    /// "for all" or a "there is" over the whole domain gives, by walking the
    /// statement to it. Declined at a point the record places nowhere, and
    /// at one it places by a letter bound any other way.
    fn agreeing_at(
        &self,
        line: usize,
        was: &Node,
        equation: &Printed,
        points: &[PutAt],
    ) -> Route<AgreeAt> {
        let mut out = AgreeAt {
            values: Vec::new(),
            members: false,
        };
        let placed = self.rec.functions_put.get(&line);
        for point in points {
            let entry = placed
                .into_iter()
                .flatten()
                .find(|a| a.arg.spelt_alike(&point.arg));
            let Some(entry) = entry else {
                return Route::no(
                    "a function put for another at a point nothing says is in its domain",
                );
            };
            if let DomainSaid::Member { set } = &entry.said {
                let (domain, over) =
                    match (self.writer.the_domain(was), self.writer.set_term(set)) {
                        (Route::Built(d), Route::Built(s)) => (d, s),
                        (Route::Declined(d), _) | (_, Route::Declined(d)) => {
                            return Route::Declined(d)
                        }
                    };
                if domain.untyped() != over.untyped() {
                    return Route::no(
                        "a function put for another at each member of a part of its domain",
                    );
                }
                if !point.bound.contains(&point.arg.text()) {
                    return Route::no("a function put at a letter bound inside a term");
                }
                out.members = true;
                continue;
            }
            if !entry.binders.is_empty() {
                return Route::no(
                    "a function put for another at a term of a bound letter",
                );
            }
            // A domain that is the whole of its type holds the point by the
            // point's type, which no line of Lean's says: x of `let x ∈ ℝ`.
            let whole = match self.writer.the_domain(was) {
                Route::Built(d) => sets::is_univ(&d),
                Route::Declined(d) => return Route::Declined(d),
            };
            let within = match whole {
                true => applied(
                    "Set.mem_univ",
                    vec![Arg::Explicit(Printed::of(TermKind::Elided, LeanType::Prop))],
                ),
                false => match self.domain_proof(entry, None) {
                    Route::Built(p) => p,
                    Route::Declined(d) => return Route::Declined(d),
                },
            };
            let value = Printed {
                kind: TermKind::App {
                    head: Box::new(Printed {
                        kind: TermKind::Field {
                            inner: Box::new(t::bracket(equation.clone())),
                            field: "value".to_string(),
                        },
                        ty: None,
                    }),
                    args: vec![Arg::Explicit(t::bracket(within))],
                    explicit: false,
                },
                ty: None,
            };
            if !out.values.contains(&value) {
                out.values.push(value);
            }
        }
        Route::Built(out)
    }

    /// `substituted_by_record` of a term that is no number, `was`, of the
    /// type `letter_ty`: the motive over the places the record names, its
    /// letter of that type. Into a line or the row above, `Eq.subst` of the
    /// equation along it; into a side of the claim, `congrArg` of the
    /// motive, turned for the right side. What it makes meets the claim as
    /// written, respelled, or with a listed set's members in another order;
    /// turned round is `substituted_by_record`'s; a letter renamed or an
    /// identity element dropped declines.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn substituted_members(
        &self,
        rec: &Substituted,
        letter_ty: LetterType,
        put: PutTerms,
        equation: Printed,
        row: Option<&GivenEquation>,
        line: usize,
        claim: &Node,
    ) -> Route<super::super::doc::Proof> {
        let PutTerms { was, now } = put;
        let m = &rec.meeting;
        let otherwise = "a putting that meets the claim other than as written";
        if m.drops_identity() {
            return Route::no(otherwise);
        }
        let equation = match self.equation_put(rec, was, now, equation) {
            Route::Built(e) => e,
            Route::Declined(d) => return Route::Declined(d),
        };
        // A side that is a function, f′ of the claim f′ = g′, is no set or
        // number a motive gives, and an equation of functions on sets may be
        // taken by no motive: either is put by the phrases' lemmas.
        let side_is_function = matches!(rec.into, SubstitutedInto::ClaimSide(_))
            && self.writer.is_function(&rec.start);
        if side_is_function || self.set_put_with_function(rec, was, now) {
            return self.function_put(rec, was, equation, row, line);
        }
        let everywhere =
            self.functions_equal_everywhere(&rec.equation, was, now, &equation);
        let equation = match everywhere {
            Route::Built(e) => e,
            Route::Declined(_) => {
                return self.function_put(rec, was, equation, row, line)
            }
        };
        // The phrases' lemmas take a renamed letter as it is; a motive's
        // statement is met as it is written.
        if m.renamed {
            return Route::no(otherwise);
        }
        let Some(letter) = self.motive_letter(&rec.start) else {
            return Route::no("no fresh letter for a substitution's motive");
        };
        let marked = mark_places(
            &rec.start,
            &rec.put.places,
            &Node::name(was.sort().clone(), letter),
        );
        let mut letters = self.writer.letters.clone();
        letters.insert(letter.to_string(), letter_ty.clone());
        let mut inner = self.writer.with_letters(letters);
        self.motive_knows(&mut inner, letter, was, now);
        let made = match &rec.into {
            SubstitutedInto::Unplaced => {
                return Route::no(
                    "a putting into a statement no part of the line states",
                );
            }
            SubstitutedInto::Line(_) | SubstitutedInto::RowAbove => {
                let mut body = match inner.formula(&marked) {
                    Route::Built(b) => b,
                    Route::Declined(d) => return Route::Declined(d),
                };
                // A line that counts the set in ℕ∞, written before the set
                // was known finite, takes a motive that counts so, and what
                // that makes is met with the claim's counts.
                let mut recounted = false;
                let into = match (&rec.into, row) {
                    // "∅ is finite", whose ∅ Lean has of another type than
                    // the set put for it: said of that type's ∅ too.
                    _ if rec.start.notation() == FINITE
                        && was.notation() == EMPTY_SET =>
                    {
                        t::lemma("Set.finite_empty")
                    }
                    (SubstitutedInto::Line(at), _) => match self.put_into_line(at) {
                        Route::Built(p) => {
                            let extended =
                                |s: &Printed| s.has_count(CountForm::Extended);
                            if p.says.as_ref().is_some_and(extended) && !extended(&body)
                            {
                                inner.finite.shift_remove(&finite::name_key(letter));
                                body = match inner.formula(&marked) {
                                    Route::Built(b) => b,
                                    Route::Declined(d) => return Route::Declined(d),
                                };
                                recounted = extended(&body);
                            }
                            p.proof
                        }
                        Route::Declined(d) => return Route::Declined(d),
                    },
                    (
                        _,
                        Some(GivenEquation {
                            above: Some(above), ..
                        }),
                    ) => match &above.says {
                        // "f′ is a function on S", S its own domain, is
                        // `True` as it stands, and `S = S` where a set is
                        // put for S.
                        Some(says) if says.is_truth() && !body.is_truth() => {
                            Printed::constant("rfl", doc::Source::Core, LeanType::Prop)
                        }
                        _ => above.proof.clone(),
                    },
                    _ => return Route::no("a row's substitution with no row above"),
                };
                let made = applied(
                    "Eq.subst",
                    vec![
                        Arg::Named {
                            name: "motive".to_string(),
                            value: lambda(letter, letter_ty.lean_type(), body.clone()),
                        },
                        Arg::Explicit(equation),
                        Arg::Explicit(into),
                    ],
                );
                let wanted = self
                    .claim_as_stated(line, claim)
                    .filter(|w| recounted && w.has_count(CountForm::Natural));
                match (wanted, self.writer.set_term(now)) {
                    (Some(wanted), Route::Built(now)) => {
                        let says = forms::substituted(&body, letter, &now);
                        if forms::alike(&says, &wanted) {
                            return Route::Built(doc::Proof::Term(made));
                        }
                        match self.counted_between(&made, &says, &wanted, &[claim]) {
                            Some(p) => p,
                            None => return Route::no(otherwise),
                        }
                    }
                    _ => made,
                }
            }
            // A side that is a number is written as the number it is; a
            // matrix as the matrix of its type, t^k·E(k); a count in ℕ∞,
            // |V|, as Lean counts it (`count_term`), then met with the
            // claim's counts (`counted_between`); any other as the set or
            // member.
            SubstitutedInto::ClaimSide(side) => {
                let counted = self.writer.counts(&rec.start);
                let matrix_side = rec.start.sort().is("matrix");
                let body =
                    match (self.writer.is_number(&rec.start), matrix_side, counted) {
                        (true, _, _) => match self.writer.carrier(&rec.start) {
                            // A calculation's row, in the calculation's type.
                            Route::Built(at) => inner.number(
                                &marked,
                                self.worked_in.get().map_or(at, |w| w.max(at)),
                            ),
                            Route::Declined(d) => Route::Declined(d),
                        },
                        (false, true, _) => inner.matrix_term(&marked),
                        (false, false, true) => inner.count_term(&marked),
                        (false, false, false) => inner.set_term(&marked),
                    };
                let body = match body {
                    Route::Built(b) => b,
                    Route::Declined(d) => return Route::Declined(d),
                };
                let motive = lambda(letter, letter_ty.lean_type(), body.clone());
                let made = applied(
                    "congrArg",
                    vec![Arg::Explicit(motive), Arg::Explicit(equation)],
                );
                let made = match side {
                    0 => made,
                    _ => t::symm(t::bracket(made)),
                };
                if !counted {
                    match [was, now].iter().any(|s| s.notation() == EMPTY_SET) {
                        true => {
                            self.empties_met(made, &letter_ty.lean_type(), line, claim)
                        }
                        false => made,
                    }
                } else {
                    // What `congrArg` makes: the motive's body at each term,
                    // `V.encard = {c, d}.encard`, met with the claim's counts.
                    let (Route::Built(at_was), Route::Built(at_now)) =
                        (self.writer.set_term(was), self.writer.set_term(now))
                    else {
                        return Route::no("a set Lean writes no way of");
                    };
                    let forms = super::super::doc::forms::substituted;
                    let (l, r) =
                        (forms(&body, letter, &at_was), forms(&body, letter, &at_now));
                    let (l, r) = match side {
                        0 => (l, r),
                        _ => (r, l),
                    };
                    let says = Printed::infix(
                        super::super::doc::Op::EQUALS,
                        l,
                        r,
                        super::super::doc::LeanType::Prop,
                    );
                    let Some(wanted) = self.claim_as_stated(line, claim) else {
                        return Route::no("a claim Lean states no form of");
                    };
                    let put_in =
                        matching::put_at_places(&rec.start, &rec.put.places, now);
                    match self.counted_between(
                        &made,
                        &says,
                        &wanted,
                        &[&rec.start, &put_in],
                    ) {
                        Some(p) => p,
                        None => made,
                    }
                }
            }
        };
        // A listed set the putting leaves in another order than the claim's
        // (`Meeting::permuted`): taken in the claim's order (`reordered`).
        match m.permuted {
            false => Route::Built(doc::Proof::Term(made)),
            true => Route::Built(doc::Proof::By(reordered(
                &made,
                rec.start.notation() == EQUALITY,
            ))),
        }
    }

    pub(super) fn substitute(
        &self,
        just: &Justification,
        k: usize,
        claim: &Node,
        writer: &Writer,
    ) -> Route<super::super::doc::Proof> {
        // An equation whose sides are one term puts nothing in: ℤ = ℤ of
        // `substitute W = ℤ (D1)`, a name for a number system being read as
        // the system (`CheckedTheorem::system_names`). The claim is the line
        // it is put into, met as written.
        if let Some(recorded) = self.rec.substituted.get(&just.line) {
            let one_term = matches!(recorded.equation.children(),
                [left, right] if left.spelt_alike(right));
            if let (true, SubstitutedInto::Line(at)) = (one_term, &recorded.into) {
                if recorded.meeting.as_written() {
                    return self.line_part(at).map(|c| doc::Proof::Term(c.proof));
                }
            }
        }
        // As the checker recorded it, where it did; an equation from no line
        // by its own proof (`equation_given`).
        let given = self.equation_given(just);
        let by_record = |sentence: Option<usize>, claim: &Node| {
            self.substituted_by_record(
                just.line,
                sentence,
                claim,
                given.as_ref().map(|(_, g)| g),
                writer,
            )
        };
        // "A. B." made of a line "A and B" put into whole: the record is the
        // whole claim's, of which the sentence is a part.
        let sentences = self.claim_trees(just.line);
        let together = sentences.len() > 1
            && !self.rec.substituted_sentences.contains_key(&(just.line, k))
            && (self.rec.substituted.get(&just.line))
                .is_some_and(|r| matches!(r.into, SubstitutedInto::Line(_)));
        let by_record = match together {
            true => {
                self.sentence_of_whole(sentences, k, |whole| by_record(None, whole))
            }
            false => by_record(Some(k), claim),
        };
        let declined = match by_record {
            Route::Built(proof) => {
                return Route::Built(match given.and_then(|(have, _)| have) {
                    Some(have) => haves_then(vec![have], proof),
                    None => proof,
                })
            }
            Route::Declined(d) => d,
        };
        // A putting into a side of the claim is the record's way alone: the
        // ways below read a line put into.
        if let Some(Substituted {
            into: SubstitutedInto::ClaimSide(_),
            ..
        }) = self.rec.substituted.get(&just.line)
        {
            return Route::Declined(declined);
        }
        if !just.rows.is_empty() {
            // The rows end in the page's whole claim.
            let sentences = self.claim_trees(just.line);
            return match sentences.len() > 1 {
                true => self.sentence_of_whole(sentences, k, |_| {
                    self.substitute_rows(just, writer)
                }),
                false => self.substitute_rows(just, writer),
            };
        }
        // Substituting from a function the header lets by its value: its
        // equation for every x, put in where f is applied.
        if let Some(Source::At(place)) = &just.source {
            if let Some(hyp) = self.header_function_named(place.named()) {
                let everywhere =
                    TacticArg::At(vec![super::super::doc::Location::Everywhere]);
                return Route::Built(doc::Proof::By(Tactic::Seq(vec![
                    t::simp_only(
                        false,
                        None,
                        vec![t::forwards(t::hyp(&hyp))],
                        Some(everywhere),
                    ),
                    t::call("done", vec![]),
                ])));
            }
        }
        let mut haves = Vec::new();
        let equation = match (&just.source, &just.equation) {
            (Some(Source::At(place)), _) => {
                // The equation is the part of the line the checker found
                // (`Substituted::from`), "B = 0" of "A = 0 and B = 0" where
                // a calculation's row puts B = 0.
                let Some(recorded) = self.rec.substituted.get(&just.line) else {
                    return Route::no("a substitution the checker recorded nothing of");
                };
                let Some(from) = recorded.from.as_ref() else {
                    return Route::no(format!(
                        "a substitution from {} whose equation the checker did not place",
                        place.named()
                    ));
                };
                let chosen = match self.line_part(from) {
                    Route::Built(c) => c,
                    Route::Declined(d) => return Route::Declined(d),
                };
                let (line, name) = (&chosen.node, &chosen.proof);
                // Put into a line Lean's types give, `⌊A⌋ ∈ ℤ`, the claim is
                // a membership the equation shows.
                if let Some(proof) =
                    member_by_equation(&self.writer, line, name, claim, &recorded.put)
                {
                    return Route::Built(proof);
                }
                match self.widened(line, name, claim, writer) {
                    Route::Built(w) => {
                        haves.extend(w.have);
                        w.name
                    }
                    Route::Declined(d) => return Route::Declined(d),
                }
            }
            (_, Some(written)) => {
                let node = match self.tree(written) {
                    Route::Built(n) => n,
                    Route::Declined(d) => return Route::Declined(d),
                };
                // An equation shown by real arithmetic where it is put, ln(8)
                // = 3·ln(2) (real arithmetic), is the real arithmetic's.
                if !matches!(just.source, Some(Source::RealArithmetic)) {
                    return Route::no("an equation put in that no line states");
                }
                // Of numerals alone, cos(0) = 1, it is said in the type the
                // claim is computed in, where it is put: `Complex.cos 0` in
                // a line of complex numbers.
                let at = claim
                    .children()
                    .iter()
                    .filter_map(|c| self.writer.carrier(c).built())
                    .fold(super::super::templates::Num::Int, |a, b| a.max(b));
                // Of no letter of the proof's, cos(0) = 1, whose names are
                // the library's functions only.
                let lettered = node
                    .names()
                    .iter()
                    .any(|n| self.writer.letters.contains_key(n.as_str()));
                let said = match !lettered {
                    true => self.writer.closed_formula(&node, at),
                    false => self.writer.formula(&node),
                };
                // Real arithmetic is written in ℝ; an equation it works out
                // in ℂ is left.
                if at > super::super::templates::Num::Real {
                    return Route::no("real arithmetic of an equation in ℂ");
                }
                let proof = match super::super::reals::real_arithmetic(
                    &self.writer,
                    self.sources.targets,
                    &node,
                ) {
                    Route::Built(p) => p,
                    Route::Declined(d) => return Route::Declined(d),
                };
                match said {
                    Route::Built(p) => t::bracket(shown(p, proof)),
                    Route::Declined(d) => return Route::Declined(d),
                }
            }
            _ => return Route::no("a substitution with no equation to put in"),
        };
        // The line put into, cast up to the claim's type where it is
        // narrower: the part of the line the checker found
        // (`Substituted::into`).
        let recorded_into = match self.rec.substituted.get(&just.line).map(|r| &r.into)
        {
            Some(SubstitutedInto::Line(at)) => match self.line_part(at) {
                Route::Built(part) => part,
                Route::Declined(d) => return Route::Declined(d),
            },
            _ => {
                return Route::no(
                    "a substitution into a line the checker did not place",
                )
            }
        };
        let candidates: Vec<(&Node, &Printed)> =
            vec![(&recorded_into.node, &recorded_into.proof)];
        let mut into = Vec::new();
        // A line put into that says something of the whole number a term
        // is, `∃ m : ℤ, (m : ℚ) = 2 ^ (p − 1) * 2 ∧ 2 ^ p − 1 ∣ m`, whose
        // term the equation turns into the claim's whole number, 2^p: the
        // line said of that number, the equation showing it is the term.
        let mut witnessed: Vec<Tactic> = Vec::new();
        for (line, name) in &candidates {
            let Some((term, whole)) = self.writer.wide_in_slot(line) else {
                continue;
            };
            let Some(at) = path_to(line, &term).and_then(|p| at_path(claim, &p)) else {
                continue;
            };
            let Route::Built(w) = self.writer.number_fixed(at, whole) else {
                continue;
            };
            let lemma = match whole {
                super::super::templates::Num::Nat => "parley_witness_at_nat",
                _ => "parley_witness_at",
            };
            // The named number is its term by its own equation, which the
            // step names beside the one it puts in (`named_specs`), where
            // the witness is a named number.
            let specs: Vec<super::super::doc::Rule> = match chosen_witnesses(&w)
                .is_empty()
            {
                true => Vec::new(),
                false => self.named_specs.iter().cloned().map(t::forwards).collect(),
            };
            for by in [equation.clone(), negated(equation.clone())] {
                let mut steps = vec![t::push_cast(None)];
                if !specs.is_empty() {
                    steps.push(t::simp_only(false, None, specs.clone(), None));
                }
                steps.push(t::linear_combination(by));
                let shows = doc::Proof::By(Tactic::Seq(steps));
                let applied = Printed {
                    kind: super::super::doc::TermKind::App {
                        head: Box::new(t::bridge_lemma(
                            lemma,
                            BridgeModule::PowerTactics,
                        )),
                        args: [
                            (*name).clone(),
                            t::bracket(w.clone()),
                            super::super::tactics::by_term(shows),
                        ]
                        .into_iter()
                        .map(super::super::doc::Arg::Explicit)
                        .collect(),
                        explicit: false,
                    },
                    ty: Some(super::super::doc::LeanType::Prop),
                };
                witnessed.push(Tactic::Exact(applied));
            }
        }
        // A "for all" read at the block's letter is placed there by the
        // record (`FirstAt`), so the part is already what the line says at
        // the letter.
        for (line, name) in candidates {
            match self.widened(line, name, claim, writer) {
                Route::Built(w) => {
                    haves.extend(w.have);
                    into.push(w.name);
                }
                Route::Declined(d) => return Route::Declined(d),
            }
        }
        let mut ways: Vec<Tactic> = Vec::new();
        // A range member Lean computes wider is said as the integer that is
        // it (`wide_range_member`): an equation ↑(f k) = v put into f k ∈
        // {0, …, n − 1} is that integer, its equation and the line.
        if wide_range_member(&self.writer, claim) {
            for line in &into {
                ways.push(Tactic::Exact(range_member_made(
                    equation.clone(),
                    line.clone(),
                )));
            }
        }
        ways.extend(witnessed);
        if ways.is_empty() {
            return Route::no("a substitution the record gives no way of");
        }
        ways_proof(ListReason::Substituted, ways).map(|p| haves_then(haves, p))
    }

    /// A cited "for all" of one letter written at the block's letter the
    /// check read it at (`CheckedTheorem::read_at`): its body with the
    /// letter put in, proved by the line applied to it, `hH2 y`. None where
    /// the line says no such "for all", the check read it at no letter, or
    /// that letter is not among `names`, the letters the claim writes.
    pub(super) fn at_recorded_letter(
        &self,
        cited: &super::super::algebra::Cited,
        names: &BTreeSet<String>,
    ) -> Option<super::super::algebra::Cited> {
        let [letter, set, body] = cited.node.children() else {
            return None;
        };
        if cited.node.notation() != FOR_ALL || !letter.is_name() {
            return None;
        }
        // A guarded "for all", over ℕ or ℕ₀, asks a proof besides the
        // letter, that it is above 0 or at least 0; one over any other set,
        // ℝ ∖ {5} or B, that the letter is in it.
        let ty = match super::super::expr::system_of(set) {
            Some(system) => LetterType::Number(super::super::expr::letter_type(system)),
            None => self.writer.set_members(set)?.letter(),
        };
        let guarded = !super::super::expr::whole_type(set);
        // The block's letter the check read the line at (`read_at`), where
        // the claim names it.
        let i = self.step_now.get()?;
        let read_at = self
            .rec
            .read_at
            .get(i)?
            .iter()
            .find(|r| r.said.spelt_alike(&cited.node))?;
        let at = read_at.letter.text().to_string();
        if !names.contains(&at) || self.writer.letters.get(at.as_str()) != Some(&ty) {
            return None;
        }
        let at = &at;
        let put =
            Binding::from([(letter.text(), Node::name(letter.sort().clone(), at))]);
        let read =
            matching::substitute_apart_by(body, &put, &self.sources.grammar.binders());
        // The guard is the `let` line that puts the letter in the set
        // (`ReadAt::opened_by`), `hK7`; None where Lean names no such line.
        let mut args =
            vec![super::super::tactics::hyp(&super::super::names::letter(at))];
        if guarded {
            args.push(self.line_part(&read_at.opened_by).built()?.proof);
        }
        let at_letter = args.into_iter().fold(cited.proof.clone(), applied_to);
        Some(super::super::algebra::Cited {
            node: read,
            proof: super::super::tactics::bracket(at_letter),
            says: None,
        })
    }

    /// A `membership` claim `t ∈ S` the checker found shown by a cited
    /// equation putting t beside a term in S (`members_shown`,
    /// `ShownBy::Beside`), where Lean writes t in a wider type than S's:
    /// that other side as S's witness, and the equation faced so the
    /// witness is its left side, by `exact_mod_cast`. None where the record
    /// has no such equation, or Lean writes t in S's type already.
    pub(super) fn member_from_record(
        &self,
        just: &Justification,
        node: &Node,
        writer: &Writer,
    ) -> Option<super::super::doc::Proof> {
        let ShownBy::Beside(beside) = &self.rec.members_shown.get(&just.line)?.by
        else {
            return None;
        };
        let [term, set] = node.children() else {
            return None;
        };
        let MemberForm::Witness(super::super::expr::System::Type(n)) =
            writer.member_form(term, set).built()?
        else {
            return None;
        };
        self.witness_beside(beside, n, node, writer)
            .map(super::super::doc::Proof::Term)
    }

    /// `∃ m : n, ↑m = t` of a term t the checker found beside a cited
    /// equation (`Besides`), from `cited`, the lines the claim cites, and
    /// `node`, the claim t ∈ S, whose set a nested witness is stated in. The
    /// equation is faced so the other side is its left, ↑w = t. Where a
    /// line states the other side's membership, or another equation
    /// carries the other side on (`Besides::other_beside`), that witness is
    /// carried along it, `s3.imp (fun _ hyp => h.trans s2.symm)`; otherwise
    /// the other side, which Lean writes in n, is the witness itself,
    /// `⟨w, by exact_mod_cast s2.symm⟩`. None where a line it rests on is
    /// not among `cited`, or Lean writes the other side wider than n.
    fn witness_beside(
        &self,
        beside: &Besides,
        n: super::super::templates::Num,
        node: &Node,
        writer: &Writer,
    ) -> Option<Printed> {
        let equation = self.put_into_line(beside.equation_at.as_ref()?).built()?;
        // The equation faced so the other side is its left: as it stands
        // where the term is its right side, turned where its left.
        let to_term = match beside.facing {
            Facing::Turned => equation.proof.clone(),
            Facing::Straight => super::super::tactics::symm(
                super::super::tactics::bracket(equation.proof.clone()),
            ),
        };
        let held = match (&beside.other_at, &beside.other_beside) {
            (Some(at), _) => self.put_into_line(at).built()?.proof,
            // Its type given, `(⟨r, _⟩ : ∃ m : ℝ, ↑m = y)`, which Lean cannot
            // take from a constructor `.imp` is read off.
            (None, Some(on)) => super::conversions::ascribed(
                self.witness_beside(on, n, node, writer)?,
                writer
                    .formula(&node.with_children(vec![
                        beside.other.clone(),
                        node.children().get(1)?.clone(),
                    ]))
                    .built()?,
            ),
            (None, None) => {
                let other = &beside.other;
                if !writer.carrier(other).built().is_some_and(|c| c <= n) {
                    return None;
                }
                let w = writer.number_fixed(other, n).built()?;
                let proof =
                    super::super::tactics::by_term(super::super::doc::Proof::By(
                        super::super::tactics::exact_mod_cast(to_term),
                    ));
                return Some(super::super::expr::anonymous(vec![w, proof]));
            }
        };
        let carried = Printed::of(
            super::super::doc::TermKind::Lambda {
                letters: vec!["_".to_string(), HELD.to_string()],
                body: Box::new(applied_to(
                    fields(super::super::tactics::hyp(HELD), &["trans"]),
                    to_term,
                )),
            },
            super::super::doc::LeanType::Prop,
        );
        Some(applied_to(fields(held, &["imp"]), carried))
    }

    /// The bound `0 ≤ t` or `0 < t` of a term t the checker found beside a
    /// cited equation t = u (`Besides`), from `cited`, the lines the claim
    /// cites: u's bound carried along the equation faced u = t,
    /// `le_of_le_of_eq (hu) s1_6.symm`. u's bound is the line stating u is
    /// in the system, the closure table's row (`Besides::other_row`),
    /// another equation carrying u on (`Besides::other_beside`), or what
    /// the page says once. None where a line it rests on is not among
    /// `cited`, or no proof is written for u's bound.
    pub(super) fn bound_beside(
        &self,
        beside: &Besides,
        system: System,
        just: &Justification,
    ) -> Option<Printed> {
        let equation = self.put_into_line(beside.equation_at.as_ref()?).built()?;
        let other = match (&beside.other_at, &beside.other_row, &beside.other_beside) {
            // The line that states it, where the record places it.
            (Some(at), _, _) => self.put_into_line(at).built()?.proof,
            (None, Some(row), _) => whole_nonneg(&row.op, || {
                self.said_bound(&row.right, System::N, &just.refs)
            })?,
            (None, None, Some(on)) => self.bound_beside(on, system, just)?,
            (None, None, None) => self.said_bound(&beside.other, system, &just.refs)?,
        };
        let to_term = match beside.facing {
            Facing::Straight => t::symm(t::bracket(equation.proof.clone())),
            Facing::Turned => equation.proof.clone(),
        };
        let lemma = match system {
            System::N => "lt_of_lt_of_eq",
            _ => "le_of_le_of_eq",
        };
        Some(Printed::applied(
            lemma,
            super::super::doc::Source::Mathlib,
            vec![t::bracket(other), to_term],
            super::super::doc::LeanType::Prop,
        ))
    }

    /// The bound of a function's value f(x) by its type `map`, f : X → Y,
    /// among the lines `refs` names, at the point `at`, x: the type `Set.MapsTo
    /// f X Y` applied to the point's membership of X, which a set-builder
    /// or `Set.univ` holds as its bound. None where no line named is the
    /// type, or the point's bound is not written.
    pub(super) fn typed_bound(
        &self,
        map: &Node,
        at: &Node,
        refs: &[String],
    ) -> Option<Printed> {
        let typed = self
            .cited_parts(refs)
            .into_iter()
            .find(|c| c.node.spelt_alike(map))?;
        let [_, domain, _] = map.children() else {
            return None;
        };
        if domain.notation() != NUMBER_SYSTEMS {
            return None;
        }
        let point = match System::of_sign(&domain.text())? {
            s @ (System::N0 | System::N) => self.said_bound(at, s, refs)?,
            _ => Printed::applied(
                "Set.mem_univ",
                super::super::doc::Source::Mathlib,
                vec![Printed::of(
                    super::super::doc::TermKind::Elided,
                    super::super::doc::LeanType::Prop,
                )],
                super::super::doc::LeanType::Prop,
            ),
        };
        Some(applied_to(typed.proof, point))
    }

    /// A `membership` claim `t ∈ ℕ₀` or `t ∈ ℕ` of a t Lean writes in ℤ,
    /// which Lean states as its bound, `0 ≤ t` or `0 < t`, as the checker
    /// found it shown (`members_shown`): beside a cited equation, t = u,
    /// the equation put in and u's bound, from the line stating u is in
    /// the system or by the said-once walk, `by rw [s1_6]; exact hIH.2`;
    /// otherwise t's own bound by the walk (`said_bound`). None where the
    /// record has none, or no proof is written for the bound.
    pub(super) fn member_bound(
        &self,
        just: &Justification,
        node: &Node,
        writer: &Writer,
    ) -> Option<Printed> {
        let [term, set] = node.children() else {
            return None;
        };
        if set.notation() != NUMBER_SYSTEMS {
            return None;
        }
        // A count in ℤ is one in ℕ₀, as Lean states both (`count_in_system`).
        let counted = term.notation() == CARDINALITY && self.writer.counts(term);
        let system = match System::of_sign(&set.text())? {
            System::Z if counted => System::N0,
            s => s,
        };
        if !matches!(system, System::N0 | System::N) {
            return None;
        }
        // The record keeps a membership shown beside an equation; any other
        // is shown by what the page says once (`ShownBy::Said`).
        let by = self.rec.members_shown.get(&just.line).map(|s| &s.by);
        match by.unwrap_or(&ShownBy::Said) {
            ShownBy::Said => self.said_bound_in(term, system, &just.refs, writer),
            ShownBy::Beside(beside) => {
                // A count Lean holds in ℕ∞, of a set not known finite, beside
                // an equation with the count of one that is: that count is the
                // whole number it is, `⟨B.ncard, h.symm⟩` of `A.encard =
                // ↑B.ncard`.
                if term.notation() == CARDINALITY && self.writer.counts(term) {
                    if let (System::N0, Some(Route::Built(whole))) =
                        (system, self.writer.finite_count(&beside.other))
                    {
                        // The equation where the record places it.
                        let equation = self
                            .put_into_line(beside.equation_at.as_ref()?)
                            .built()?
                            .proof;
                        let to_term = match beside.facing {
                            Facing::Straight => t::symm(t::bracket(equation)),
                            Facing::Turned => equation,
                        };
                        return Some(super::super::expr::anonymous(vec![
                            whole, to_term,
                        ]));
                    }
                }
                self.bound_beside(beside, system, just)
            }
            ShownBy::Typed { map, at } => self.typed_bound(map, at, &just.refs),
            // The define put in, `rw [hD1]`, and the value's own bound.
            ShownBy::Define { value } => {
                let define = just
                    .refs
                    .iter()
                    .filter(|r| self.thm.defines.iter().any(|d| d.label == **r))
                    .find_map(|r| self.named.get(r).and_then(|n| n.first()))?;
                // A value by cases, 0 if numer(x) ≥ 0 and 1 otherwise, is in
                // the system where each case's is: of numerals, each case
                // taken in turn, `split`, and worked out, `norm_num`.
                if value.notation() == BY_CASES {
                    let mut cases = Vec::new();
                    let mut rest = value;
                    while let (BY_CASES, [first, _, other]) =
                        (rest.notation(), rest.children())
                    {
                        cases.push(first);
                        rest = other;
                    }
                    cases.push(rest);
                    if !cases.iter().all(|c| c.notation() == NUMERAL) {
                        return None;
                    }
                    // `simp only`, which reduces the function written out
                    // at its argument, `(fun x => if …) x`, for `split`.
                    let mut steps = vec![t::simp_only(
                        false,
                        None,
                        vec![t::forwards(t::hyp(define))],
                        None,
                    )];
                    for _ in 1..cases.len() {
                        steps.push(t::call("split", vec![]));
                        steps.push(t::call("norm_num", vec![]));
                    }
                    steps.push(t::call("norm_num", vec![]));
                    return Some(t::by_term(super::super::doc::Proof::By(
                        Tactic::Seq(steps),
                    )));
                }
                let bound = self.said_bound_in(value, system, &just.refs, writer)?;
                let equation = match self.header_asks(define) {
                    true => self.header_equation_of_claim(define, just.line)?,
                    false => t::hyp(define),
                };
                Some(t::by_term(super::super::doc::Proof::By(Tactic::Seq(vec![
                    t::call("rw", vec![TacticArg::Rules(vec![t::forwards(equation)])]),
                    Tactic::Exact(bound),
                ]))))
            }
        }
    }

    /// A membership `t ∈ ℕ`, `ℕ₀` or `ℤ` of a t Lean computes in a field
    /// for its integer powers alone, `2^|numer(x)|·5^s(x)`, each exponent at
    /// least 0 as the record shows (`exponents_whole_in`): the witness is t
    /// with those powers natural, in ℤ, `2 ^ (abs (Rat.num x)).toNat * 5 ^
    /// (s x).toNat`; its bound by the said-once walk (`said_bound`); and its
    /// equation with t by the powers taken back (`parley_zpow_toNat`). None
    /// for any other membership.
    fn member_by_natural_powers(
        &self,
        just: &Justification,
        node: &Node,
        writer: &Writer,
    ) -> Option<super::super::doc::Proof> {
        let [term, set] = node.children() else {
            return None;
        };
        if node.notation() != MEMBERSHIP || set.notation() != NUMBER_SYSTEMS {
            return None;
        }
        let system = System::of_sign(&set.text())?;
        if !matches!(system, System::N | System::N0 | System::Z) {
            return None;
        }
        let carrier = writer.carrier(term).built()?;
        if carrier <= Num::Int {
            return None;
        }
        // Each integer power's exponent, with its bound as the step's lines
        // give it; every one at least 0, or no witness.
        let mut exponents = Vec::new();
        for power in term.walk() {
            let Some([_, e]) = writer.integer_power(&power) else {
                continue;
            };
            exponents.push(NonNegative {
                exponent: writer.number_fixed(e, Num::Int).built()?,
                proof: self.said_bound_in(e, System::N0, &just.refs, writer)?,
            });
        }
        if exponents.is_empty() {
            return None;
        }
        let value = writer.number(term, carrier).built()?;
        let printed: Vec<Printed> =
            exponents.iter().map(|e| e.exponent.clone()).collect();
        let witness = super::super::doc::forms::at_integers(
            &super::super::doc::forms::with_natural_powers(&value, &printed),
        )?;
        let powers = exponents
            .iter()
            .map(|e| {
                t::forwards(Printed {
                    kind: super::super::doc::TermKind::App {
                        head: Box::new(t::bridge_lemma(
                            "parley_zpow_toNat",
                            super::super::doc::bridges::BridgeModule::PowerTactics,
                        )),
                        args: vec![
                            super::super::doc::Arg::Named {
                                name: "n".to_string(),
                                value: e.exponent.clone(),
                            },
                            super::super::doc::Arg::Named {
                                name: "h".to_string(),
                                value: e.proof.clone(),
                            },
                        ],
                        explicit: false,
                    },
                    ty: Some(super::super::doc::LeanType::Prop),
                })
            })
            .collect();
        let equation = t::by_term(super::super::doc::Proof::By(Tactic::Seq(vec![
            t::simp_only(false, None, powers, None),
            t::push_cast(None),
            t::call("ring", vec![]),
        ])));
        let mut parts = vec![witness];
        if system != System::Z {
            parts.push(self.said_bound_in(term, system, &just.refs, writer)?);
        }
        parts.push(equation);
        Some(super::super::doc::Proof::Term(
            super::super::expr::anonymous(parts),
        ))
    }

    /// A membership `g(x) ∈ ℕ` the checker found shown as the value of a
    /// define the step cites (`ShownBy::Define`), of a value Lean computes
    /// wider than ℤ, `2^|numer(x)|·3^denom(x)·5^s(x)` in ℚ: the define's
    /// equation put in, `rw [hD3]`, and the value's own membership, its
    /// witness (`member_by_natural_powers`). None for any other.
    fn member_by_define_value(
        &self,
        just: &Justification,
        node: &Node,
        writer: &Writer,
    ) -> Option<super::super::doc::Proof> {
        let Some(ShownBy::Define { value }) =
            self.rec.members_shown.get(&just.line).map(|s| &s.by)
        else {
            return None;
        };
        let [_, set] = node.children() else {
            return None;
        };
        let wide = writer
            .carrier(value)
            .built()
            .is_some_and(|c| c > super::super::templates::Num::Int);
        if !wide {
            return None;
        }
        let define = just
            .refs
            .iter()
            .filter(|r| self.thm.defines.iter().any(|d| d.label == **r))
            .find_map(|r| self.named.get(r).and_then(|n| n.first()))?;
        let member = node.with_children(vec![value.clone(), set.clone()]);
        let super::super::doc::Proof::Term(shown) =
            self.member_by_natural_powers(just, &member, writer)?
        else {
            return None;
        };
        Some(super::super::doc::Proof::By(Tactic::Seq(vec![
            t::call(
                "rw",
                vec![TacticArg::Rules(vec![t::forwards(t::hyp(define))])],
            ),
            Tactic::Exact(shown),
        ])))
    }

    /// `membership`. A term of a wider type said to be in a number system,
    /// an integer or a real, is one by a cited equation (`member_by_equation`).
    /// Any other membership is what the lines and the letters' types give.
    pub(super) fn membership(
        &self,
        just: &Justification,
        node: &Node,
        writer: &Writer,
    ) -> Route<super::super::doc::Proof> {
        // What Lean proves as it stands: `True` of a membership its types
        // give, x ∈ ℝ of a real x; a fact of numerals alone.
        if let Some(p) = writer.formula(node).built().as_ref().and_then(lean_truth) {
            return Route::Built(super::super::doc::Proof::Term(p));
        }
        if let Some(proof) = self.member_from_record(just, node, writer) {
            return Route::Built(proof);
        }
        if let Some(proof) = self.member_by_natural_powers(just, node, writer) {
            return Route::Built(proof);
        }
        if let Some(proof) = self.member_by_define_value(just, node, writer) {
            return Route::Built(proof);
        }
        match self.member_bound(just, node, writer) {
            Some(proof) => Route::Built(super::super::doc::Proof::Term(proof)),
            None => Route::no("a membership the record shows no way to"),
        }
    }

    /// The first row of a `substitute`, `formula`, which the line it cites
    /// says in several sentences, `parts`: the row as the writer writes it,
    /// proved by the sentences joined as it joins them. None where the line
    /// has another number of sentences in Lean than the row has parts.
    fn row_of_sentences(
        &self,
        formula: &Written,
        parts: Vec<super::super::algebra::Cited>,
        writer: &Writer,
    ) -> Option<super::super::algebra::Cited> {
        let node = self.tree(formula).built()?;
        let says = writer.formula(&node).built()?;
        if super::conversions::conjoined_parts(&says).len() != parts.len() {
            return None;
        }
        let mut proofs = parts.into_iter().map(|p| p.proof);
        Some(super::super::algebra::Cited {
            proof: super::cited_lines::proofs_nested(&says, &mut proofs)?,
            says: Some(says),
            node,
        })
    }

    /// `substitute` in rows: each row the row above with the change its
    /// reason proves put in, the first row the line it cites, and the last
    /// the claim.
    pub(super) fn substitute_rows(
        &self,
        just: &Justification,
        writer: &Writer,
    ) -> Route<super::super::doc::Proof> {
        let Some(Ok(rows)) =
            proof::substitute_rows(just, &self.thm.path, &self.rec.rows_met)
        else {
            return Route::no("substitute rows that do not cut");
        };
        let Some(first) = rows.first() else {
            return Route::no("substitute rows with no row");
        };
        // A first row Lean's types make true is `True`, whose line has no
        // name.
        let typed = match self.tree(&first.formula) {
            Route::Built(node) => writer
                .formula(&node)
                .built()
                .filter(Printed::is_truth)
                .map(|says| super::super::algebra::Cited {
                    node,
                    proof: trivial(),
                    says: Some(says),
                }),
            Route::Declined(d) => return Route::Declined(d),
        };
        let mut above = match (&typed, self.named.get(first.cite.trim())) {
            (Some(_), _) => "trivial".to_string(),
            (None, Some(names)) if !names.is_empty() => names[0].clone(),
            (None, _) => {
                return Route::no(format!(
                    "a first row citing {}, which has no Lean name",
                    first.cite
                ))
            }
        };
        let ends = self.rec.substitute_ends.get(&just.line);
        // The row above as Lean has it, its name and statement: the cited
        // line's sentence or the part of one the record finds the first row
        // stands as (`RowEnds::first`), or the line's one sentence, then
        // each row as it is written.
        let first_at = ends
            .and_then(|e| e.first.as_ref())
            .filter(|at| at.sentence.is_some() || at.part.is_some());
        let mut above_cited: Option<super::super::algebra::Cited> = match (
            typed,
            self.trees.get(first.cite.trim()).map(Vec::as_slice),
            first_at,
        ) {
            (Some(typed), _, _) => Some(typed),
            (None, Some(_), Some(at)) => match self.line_part(at) {
                Route::Built(c) => Some(c),
                Route::Declined(d) => return Route::Declined(d),
            },
            (None, Some([one]), None) => Some(one.cited()),
            (None, Some(several), None) => {
                let parts = several.iter().map(LineSentence::cited).collect();
                self.row_of_sentences(&first.formula, parts, writer)
            }
            (None, None, _) => None,
        };
        let mut haves = Vec::new();
        // A first row written the other way round from its line is the line
        // turned (`RowEnds::first_met`), and the rows go on from that.
        let first_turns = ends
            .and_then(|e| e.first_met.as_ref())
            .map_or(&[][..], |m| m.turns.as_slice());
        if !first_turns.is_empty() {
            let start = match self.tree(&first.formula) {
                Route::Built(n) => n,
                Route::Declined(d) => return Route::Declined(d),
            };
            let says = match writer.formula(&start) {
                Route::Built(p) => p,
                Route::Declined(d) => return Route::Declined(d),
            };
            let line = match &above_cited {
                Some(c) => c.proof.clone(),
                None => return Route::no("a first row turned, of several sentences"),
            };
            let Some(proof) =
                super::reasons::turned_as_met(line, &says, &start, first_turns)
            else {
                return Route::no("a first row turned where no lemma turns it");
            };
            let name = "row0".to_string();
            haves.push(Tactic::Have {
                name: name.clone(),
                says: says.clone(),
                proof: Box::new(super::super::doc::Proof::Term(proof)),
            });
            above_cited = Some(super::super::algebra::Cited {
                node: start,
                proof: super::super::tactics::hyp(&name),
                says: Some(says),
            });
            above = name;
        }
        for (k, row) in rows.iter().enumerate().skip(1) {
            let row_node = match self.tree(&row.formula) {
                Route::Built(n) => n,
                Route::Declined(d) => return Route::Declined(d),
            };
            // A row of numerals alone is written in the type of the row
            // above, as a claim of numerals is in the type of the lines it
            // is reached from; ℂ having no order, an order at most in ℝ.
            let row_says = match row_node.names().is_empty() {
                true => {
                    let mut floor = Num::Int;
                    for side in above_cited
                        .iter()
                        .flat_map(|c| c.node.children().iter())
                        .filter(|s| writer.is_number(s))
                    {
                        if let Route::Built(n) = writer.carrier(side) {
                            floor = floor.max(n);
                        }
                    }
                    if row_node.notation() == ORDER {
                        floor = floor.min(Num::Real);
                    }
                    writer.closed_formula(&row_node, floor)
                }
                false => writer.formula(&row_node),
            };
            let row_says = match row_says {
                Route::Built(p) => p,
                Route::Declined(d) => return Route::Declined(d),
            };
            // A row Lean's types make true needs nothing put in.
            if row_says.is_truth() {
                above_cited = Some(super::super::algebra::Cited {
                    node: row_node,
                    proof: trivial(),
                    says: Some(row_says),
                });
                above = "trivial".to_string();
                continue;
            }
            let Some(reason) = &row.reason else {
                return Route::no("a row after the first with no reason");
            };
            let Ok(by) = &reason.by else {
                return Route::no("a row whose reason does not read");
            };
            let change = match self.tree(&reason.fact) {
                Route::Built(n) => n,
                Route::Declined(d) => return Route::Declined(d),
            };
            let change_says = match writer.formula(&change) {
                Route::Built(p) => p,
                Route::Declined(d) => return Route::Declined(d),
            };
            // The change is stated by the `have` below, its counts in the
            // form it writes them (`row_stated`), as a calculation's row is.
            *self.row_stated.borrow_mut() = Some(change_says.clone());
            let proof = self.proof_of(
                Reason {
                    just: by,
                    cited: self.rec.cited_requires.get(&reason.line),
                },
                0,
                &change,
            );
            *self.row_stated.borrow_mut() = None;
            let proof = match proof {
                Route::Built(p) => p,
                Route::Declined(d) => return Route::Declined(d),
            };
            // A change whose reason reads |AB| and |BA| of its lines as one
            // term: its lines and it taken to one order first, as a
            // calculation's row is (`with_commuted`).
            let proof = match by.head {
                Head::Method(
                    Method::Algebra | Method::Inequalities | Method::Transitivity,
                ) => self.with_commuted(
                    by.line,
                    &self.cited_parts(&by.refs),
                    &change_says,
                    proof,
                ),
                _ => proof,
            };
            let change_name = format!("c{k}");
            haves.push(Tactic::Have {
                name: change_name.clone(),
                says: change_says.clone(),
                proof: Box::new(proof),
            });
            let change_h = super::super::tactics::hyp(&change_name);
            let row_name = format!("row{k}");
            // The change put into the row above at the places the checker
            // recorded (`SubstitutedInto::RowAbove`), as a line's equation
            // is put into a line.
            let Some(above_line) = above_cited.clone() else {
                return Route::no("a row put into a row above of several sentences");
            };
            let put = GivenEquation {
                change: super::super::algebra::Cited {
                    node: change.clone(),
                    proof: change_h.clone(),
                    says: Some(change_says.clone()),
                },
                above: Some(above_line),
            };
            let proof = match self.substituted_by_record(
                reason.line,
                None,
                &row_node,
                Some(&put),
                writer,
            ) {
                Route::Built(p) => p,
                Route::Declined(d) => return Route::Declined(d),
            };
            haves.push(Tactic::Have {
                name: row_name.clone(),
                says: row_says.clone(),
                proof: Box::new(proof),
            });
            above_cited = Some(super::super::algebra::Cited {
                node: row_node.clone(),
                proof: super::super::tactics::hyp(&row_name),
                says: Some(row_says),
            });
            above = row_name;
        }
        // The last row is the claim, turned where the record met it turned.
        let last_turns = ends.map_or(&[][..], |e| e.last.turns.as_slice());
        let row = super::super::tactics::hyp(&above);
        let row = match (last_turns.is_empty(), above_cited) {
            (true, _) => row,
            (false, Some(super::super::algebra::Cited { node, says, .. })) => {
                let turned = says.and_then(|says| {
                    super::reasons::turned_as_met(row, &says, &node, last_turns)
                });
                match turned {
                    Some(turned) => turned,
                    None => {
                        return Route::no("a last row turned where no lemma turns it")
                    }
                }
            }
            (false, None) => {
                return Route::no("a last row turned, of several sentences")
            }
        };
        let last = super::super::doc::Proof::By(Tactic::Exact(row));
        Route::Built(haves_then(haves, last))
    }

    /// An equation a line says, as a term to rewrite the claim with: the
    /// line itself, or, where the line is computed in a narrower type than
    /// the claim, the line cast up to the claim's type, since Lean rewrites
    /// a term only with an equation of its own type.
    pub(super) fn widened(
        &self,
        line: &Node,
        name: &Printed,
        claim: &Node,
        writer: &Writer,
    ) -> Route<Widened> {
        let same = || {
            Route::Built(Widened {
                have: None,
                name: name.clone(),
            })
        };
        let numbers = |n: &Node| -> Vec<Node> {
            n.children()
                .iter()
                .filter(|c| writer.is_number(c))
                .cloned()
                .collect()
        };
        let sides = numbers(line);
        if line.notation() != EQUALITY || sides.len() != 2 {
            return same();
        }
        // The line's type as it was written: the least that holds its sides.
        let mut own = super::super::templates::Num::Int;
        for s in &sides {
            match writer.carrier(s) {
                Route::Built(n) => own = own.max(n),
                Route::Declined(d) => return Route::Declined(d),
            }
        }
        // The claim's type, or the calculation's where the claim is a row.
        let mut wanted = self.worked_in.get().map_or(own, |w| w.max(own));
        for s in numbers(claim) {
            match writer.carrier(&s) {
                Route::Built(n) => wanted = wanted.max(n),
                Route::Declined(d) => return Route::Declined(d),
            }
        }
        if wanted == own {
            return same();
        }
        self.widened_to(line, name, own, wanted, writer)
    }

    /// The equation `line` of numbers of type `own`, proved by `name`,
    /// stated in the wider `wanted` and proved from it by its casts: a
    /// `have` of `<name>_w`.
    pub(super) fn widened_to(
        &self,
        line: &Node,
        name: &Printed,
        own: super::super::templates::Num,
        wanted: super::super::templates::Num,
        writer: &Writer,
    ) -> Route<Widened> {
        // `a ≠ b` is the negated equation, and widens as an order does, by
        // its casts.
        let (relation, unequal) = match (line.notation(), line.children()) {
            (LOGICAL_NOT, [inner]) if inner.notation() == EQUALITY => (inner, true),
            _ => (line, false),
        };
        let sides: Vec<Node> = relation
            .children()
            .iter()
            .filter(|c| writer.is_number(c))
            .cloned()
            .collect();
        let equation = !unequal && line.notation() == EQUALITY;
        let order = unequal || line.notation() == ORDER;
        if !(equation || order) || sides.len() != 2 {
            return Route::no("a line widened that is no relation of two numbers");
        }
        let mut printed = Vec::new();
        for s in &sides {
            match writer.number(s, wanted) {
                Route::Built(p) => printed.push(p),
                Route::Declined(d) => return Route::Declined(d),
            }
        }
        // Numerals alone are told their type.
        if !sides.iter().any(|s| writer.pinned(s)) {
            printed[0] = Printed::cast(printed[0].clone(), writer.num_type(wanted));
        }
        let [left, right]: [Printed; 2] = match printed.try_into() {
            Ok(both) => both,
            Err(_) => return Route::no("an equation of other than two sides"),
        };
        let wide = format!("{}_w", name.text().replace('.', "_"));
        let op = match (equation, unequal) {
            (true, _) => super::super::doc::Op::EQUALS,
            (false, true) => match super::super::doc::Op::of("≠") {
                Some(op) => op,
                None => return Route::no("an order Lean writes no relation for"),
            },
            (false, false) => {
                match super::super::doc::Op::of(&line.spelling().text()) {
                    Some(op) => op,
                    None => return Route::no("an order Lean writes no relation for"),
                }
            }
        };
        let said = Printed::infix(op, left, right, super::super::doc::LeanType::Prop);
        // An equation mapped into the wider type, its casts pushed in, and
        // compared with what is wanted up to the ring's laws; an order
        // taken across by its casts.
        // From ℚ to ℝ by ℚ's cast lemmas (`rat_to_real`), as any fact of ℚ
        // crosses; from ℤ, by its casts.
        let rational_to_real = own == super::super::templates::Num::Rat
            && wanted == super::super::templates::Num::Real;
        let have = match (equation, rational_to_real) {
            (true, _) => widening_have(writer, &wide, said, own, wanted, name.clone()),
            (false, true) => {
                let mut narrow = Vec::new();
                for s in &sides {
                    match writer.number(s, own) {
                        Route::Built(p) => narrow.push(p),
                        Route::Declined(d) => return Route::Declined(d),
                    }
                }
                let [nl, nr]: [Printed; 2] = match narrow.try_into() {
                    Ok(both) => both,
                    Err(_) => return Route::no("an order of other than two sides"),
                };
                let narrow =
                    Printed::infix(op, nl, nr, super::super::doc::LeanType::Prop);
                let Some(proof) = rat_to_real(name.clone(), &narrow, said.clone())
                else {
                    return Route::no("an order of ℚ with no lemma to ℝ");
                };
                Tactic::Have {
                    name: wide.clone(),
                    says: said,
                    proof: Box::new(super::super::doc::Proof::Term(proof)),
                }
            }
            (false, false) => Tactic::Have {
                name: wide.clone(),
                says: said,
                proof: Box::new(super::super::doc::Proof::By(
                    super::super::tactics::exact_mod_cast(name.clone()),
                )),
            },
        };
        Route::Built(Widened {
            have: Some(have),
            name: super::super::tactics::hyp(&wide),
        })
    }

    /// The checker's record of how a substitution makes its claim: a row's,
    /// put into the row above, from the rows (`substituted_rows`); a claim
    /// sentence's own, where the record takes the substitution sentence by
    /// sentence (`substituted_sentences`); else the step's (`substituted`).
    pub(super) fn substitution_record(
        &self,
        line: usize,
        sentence: Option<usize>,
        row_above: bool,
    ) -> Option<&Substituted> {
        match (row_above, sentence) {
            (true, _) => self.rec.substituted_rows.get(&line),
            (false, Some(k)) => self
                .rec
                .substituted_sentences
                .get(&(line, k))
                .or_else(|| self.rec.substituted.get(&line)),
            (false, None) => self.rec.substituted.get(&line),
        }
    }

    /// Where a step's defines are written out (`written_out`): each line the
    /// step names, by the hypothesis that proves it, and the goal, `goal`,
    /// each with what it says. Not every line in scope, which would rewrite
    /// lines the step does not use, a define's own equation among them, to
    /// `True`.
    pub(super) fn rewritten_at(&self, goal: &Node) -> Vec<RewriteAt> {
        let named = self.named_now.borrow();
        let refs: Vec<&String> = named
            .iter()
            .flatten()
            .filter(|r| !self.thm.defines.iter().any(|d| d.label == **r))
            .collect();
        let mut out = self.hypotheses_of(&refs);
        out.push(RewriteAt {
            at: super::super::doc::Location::Goal,
            said: vec![goal.clone()],
            stated: self.writer.formula(goal).built().into_iter().collect(),
        });
        out
    }

    /// Whether `node` takes a remainder of two integers once each named
    /// number's term, `terms`, is put as its number: each part of the `mod`
    /// is such a term or an integer letter, so that the bridge's `mod` is
    /// the integers' `%` (`mod_int_cast`). A remainder inside a term put as
    /// its number is gone.
    pub(super) fn remainder_of_integers(&self, node: &Node, terms: &[Node]) -> bool {
        let named = |n: &Node| terms.iter().any(|t| t.spelt_alike(n));
        if named(node) {
            return false;
        }
        let integer = |c: &Node| {
            named(c)
                || (c.children().is_empty()
                    && self.writer.letters.contains_key(&*c.text())
                    && matches!(
                        self.writer.carrier(c),
                        Route::Built(super::super::templates::Num::Int)
                    ))
        };
        if node.notation() == MOD && node.children().iter().all(integer) {
            return true;
        }
        node.children()
            .iter()
            .any(|c| self.remainder_of_integers(c, terms))
    }

    /// The tactic lines that put each line `refs` names, but those `giving`
    /// a number, in terms of the named numbers `rules` give, `rw [← spec] at
    /// s3; norm_cast at s3`: only where Lean writes the number's term in the
    /// line as the rewrite has it, and the remainder taken as the integers'
    /// `%` only where the line then has one of integers.
    pub(super) fn put_numbers_in_lines(
        &self,
        refs: &[&String],
        giving: &[String],
        rules: &[NumberRule],
    ) -> Vec<Tactic> {
        let terms: Vec<Node> = rules.iter().map(|r| r.term.clone()).collect();
        let mut out = Vec::new();
        for place in self.hypotheses_of(refs) {
            let Location::Hypothesis(name) = &place.at else {
                continue;
            };
            // A line said of the whole number a term is, `∃ m : ℤ, (m : ℚ) =
            // a/k ∧ …`, is opened at the number where it is used
            // (`at_named_numbers`), by the term it writes.
            let opened = place.stated.iter().any(opens_with_number);
            if giving.contains(name) || opened {
                continue;
            }
            let here: Vec<super::super::doc::Rule> = rules
                .iter()
                .filter(|r| r.lean.as_ref().is_some_and(|l| place.writes(l)))
                .map(|r| r.rule.clone())
                .collect();
            if here.is_empty() {
                continue;
            }
            let at = || TacticArg::At(vec![place.at.clone()]);
            out.push(t::call("rw", vec![TacticArg::Rules(here), at()]));
            if place
                .said
                .iter()
                .any(|n| self.remainder_of_integers(n, &terms))
            {
                out.push(t::call(
                    "rw",
                    vec![TacticArg::Rules(vec![t::forwards(mod_int_cast())]), at()],
                ));
            }
            out.push(t::call("norm_cast", vec![at()]));
        }
        out
    }

    /// The hypotheses that prove the lines `refs`, each with what its lines
    /// say: `s1` once for the `s1.1` and `s1.2` of a line of two sentences.
    pub(super) fn hypotheses_of(&self, refs: &[&String]) -> Vec<RewriteAt> {
        // The hypothesis a line's proof is, or projects from, `s1` of `s1.2`.
        fn root(p: &Printed) -> Option<&str> {
            match &p.kind {
                TermKind::Letter(name) => Some(name),
                TermKind::Paren(inner) | TermKind::Field { inner, .. } => root(inner),
                _ => None,
            }
        }
        let mut out: Vec<RewriteAt> = Vec::new();
        for r in refs {
            for s in self.trees.get(*r).into_iter().flatten() {
                if let Some(name) = root(&s.proof) {
                    let at = Location::Hypothesis(name.to_string());
                    let stated = self.line_statement(&s.cited()).built();
                    match out.iter_mut().find(|o| o.at == at) {
                        Some(o) => {
                            o.said.push(s.node.clone());
                            o.stated.extend(stated);
                        }
                        None => out.push(RewriteAt {
                            at,
                            said: vec![s.node.clone()],
                            stated: stated.into_iter().collect(),
                        }),
                    }
                }
            }
        }
        out
    }

    /// Whether a substitution's place in `start` is written in the type of
    /// what it is put into, a term of its arithmetic (`Writer::in_formula_type`
    /// of its parent); the whole of `start` is. Any other, a function's
    /// argument or an exponent, is written in its own type.
    pub(super) fn place_in_formula_type(&self, start: &Node, path: &[usize]) -> bool {
        // Each step down from what is put into is a term of its parent's
        // arithmetic: A of 2^(A + j) is in an exponent, though A + j adds.
        // A step through a connective, a quantifier or a relation's side
        // keeps to the formula's arithmetic.
        (0..path.len()).all(|depth| {
            let (up, last) = (&path[..depth], path[depth]);
            at_path(start, up).is_some_and(|parent| {
                let formula = parent.sort().is("formula")
                    && !matches!(parent.notation(), EQUALITY | ORDER);
                // A square root or real power of a base not shown at least
                // 0 is the principal value, written in ℂ with its base
                // (`Writer::principal_is_real`): a term of ℂ's arithmetic.
                formula
                    || self.writer.in_formula_type(parent, last)
                    || !self.writer.principal_is_real(parent)
            })
        })
    }

    /// `place_in_formula_type` of a place the equation puts a term of type
    /// `ty` at: not where the place's notation has a form of its own taking
    /// `ty` to another type, |z| of a complex z as `‖z‖ : ℝ`, which takes
    /// the term in its own type whatever the line's.
    pub(super) fn place_in_line_type(
        &self,
        start: &Node,
        path: &[usize],
        ty: super::super::templates::Num,
    ) -> bool {
        if !self.place_in_formula_type(start, path) {
            return false;
        }
        let Some((&last, up)) = path.split_last() else {
            return true;
        };
        let Some(parent) = at_path(start, up) else {
            return true;
        };
        let Some(pattern) = self.writer.grammar.written_by(parent.spelling()) else {
            return true;
        };
        let args = vec![ty; parent.children().len()];
        let own = self
            .writer
            .templates
            .get(&parent.notation_name(), &pattern.pattern, &args)
            .is_some_and(|t| {
                t.holes.get(last) == Some(&super::super::templates::Slot::Fixed(ty))
                    && t.yields != super::super::templates::Slot::Fixed(ty)
            });
        !own
    }

    /// `have e_nat : was = now` in ℕ, from the equation's proof `equation`:
    /// an equation of natural numbers put where Lean's term is of ℕ, a
    /// power's exponent or a count. By `exact_mod_cast`, or by `omega`
    /// where a side is an integer said whole, written as its `toNat`, φ(p) =
    /// (p − 1).toNat. Declined where either side is an integer not said
    /// whole.
    pub(super) fn nat_equation(
        &self,
        was: &Node,
        now: &Node,
        equation: &Printed,
        writer: &Writer,
    ) -> Route<Tactic> {
        let forms = [
            natural_form_named(writer, was),
            natural_form_named(writer, now),
        ];
        if forms.contains(&NaturalForm::Integer) {
            return Route::no("an equation not of natural numbers");
        }
        let to_nat = forms.contains(&NaturalForm::ToNat);
        // Each side in ℕ: a natural number as it stands, a whole integer as
        // its `toNat`.
        let side = |n: &Node, form: NaturalForm| match form {
            NaturalForm::ToNat => writer.number(n, Num::Int).map(|t| {
                Printed::of(
                    super::super::doc::TermKind::ToNat(Box::new(
                        super::super::tactics::bracket(t),
                    )),
                    super::super::doc::LeanType::Num(Num::Nat),
                )
            }),
            _ => writer.number(n, Num::Nat),
        };
        let (Route::Built(l), Route::Built(r)) =
            (side(was, forms[0]), side(now, forms[1]))
        else {
            return Route::no("an equation of natural numbers not written in ℕ");
        };
        Route::Built(Tactic::Have {
            name: "e_nat".to_string(),
            says: Printed::infix(
                super::super::doc::Op::EQUALS,
                l,
                r,
                super::super::doc::LeanType::Prop,
            ),
            proof: Box::new(super::super::doc::Proof::By(match to_nat {
                false => super::super::tactics::exact_mod_cast(equation.clone()),
                true => super::super::tactics::on_h(
                    equation,
                    vec![super::super::tactics::call("omega", vec![])],
                ),
            })),
        })
    }

    /// `have e_w : was = now`, the recorded equation as the substitution puts
    /// it, stated in the wider type `to` (`Writer::closed_formula`) from its
    /// proof `equation` in `from` (`widening_have`).
    pub(super) fn equation_widened(
        &self,
        rec: &Substituted,
        was: &Node,
        now: &Node,
        from: super::super::templates::Num,
        to: super::super::templates::Num,
        equation: &Printed,
    ) -> Route<Tactic> {
        let put = rec.equation.with_children(vec![was.clone(), now.clone()]);
        let Route::Built(says) = self.writer.closed_formula(&put, to) else {
            return Route::no("an equation the writer cannot state widened");
        };
        Route::Built(widening_have(
            &self.writer,
            "e_w",
            says,
            from,
            to,
            equation.clone(),
        ))
    }
}

/// Each part of `read`, a sentence as the page writes it, that is `wanted`
/// in `written`, the same sentence with its phrases written out: the two
/// walked together as far as they are built alike. The record may spell a
/// letter `wanted` binds otherwise, where what is put in is named as it is.
fn read_as(read: &Node, written: &Node, wanted: &Node, ctx: &Context) -> Vec<Node> {
    let same =
        matching::alike_how(written, wanted, ctx, &IndexMap::new(), &IndexMap::new())
            .is_some_and(|m| m.renamed_only());
    if same {
        return vec![read.clone()];
    }
    let alike = read.notation() == written.notation()
        && read.children().len() == written.children().len();
    if !alike {
        return Vec::new();
    }
    read.children()
        .iter()
        .zip(written.children())
        .flat_map(|(r, w)| read_as(r, w, wanted, ctx))
        .collect()
}

/// The body of a motive over a number, `marked` as `writer` writes it at
/// `at`, told that type where nothing in it fixes one, numerals and the
/// motive's letter in an exponent alone, `(2 ^ t.toNat - 1 : ℤ)`, as a
/// calculation's first term is.
fn typed_body(writer: &Writer, marked: &Node, body: Printed, at: Num) -> Printed {
    match writer.pinned(marked) {
        true => body,
        false => Printed::cast(t::bracket(body), writer.num_type(at)),
    }
}

/// Whether two terms Lean writes are one, apart at most in the letters
/// their binders bind (`forms::bound_renamed`); false where either is not
/// written.
pub(super) fn written_alike(a: Option<Printed>, b: Option<Printed>) -> bool {
    let alike = |t: &Printed| doc::forms::bound_renamed(terms::bare_term(t)).untyped();
    match (a, b) {
        (Some(a), Some(b)) => alike(&a) == alike(&b),
        _ => false,
    }
}
