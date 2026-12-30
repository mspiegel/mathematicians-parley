//! Proof methods: calculations and cited items.

use crate::lean::names::HELD;
use std::collections::{BTreeMap, BTreeSet};
use std::iter::Peekable;
use std::slice;

use super::super::doc::{forms, CountForm, LeanType, Op, Source, TermKind};
use super::super::expr::{FunctionTypes, Members};
use super::super::templates::Num;
use super::super::{doc, names, tactics as t};
use super::*;
use crate::checker::record::{SuppliedBy, Unfolded, Unfolding};
use crate::checker::written::names_value;
use crate::citing::filled;
use crate::corpus::proof::ChainLine;
use crate::corpus::{proof, RecordKind};
use crate::formula::page;
use crate::formula::symbol::Symbol;
use crate::matching::Binding;
use crate::methods::membership::Shown;
use crate::notations::{EMPTY_SET, FOR_ALL, MEMBERSHIP, POWER, PROPERTY_OF, SUBGROUP};
use crate::outcome::Decline;
use crate::{matching, rules};

/// The projections to sentence `k` of `n`, joined by "and" from the left as
/// the page joins them: `.1.2` is the second of three.
fn page_sentence_path(k: usize, n: usize) -> Vec<&'static str> {
    let mut path = vec!["1"; n - 1 - k];
    if k > 0 {
        path.push("2");
    }
    path
}

/// Whether the record read the define of `name` out in the claim, to meet
/// the item's conclusion `k` with it (`Meeting::read_outs`).
fn read_out_in_claim(cited: &Cited, k: usize, name: &str) -> bool {
    let met = cited.meetings.get(k).and_then(Option::as_ref);
    met.is_some_and(|m| {
        m.read_outs()
            .any(|r| r.tree == matching::Tree::Second && r.unfold.name == name)
    })
}

/// Whether a term binds a letter a power under it holds, the k of `Σ(k = 0
/// to m) y^k`: Lean writes such a power by the range the letter is in,
/// which the claim shows only with the term put in.
fn sum_of_powers(term: &Node, w: &Writer) -> bool {
    let binders = w.grammar.binders();
    term.walk().iter().any(|n| {
        binders.contains_key(&n.notation())
            && n.walk().iter().any(|p| p.notation() == POWER)
    })
}

/// Whether a map into `to` goes to things no letter the citation gives a
/// value is of, nor the item's conclusion, so that nothing tells Lean their
/// type: no hypothesis of the item tells it either, each one of the map
/// `name` being that it goes into a set given no value.
fn untold(asked: &InstanceAsked<'_>, name: &str, to: &Members) -> bool {
    let Members::Things(var) = to else {
        return false;
    };
    let letter = |t: &Printed| match &t.kind {
        TermKind::Letter(l) => Some(l.clone()),
        _ => None,
    };
    let unvalued = |set: &Printed| {
        asked.sentence.binders.iter().any(|b| match b {
            Binder::Letter { name, page, .. } => {
                letter(set).is_some_and(|l| l == *name)
                    && !asked.binding.contains_key(&Symbol::of(page))
            }
            _ => false,
        })
    };
    let told = asked.sentence.binders.iter().any(|b| match b {
        Binder::Fact { says, .. } => {
            let of_map = says
                .walk()
                .iter()
                .any(|n| letter(n).is_some_and(|l| l == name));
            of_map && !super::headers::maps_to_codomain(says).is_some_and(unvalued)
        }
        _ => false,
    });
    if told {
        return false;
    }
    let given = asked.sentence.binders.iter().any(|b| match b {
        Binder::Letter { page, ty, .. } => {
            asked.binding.contains_key(&Symbol::of(page))
                && things_of_type(&ty.lean_type()).contains(var)
        }
        _ => false,
    });
    !given
        && !asked.things.others.contains_key(var)
        && !asked.things.at.contains_key(var)
}

/// `((a.toNat : ℕ) : ℕ∞) = ((b.toNat : ℕ) : ℕ∞)`, from `proof` of a = b in
/// ℤ.
fn taken_up(a: &Printed, b: &Printed, proof: doc::Proof) -> Printed {
    let int = LeanType::Num(super::super::templates::Num::Int);
    let nat = LeanType::Num(super::super::templates::Num::Nat);
    let letter = Printed::letter("e".to_string(), int.clone());
    let to_nat = Printed::of(TermKind::ToNat(Box::new(letter)), nat.clone());
    let body = Printed::cast(Printed::cast(to_nat, nat), LeanType::ENat);
    let says = Printed::infix(
        super::super::doc::Op::EQUALS,
        a.clone(),
        b.clone(),
        LeanType::Prop,
    );
    Printed::applied(
        "congrArg",
        Source::Core,
        vec![
            super::terms::lambda("e", int, body),
            t::bracket(super::conversions::shown(says, proof)),
        ],
        LeanType::Prop,
    )
}

impl<'a> Proof<'a> {
    /// `calculation`: the chain as Lean's `calc`, every term in one type,
    /// each link proved by its reason.
    pub(super) fn calculation(
        &self,
        just: &Justification,
        writer: &Writer,
    ) -> Route<super::super::doc::Proof> {
        let Some(Ok(chain)) = proof::chain(just, &self.thm.path) else {
            return Route::no("a calculation whose lines do not cut");
        };
        let mut terms = vec![match self.tree(&chain.start) {
            Route::Built(n) => n,
            Route::Declined(d) => return Route::Declined(d),
        }];
        for line in &chain.lines {
            match self.tree(&line.term) {
                Route::Built(n) => terms.push(n),
                Route::Declined(d) => return Route::Declined(d),
            }
        }
        if let Some(read) = self.rec.calculation_terms.get(&just.line) {
            terms.clone_from(read);
        }
        // A chain that counts ∅ beside a set, |S| = |∅|: ∅ is a set of what
        // S holds (`expr::counted_beside_empty`).
        let hinted;
        let writer = match terms
            .iter()
            .find_map(|a| terms.iter().find_map(|b| writer.counted_beside_empty(a, b)))
        {
            Some(m) if writer.empty_of.is_none() => {
                let mut w = writer.with_letters(writer.letters.clone());
                w.empty_of = Some(m);
                hinted = w;
                &hinted
            }
            _ => writer,
        };
        let ChainPrinted {
            printed,
            at,
            of_sets,
            of_counts,
        } = match chain_printed(writer, &terms) {
            Route::Built(p) => p,
            Route::Declined(d) => return Route::Declined(d),
        };
        // The claim, the first term and the last, is stated in its own
        // least type; a chain worked out in a wider one moves the goal there
        // first, as `qify` or `rify` does.
        let of_numbers = !of_sets && !of_counts;
        let mut own = super::super::templates::Num::Int;
        for t in [terms.first(), terms.last()].into_iter().flatten() {
            if !of_numbers {
                break;
            }
            if let Route::Built(n) = writer.carrier(t) {
                own = own.max(n);
            }
        }
        // The chain is worked in `at`, its first term told the type where
        // nothing in it fixes one; a claim in a narrower type, 3^q = 2^p in
        // ℤ beside ln and exp in ℝ, is moved up to it first.
        // A claim of numerals alone stated in the chain's type already, from
        // the line it is reached from, has nowhere to move.
        let claim_now = self.claim_now.borrow().clone();
        let stated_at = claim_now
            .as_ref()
            .and_then(|c| self.claim_as_stated(just.line, c))
            .as_ref()
            .and_then(super::super::doc::forms::relation_type);
        let moved = of_numbers
            && own < at
            && stated_at != Some(super::super::doc::LeanType::Num(at));
        // `qify` and `rify` move the casts of the whole goal, a set's
        // condition under its binder too, `(d.ncard : ℤ) = m` of a set the
        // claim counts, which the chain's terms write in ℤ: such a chain is
        // built as it is written and met with the claim by moving the casts
        // of both alike (`exact_mod_cast`).
        let builds_sets = printed.iter().any(|p| {
            p.walk().iter().any(|n| {
                matches!(
                    &n.kind,
                    super::super::doc::TermKind::Bound {
                        form: super::super::doc::BoundForm::SetOf
                            | super::super::doc::BoundForm::SetOfMember { .. },
                        ..
                    }
                )
            })
        });
        // A chain in ℂ has no tactic to move the goal up, as `qify` and
        // `rify` do, and is met with its claim the same way: `(f α : ℂ) =
        // 0` of a claim f(α) = 0 in ℝ.
        let met_after =
            moved && (builds_sets || at == super::super::templates::Num::Complex);
        let mut block: Vec<Tactic> = match (moved && !met_after, at) {
            (true, super::super::templates::Num::Rat) => {
                vec![super::super::tactics::call("qify", vec![])]
            }
            (true, super::super::templates::Num::Real) => {
                vec![super::super::tactics::call("rify", vec![])]
            }
            _ => Vec::new(),
        };
        // The terms of a chain of counts that count no set in ℕ∞, each cast
        // up from ℕ: as the integers they are.
        let whole: Vec<Option<Printed>> = terms
            .iter()
            .map(|t| match of_counts && !writer.counts(t) {
                true => writer
                    .number_fixed(t, super::super::templates::Num::Int)
                    .built(),
                false => None,
            })
            .collect();
        let mut links: Vec<super::super::doc::tactic::CalcLink> = Vec::new();
        let single = chain.lines.len() == 1;
        for (k, line) in chain.lines.iter().enumerate() {
            let (relation, modulus) = match self.link_relation(line, writer) {
                Route::Built(joined) => joined,
                Route::Declined(d) => return Route::Declined(d),
            };
            // A row between two integers taken to ℕ and cast up, `(((e.toNat
            // : ℕ) : ℕ∞)`: the row in ℤ, taken up whole.
            let in_integers = match (&whole[k], &whole[k + 1]) {
                (Some(a), Some(b))
                    if relation == "="
                        && [&printed[k], &printed[k + 1]].iter().any(|p| {
                            p.walk()
                                .iter()
                                .any(|n| matches!(n.kind, TermKind::ToNat(_)))
                        }) =>
                {
                    let mut raised = printed.clone();
                    raised[k] = a.clone();
                    raised[k + 1] = b.clone();
                    Some(raised)
                }
                _ => None,
            };
            let row = CalcRow {
                index: k,
                line,
                calculation: just.line,
                relation: &relation,
                modulus: &modulus,
                terms: &terms,
                printed: in_integers.as_ref().unwrap_or(&printed),
            };
            let proof = match self.row_proof(row, at) {
                Route::Built(p) => p,
                Route::Declined(d) => return Route::Declined(d),
            };
            let proof = match &in_integers {
                Some(raised) => {
                    doc::Proof::Term(taken_up(&raised[k], &raised[k + 1], proof))
                }
                None => proof,
            };
            // A row whose reason reads |AB| and |BA| of its lines as one
            // term, an algebra, inequalities or transitivity: the row and the
            // lines it cites taken to one order first (`with_commuted`). A
            // row of another reason works on the terms as the page writes
            // them.
            let reads_as_one = |by: &Justification| {
                matches!(
                    by.head,
                    Head::Method(
                        Method::Algebra | Method::Inequalities | Method::Transitivity
                    )
                )
            };
            let proof = match line.reason.as_ref().and_then(|r| r.by.as_ref().ok()) {
                Some(by) if reads_as_one(by) && self.commuted_here(by.line) => {
                    match super::super::doc::Op::of(&relation) {
                        Some(op) if modulus.is_none() => {
                            let goal = super::super::expr::Printed::infix(
                                op,
                                printed[k].clone(),
                                printed[k + 1].clone(),
                                super::super::doc::LeanType::Prop,
                            );
                            let cited = self.cited_parts(&by.refs);
                            self.with_commuted(by.line, &cited, &goal, proof)
                        }
                        _ => proof,
                    }
                }
                _ => proof,
            };
            // A chain of one link is that link, and its proof the step's:
            // Lean's calc would read the line after a lone link as another.
            // The claim may be the link turned round, as a chain's ends may.
            if single {
                let turned = self
                    .rec
                    .calculation_ends
                    .get(&just.line)
                    .is_some_and(|m| m.turned && !m.permuted);
                let said = claim_now.as_ref().map(|c| c.notation());
                return Route::Built(match (turned && said == Some(EQUALITY), proof) {
                    // The link's own `by` takes what it proves from the goal.
                    (true, doc::Proof::Term(link)) => {
                        doc::Proof::By(Tactic::Seq(vec![
                            t::call("symm", vec![]),
                            Tactic::Exact(link),
                        ]))
                    }
                    (_, proof) => proof,
                });
            }
            links.push(super::super::doc::tactic::CalcLink {
                relation,
                term: printed[k + 1].clone(),
                modulus,
                proof,
            });
        }
        block.push(Tactic::Calc {
            first: printed[0].clone(),
            links,
        });
        // The chain's equation as the claim faces it.
        let chain_turned = claim_now.as_ref().map(|c| c.notation()) == Some(EQUALITY)
            && self
                .rec
                .calculation_ends
                .get(&just.line)
                .is_some_and(|m| m.turned && !m.permuted);
        let chain = match chain_turned {
            true => t::symm(t::hyp(HELD)),
            false => t::hyp(HELD),
        };
        if met_after {
            return Route::Built(super::super::doc::Proof::Block(vec![
                t::name_h(&t::by_term(super::super::doc::Proof::Block(block))),
                t::exact_mod_cast(chain),
            ]));
        }
        // A chain from a set's count in ℕ∞ to its value, where the step's
        // line counts it in ℕ: the set finite by the chain, and its count
        // taken to ℕ by that.
        let counts_natural = claim_now
            .as_ref()
            .and_then(|c| self.claim_as_stated(just.line, c))
            .is_some_and(|c| {
                c.has_count(CountForm::Natural) && !c.has_count(CountForm::Extended)
            });
        if let (
            true,
            true,
            TermKind::Count {
                set,
                form: CountForm::Extended,
            },
        ) = (of_counts, counts_natural && chain_turned, &printed[0].kind)
        {
            let finite = ShownFinite {
                set: (**set).clone(),
                proof: Printed::applied(
                    "Set.finite_of_encard_eq_coe",
                    Source::Mathlib,
                    vec![t::hyp(HELD)],
                    LeanType::Prop,
                ),
            };
            return Route::Built(doc::Proof::Block(vec![
                t::name_h(&t::by_term(doc::Proof::Block(block))),
                t::call(
                    "rw",
                    vec![
                        TacticArg::Rules(vec![t::backwards(cast_ncard_eq(&finite))]),
                        t::at_h(false),
                    ],
                ),
                t::exact_mod_cast(chain),
            ]));
        }
        // A chain whose ends the checker met with the claim with a listed
        // set's members in another order (`calculation_ends`, `permuted`),
        // {2kmn, k(m² − n²)} beside the claim's {k(m² − n²), 2kmn}, is taken
        // in the claim's order (`reordered`).
        let ends = self.rec.calculation_ends.get(&just.line);
        // Ends met with the claim with the parts of a notation that stands
        // in no order in another order, |CA| for |AC|: the chain's equation
        // turned by the notation's lemmas (`met_proof`).
        if let Some(met) = ends.filter(|m| {
            m.permuted
                && !super::terms::permuted_only_listed(&self.writer, m)
                && super::terms::flips_turned(&self.writer, m)
        }) {
            if printed.is_empty() {
                return Route::no("a calculation with no terms");
            }
            let Some(claim) = claim_now
                .as_ref()
                .and_then(|c| self.claim_as_stated(just.line, c))
            else {
                return Route::no("a calculation's claim the writer does not state");
            };
            // The chain says its first term stands to its last as the claim
            // relates them.
            if !matches!(claim.kind, super::super::doc::TermKind::Infix { .. }) {
                return Route::no("a calculation's claim that is no relation");
            }
            if met.drops_identity() {
                return Route::no(
                    "a calculation's ends met in another order, an identity dropped",
                );
            }
            // A claim that is the chain's equation turned as well: the goal
            // turned first.
            let mut steps = match (met.turned, claim_now.as_ref().map(|c| c.notation()))
            {
                (false, _) => Vec::new(),
                (true, Some(EQUALITY)) => vec![t::call("symm", vec![])],
                (true, _) => {
                    return Route::no(
                        "a calculation's ends met turned and in another order",
                    )
                }
            };
            // The chain is the second tree of its meeting with the claim
            // (`CheckedTheorem::calculation_ends`).
            let Some(rewrites) = super::terms::flip_rewrites(
                &self.writer,
                &met.flips,
                super::terms::Toward::FromSecond,
            ) else {
                return Route::no(
                    "a calculation's ends met in an order no lemma turns",
                );
            };
            // The chain named `h` as its own block, `calc` laid out on lines
            // of its own, then turned and closing the claim.
            steps.extend([
                t::name_h(&t::by_term(super::super::doc::Proof::Block(block))),
                t::call(
                    "rw",
                    vec![
                        super::super::doc::TacticArg::Rules(
                            rewrites.into_iter().map(t::forwards).collect(),
                        ),
                        t::at_h(false),
                    ],
                ),
                Tactic::Exact(t::hyp(HELD)),
            ]);
            return Route::Built(super::super::doc::Proof::Block(steps));
        }
        if ends.is_some_and(|m| m.permuted) {
            let equation = claim_now.as_ref().is_some_and(|c| c.notation() == EQUALITY);
            let made = super::super::tactics::bracket(super::super::tactics::by_term(
                super::super::doc::Proof::Block(block),
            ));
            return Route::Built(super::super::doc::Proof::Block(vec![reordered(
                &made, equation,
            )]));
        }
        // Ends met with the claim with an identity element dropped, a chain
        // reaching x^1 for the claim's x (`calculation_ends`): the chain
        // named `h`, and met with the claim as any line is (`met_proof`),
        // its identity laws by `simpa only`.
        if let Some(met) = ends.filter(|m| m.drops_identity()) {
            let (Some(first), Some(last)) = (printed.first(), printed.last()) else {
                return Route::no("a calculation with no terms");
            };
            let Some(claim) = claim_now
                .as_ref()
                .and_then(|c| self.claim_as_stated(just.line, c))
            else {
                return Route::no("a calculation's claim the writer does not state");
            };
            let super::super::doc::TermKind::Infix { op, .. } = &claim.kind else {
                return Route::no("a calculation's claim that is no relation");
            };
            let says = super::super::expr::Printed::infix(
                *op,
                first.clone(),
                last.clone(),
                super::super::doc::LeanType::Prop,
            );
            let Some(met) = self.met_proof(
                t::hyp(HELD),
                &says,
                &claim,
                met,
                matching::Tree::Second,
            ) else {
                return Route::no(
                    "a calculation's ends met with an identity dropped otherwise than one tactic takes",
                );
            };
            return Route::Built(super::super::doc::Proof::Block(vec![
                t::name_h(&t::by_term(super::super::doc::Proof::Block(block))),
                Tactic::Exact(met.term()),
            ]));
        }
        // An equation the chain runs the other way from, `2^1 − 1 = S(0)`
        // claimed of a chain from S(0) (`calculation_ends`, `turned`): the
        // goal turned by `symm`, and the chain as written. An order turned,
        // a ≥ b of a chain from b to a, is the same claim in Lean.
        let equation = claim_now.as_ref().is_some_and(|c| c.notation() == EQUALITY);
        if equation && ends.is_some_and(|m| m.turned) {
            let mut turned = vec![t::call("symm", vec![])];
            turned.extend(block);
            return Route::Built(super::super::doc::Proof::Block(turned));
        }
        Route::Built(super::super::doc::Proof::Block(block))
    }

    /// A calculation's row that is what the cited line says where the
    /// checker found it (`link_places`), that sentence or part as the line
    /// states it, met with the row as Lean writes it as a cited item's
    /// hypothesis is met with its line (`said_proof`): as it stands, turned
    /// round, or across casts, a line in ℤ read in the chain's ℚ, one in ℚ in
    /// the chain's ℝ. A count Lean may hold in ℕ∞ where the chain takes it in
    /// ℤ, `V.encard = 2` of an assumption, is met only from a line whose
    /// statement the writer wrote (`store`).
    fn row_placed(&self, row: CalcRow<'_>) -> Option<Printed> {
        let CalcRow {
            index: k,
            line,
            relation,
            modulus,
            terms,
            printed,
            ..
        } = row;
        let at = self.rec.link_places.get(&line.line)?;
        let stated = self.line_part(at).built()?.says.is_some();
        let ProofSays { proof, says } = self.line_says(at).built()?;
        let row = calc_row(relation, modulus.as_ref(), &printed[k], &printed[k + 1])?;
        if !stated && (item_counts(&says) || item_counts(&row)) {
            return None;
        }
        // A line turned from the row that then differs from it in more than
        // casts, which are all `met_proof` moves: turned first, and then met
        // as any line.
        let meeting = self.rec.link_meetings.get(&line.line);
        let turned = meeting
            .filter(|m| m.turned_only())
            .map(|met| (met, forms::turned_statement_at(&says, &met.turns)));
        // A count in ℕ∞ on one side, in ℤ on the other.
        let faced = turned.as_ref().and_then(|(met, turned)| {
            let proof = super::terms::turned_at(proof.clone(), &says, &met.turns)?;
            Some((proof, turned.clone()))
        });
        let (faced, faced_says) = faced.unwrap_or((proof.clone(), says.clone()));
        if let Some(p) =
            self.counted_between(&faced, &faced_says, &row, &[&terms[k], &terms[k + 1]])
        {
            return Some(p);
        }
        match turned {
            Some((met, turned))
                if (!forms::written_alike(&turned, &row)
                    || forms::relation_types_apart(&turned, &row))
                    && self.casts_apart(&turned, &row).is_none() =>
            {
                let proof = super::terms::turned_at(proof, &says, &met.turns)?;
                self.said_proof(proof, turned, &row, None).built()
            }
            _ => self.said_proof(proof, says, &row, meeting).built(),
        }
    }

    /// A calculation's row that writes a power as the integer power where the
    /// line has it to its exponent's `toNat`, or the other way: converted as
    /// a citation's is, from the sentence the checker found the row in
    /// (`link_places`).
    fn row_converted(&self, row: CalcRow<'_>) -> Option<super::super::doc::Proof> {
        let CalcRow {
            index: k,
            line,
            relation,
            terms,
            printed,
            ..
        } = row;
        let at = self.rec.link_places.get(&line.line)?;
        let found = self.line_part(at).built()?;
        let ProofSays { proof, says } = self.line_says(at).built()?;
        let meeting = self.rec.link_meetings.get(&line.line);
        let (proof, says) = match meeting.filter(|m| m.turned_only()) {
            Some(met) => (
                super::terms::turned_at(proof, &says, &met.turns)?,
                forms::turned_statement_at(&says, &met.turns),
            ),
            None => (proof, says),
        };
        let op = super::super::doc::Op::of(relation)?;
        // A row of a chain in ℕ∞, each side an integer the page says is a
        // whole number cast up, `((c.toNat : ℕ) : ℕ∞) = (((m + m).toNat : ℕ)
        // : ℕ∞)`, of a line in ℤ that equates the two, `c = m + m`: that
        // line carried across, `congrArg (fun t : ℤ => ((t.toNat : ℕ) :
        // ℕ∞)) h`.
        if let (Some(a), Some(b), "=") = (
            whole_in_extended(&printed[k]),
            whole_in_extended(&printed[k + 1]),
            relation,
        ) {
            if let super::super::doc::TermKind::Infix { lhs, rhs, .. } =
                &unparenthesized(&says).kind
            {
                if lhs.untyped() == a.untyped() && rhs.untyped() == b.untyped() {
                    return Some(super::super::doc::Proof::Term(Printed::applied(
                        "congrArg",
                        super::super::doc::Source::Core,
                        vec![whole_cast_up(), proof],
                        super::super::doc::LeanType::Prop,
                    )));
                }
            }
        }
        let row = Printed::infix(
            op,
            printed[k].clone(),
            printed[k + 1].clone(),
            super::super::doc::LeanType::Prop,
        );
        self.powers_converted_at(
            &[&terms[k], &terms[k + 1], &found.node],
            &says,
            &row,
            &proof,
            false,
        )
    }

    /// A calculation's row that cites a define `define` names, proved by
    /// unfolding it alone, or with the casts that leaves pushed; None where
    /// the define is not the whole of the row's proof.
    fn row_by_define(
        &self,
        row: CalcRow<'_>,
        cite: &str,
        define: Option<&String>,
    ) -> Option<super::super::doc::Proof> {
        let CalcRow {
            index: k,
            line,
            printed,
            terms,
            ..
        } = row;
        // Whether the row, or the line it cites, takes an integer
        // to ℕ, an item's 2^(d·e).toNat: a define is then not put
        // in alone.
        let line_to_nat = self
            .trees
            .get(cite)
            .and_then(|t| t.first())
            .and_then(|s| self.line_statement(&s.cited()).built())
            .is_some_and(|p| p.has_to_nat());
        let to_nat = [&printed[k], &printed[k + 1]]
            .iter()
            .any(|p| p.has_to_nat())
            || line_to_nat;
        // A row the define makes true, as the checker met its two
        // sides with the define read out (`define_links`): the
        // define's equation, which puts in every read-out, and then
        // the work its meeting leaves beyond those
        // (`Meeting::renamed_or_read_out`), or the casts Lean writes
        // on the row.
        let met = self.rec.define_links.get(&line.line);
        // Two sides Lean writes alike once each `set` letter is
        // read as its value: `simp only [hD]` puts the values in
        // and closes the `x = x` left, whatever `toNat` or names
        // the row writes.
        let values = self.define_values();
        // Its equation says otherwise than the page's define where a define
        // below it is named in it: the two sides are then one by computing.
        if define.is_some_and(|h| self.folded_since(h))
            && forms::one_term_once_set(
                &printed[k],
                &printed[k + 1],
                &self.set_values(),
            )
        {
            return Some(super::super::doc::Proof::Term(t::hyp("rfl")));
        }
        let define = define
            .and_then(|h| self.row_define_rules(h, row).built())
            .map(|rules| -> Vec<super::super::doc::Rule> {
                rules
                    .into_iter()
                    .map(super::super::tactics::forwards)
                    .collect()
            });
        let alike_set = super::super::doc::forms::alike_once_set(
            &printed[k],
            &printed[k + 1],
            &values,
        );
        // The define's equation, and the procedures that work out the
        // numerals its value puts under a `toNat`, `t ^ Int.toNat 0` of
        // the row's t^0, which `simp only` leaves otherwise.
        let worked = super::super::doc::forms::set_values_worked_out(
            &printed[k],
            &printed[k + 1],
            &values,
        );
        // The two sides alike once the values are put in but for a power one
        // writes to an integer exponent and the other to its `toNat`, t(j −
        // 1) of a rule in (−1)ᵏ: each such exponent's rule, by its fact
        // from the record.
        let powers = self.powers_once_set(
            [&terms[k], &terms[k + 1]],
            [&printed[k], &printed[k + 1]],
            &values,
        );
        if let (Some(h), Some(powers), false) = (&define, powers, alike_set) {
            let rules = h
                .iter()
                .cloned()
                .chain(powers.iter().map(natural_power))
                .collect();
            return Some(super::super::doc::Proof::By(simp_unfolded(
                rules, true, false,
            )));
        }
        let with_worked =
            |h: Vec<super::super::doc::Rule>| -> Vec<super::super::doc::Rule> {
                h.into_iter()
                    .chain(
                        worked
                            .iter()
                            .map(|r| super::super::tactics::forwards(t::lemma(r))),
                    )
                    .collect()
            };
        match (define, met, self.named_specs.is_empty(), to_nat) {
            (Some(h), _, _, _) if alike_set => Some(super::super::doc::Proof::By(
                simp_unfolded(with_worked(h), true, false),
            )),
            // A row writing `toNat`, or citing a line that
            // does, whose sides differ only in casts once the
            // `set` letters are read as their values: Lean's
            // casts, which `push_cast` moves once the
            // define is put in.
            (Some(h), Some(met), true, to_nat)
                if !to_nat
                    || super::super::doc::forms::casts_differ(
                        &printed[k],
                        &printed[k + 1],
                        &values,
                    )
                    .is_some() =>
            {
                let cast = self.unfolds_to_casts(&printed[k], &printed[k + 1]);
                Some(super::super::doc::Proof::By(simp_unfolded(
                    with_worked(h),
                    met.as_ref()
                        .is_some_and(matching::Meeting::renamed_or_read_out)
                        && !cast,
                    false,
                )))
            }
            // A row writing `toNat` whose sides are one term of the page once
            // the changes of their meeting are made, `{K + 1, …, K + 0}` of
            // the define at 0 read as `{K + 1, …, K}`: the define's equation
            // and the law of each identity element dropped, whatever the
            // term takes to ℕ, `Nat.Prime p.toNat`.
            (Some(h), Some(Some(met)), true, true)
                if self.one_once_changed(met, [&terms[k], &terms[k + 1]]) =>
            {
                let mut laws: Vec<&str> =
                    met.identities().filter_map(identity_lemma).collect();
                laws.sort_unstable();
                laws.dedup();
                let mut rules = with_worked(h);
                rules.extend(
                    laws.into_iter()
                        .map(|l| super::super::tactics::forwards(t::lemma(l))),
                );
                Some(super::super::doc::Proof::By(simp_unfolded(
                    rules, true, false,
                )))
            }
            _ => None,
        }
    }

    /// Whether the two terms a meeting is of are one term, spelt alike, once
    /// each change the meeting made to either is made
    /// (`Meeting::with_changes`), with nothing taken in another order.
    fn one_once_changed(&self, met: &matching::Meeting, terms: [&Node; 2]) -> bool {
        let ctx = self.sources.ctx;
        let made = [
            met.with_changes(terms[0], matching::Tree::First, ctx),
            met.with_changes(terms[1], matching::Tree::Second, ctx),
        ];
        matches!(&made, [Some(a), Some(b)] if a.spelt_alike(b))
    }

    /// The exponents shown at least 0 whose integer powers, written as
    /// natural ones, make a row's two sides alike once each `set` letter is
    /// its value; None where they are alike without, or do not then.
    fn powers_once_set(
        &self,
        terms: [&Node; 2],
        printed: [&Printed; 2],
        values: &forms::Values,
    ) -> Option<Vec<NonNegative>> {
        let sides = printed.map(|p| match forms::maps_opened(p, values) {
            Some(opened) => opened.says,
            None => p.clone(),
        });
        let integer: Vec<Printed> =
            sides.iter().flat_map(forms::integer_exponents).collect();
        if integer.is_empty() || !sides.iter().any(|s| s.has_to_nat()) {
            return None;
        }
        let whole: Vec<NonNegative> = self
            .exponents_whole_in(&terms, &[])
            .into_iter()
            .filter(|w| integer.iter().any(|e| forms::alike(e, &w.exponent)))
            .collect();
        let exponents: Vec<Printed> =
            whole.iter().map(|w| w.exponent.clone()).collect();
        let [a, b] = sides.map(|s| forms::with_natural_powers(&s, &exponents));
        (!whole.is_empty() && forms::alike_once_set(&a, &b, values)).then_some(whole)
    }

    /// What a chain line joins its term to the one before by: the relation,
    /// and for a congruence the modulus as Lean writes it.
    fn link_relation(
        &self,
        line: &ChainLine,
        writer: &Writer,
    ) -> Route<(String, Option<Printed>)> {
        Route::Built(match line.relation.as_str() {
            r @ ("=" | "<" | ">" | "≤" | "≥") => (r.to_string(), None),
            "≡" => {
                let Some(modulus) = &line.modulus else {
                    return Route::no("a congruence with no modulus");
                };
                let modulus = match self.tree(modulus) {
                    Route::Built(m) => m,
                    Route::Declined(d) => return Route::Declined(d),
                };
                match writer.number_fixed(&modulus, super::super::templates::Num::Int) {
                    Route::Built(m) => ("≡".to_string(), Some(m)),
                    Route::Declined(d) => return Route::Declined(d),
                }
            }
            other => return Route::no(format!("a calculation joined by {other}")),
        })
    }

    /// The proof of one row of a calculation, worked in the type `at`: by
    /// the reason the row gives, by the line or define it cites, by real
    /// arithmetic, or by arithmetic.
    fn row_proof(
        &self,
        row: CalcRow<'_>,
        at: super::super::templates::Num,
    ) -> Route<super::super::doc::Proof> {
        let CalcRow {
            index: k,
            line,
            relation,
            terms,
            printed,
            ..
        } = row;
        Route::Built(match &line.reason {
            Some(r) => {
                let Ok(by) = &r.by else {
                    return Route::no("a calculation line whose reason does not read");
                };
                let fact = match self.tree(&r.fact) {
                    Route::Built(n) => n,
                    Route::Declined(d) => return Route::Declined(d),
                };
                let reason = Reason {
                    just: by,
                    cited: self.rec.cited_requires.get(&r.line),
                };
                self.worked_in.set(Some(at));
                *self.row_stated.borrow_mut() = super::super::doc::Op::of(relation)
                    .map(|op| {
                        Printed::infix(
                            op,
                            printed[k].clone(),
                            printed[k + 1].clone(),
                            super::super::doc::LeanType::Prop,
                        )
                    });
                let proof = self.proof_of(reason, 0, &fact);
                self.worked_in.set(None);
                *self.row_stated.borrow_mut() = None;
                match proof {
                    Route::Built(p) => p,
                    Route::Declined(d) => return Route::Declined(d),
                }
            }
            // A row citing a define, S(1) = Σ(j = 1 to 1) j(j + 1) by
            // D1, unfolds it and pushes in the casts that leaves; a
            // header's function, its equation guarded by its domain, at
            // an argument linear arithmetic shows is in it.
            None if let Some(cite) = line.cited() => match self.row_citing(row, cite) {
                Route::Built(p) => p,
                Route::Declined(d) => return Route::Declined(d),
            },
            // A row the page works out by real arithmetic, = 3·ln(2).
            None if line.cite == Method::RealArithmetic.as_str() => {
                match super::super::reals::real_link(
                    &self.writer,
                    self.sources.targets,
                    &terms[k],
                    &terms[k + 1],
                    at,
                ) {
                    Route::Built(p) => p,
                    Route::Declined(d) => return Route::Declined(d),
                }
            }
            None => super::super::doc::Proof::By(super::super::tactics::call(
                "norm_num",
                vec![],
            )),
        })
    }

    /// The proof of a calculation's row that cites a line or a label: the
    /// define it unfolds, the line it is read from, or the cited line used
    /// across the casts the chain's type puts on it.
    pub(super) fn row_citing(
        &self,
        row: CalcRow<'_>,
        cite: &str,
    ) -> Route<super::super::doc::Proof> {
        let CalcRow {
            index: k,
            line,
            relation,
            terms,
            printed,
            ..
        } = row;
        Route::Built({
            let define = self
                .thm
                .defines
                .iter()
                .any(|d| d.label == cite)
                .then(|| self.named.get(cite).and_then(|n| n.first()))
                .flatten();
            // A row of a step that names whole numbers, citing a line
            // in the page's forms: both taken to ℚ, each named number
            // put as its term, and the line used.
            let named = self.named.get(cite).and_then(|n| n.first());
            let in_named = match (named, self.named_specs.is_empty()) {
                (Some(name), false) => match in_named_forms(
                    &self.named_specs,
                    name,
                    self.rec.link_facings.get(&line.line).copied().flatten(),
                    relation == "≡",
                ) {
                    Route::Built(t) => Some(t),
                    Route::Declined(d) => return Route::Declined(d),
                },
                _ => None,
            };
            let by_define = self.row_by_define(row, cite, define);
            let mut ways: Vec<Tactic> = match define {
                Some(h) => unfolded(slice::from_ref(h)),
                None => Vec::new(),
            };
            // A "for all" line read at the row's letter, as a line
            // cited inside a block is: 5.7's a·f(a) ≡ 1 at the
            // block's a.
            let names: BTreeSet<String> = terms[k]
                .names()
                .into_iter()
                .chain(terms[k + 1].names())
                .collect();
            let read: Vec<super::super::algebra::Cited> = self
                .trees
                .get(cite)
                .into_iter()
                .flatten()
                .filter(|s| s.node.notation() == FOR_ALL)
                .filter_map(|s| self.at_recorded_letter(&s.cited(), &names))
                .collect();
            // The one such line, the way the checker found the row
            // faces it (`link_facings`).
            let at_letter =
                match (read.as_slice(), self.rec.link_facings.get(&line.line)) {
                    ([at], Some(Some(facing))) => Some(super::super::doc::Proof::By(
                        Tactic::Exact(faced(at.proof.clone(), *facing)),
                    )),
                    _ => None,
                };
            // In the named numbers' forms, the line used the way the
            // record says the row faces it: the row's proof.
            let named_decided = in_named
                .clone()
                .filter(|_| {
                    self.rec
                        .link_facings
                        .get(&line.line)
                        .is_some_and(Option::is_some)
                })
                .map(super::super::doc::Proof::By);
            ways.extend(in_named);
            // The row is what the cited line says where the checker
            // found it (`link_places`), that sentence or part as the
            // line states it, met with the row as Lean writes it as
            // a cited item's hypothesis is met with its line
            // (`said_proof`): as it stands, turned round, or across
            // casts, a line in ℤ read in the chain's ℚ, one in ℚ in
            // the chain's ℝ.
            // A count Lean may hold in ℕ∞ where the chain takes it
            // in ℤ, `V.encard = 2` of an assumption: met only from a
            // line whose statement the writer wrote (`store`).
            let placed = self.row_placed(row);
            // An equation whose two sides Lean writes alike once a
            // define is written out in both, `T(1) = 1(1 + 1)/2`:
            // `rfl`. Not a row of numerals worked out, which in a
            // contradiction may be false.
            let alike = |t: &Printed| forms::bound_renamed(bare_term(t)).untyped();
            let as_it_stands = (relation == "="
                && alike(&printed[k]) == alike(&printed[k + 1]))
            .then(|| {
                Printed::constant(
                    "rfl",
                    super::super::doc::Source::Core,
                    super::super::doc::LeanType::Prop,
                )
            });
            match (as_it_stands, by_define, placed) {
                (Some(truth), _, _) => super::super::doc::Proof::Term(truth),
                (None, Some(proof), _) => proof,
                (None, None, Some(proved)) => super::super::doc::Proof::Term(proved),
                (None, None, None) => {
                    match (self.row_converted(row), at_letter, named_decided) {
                        (Some(proof), _, _)
                        | (None, Some(proof), _)
                        | (None, None, Some(proof)) => proof,
                        (None, None, None) => {
                            match ways_proof(ListReason::RowRead, ways) {
                                Route::Built(p) => p,
                                Route::Declined(d) => return Route::Declined(d),
                            }
                        }
                    }
                }
            }
        })
    }

    /// Each sentence of the lines `refs` names, each conjunction taken apart
    /// into its parts, with the Lean term that proves each part.
    pub(super) fn cited_parts(
        &self,
        refs: &[String],
    ) -> Vec<super::super::algebra::Cited> {
        let mut out = Vec::new();
        for r in refs {
            for s in self.trees.get(r).into_iter().flatten() {
                conjuncts(
                    &s.node,
                    s.proof.clone(),
                    s.says.clone(),
                    &mut out,
                    &self.writer,
                );
            }
        }
        out
    }

    /// Where the item's set letter `name` is the domain of one of its maps,
    /// the domain of the map the citation gives for it, as Lean writes it;
    /// None where the letter is no map's domain.
    pub(super) fn given_domain(
        &self,
        sentence: &Sentence,
        name: &str,
        binding: &Binding,
    ) -> Option<Route<super::super::expr::Printed>> {
        let (map, _) = sentence.domains.iter().find(|(_, d)| {
            matches!(&d.kind, super::super::doc::TermKind::Letter(l) if *l == super::super::names::letter(name))
        })?;
        let given = binding.get(&Symbol::of(map));
        Some(match given {
            // The domain stands bracketed as an argument does.
            Some(g) if g.is_name() => match self.writer.domain_of(&g.text()) {
                Some(d) if d.prec() < super::super::expr::MAX => {
                    let ty = d.ty.clone();
                    Route::Built(super::super::expr::Printed {
                        kind: super::super::doc::TermKind::Paren(Box::new(d)),
                        ty,
                    })
                }
                Some(d) => Route::Built(d),
                None => Route::no(format!("{}, whose domain no line gives", g.text())),
            },
            // A map given by its values, x ↦ c, is given on all its type.
            Some(g) if g.notation() == PROPERTY_OF => {
                Route::Built(super::super::expr::Printed::head(
                    "Set.univ",
                    super::super::doc::Source::Mathlib,
                ))
            }
            _ => Route::no(format!(
                "a map's domain where its map {map} is given no letter"
            )),
        })
    }

    /// The type each of an item's type variables is taken at where a
    /// citation gives its things numbers, x ∈ {u, w} cited of 1 and 2: the
    /// least that holds every number given them. From ℕ: a set of naturals
    /// given for a set of things, S ⊆ ℕ, is of naturals, and a number given
    /// raises it to ℤ at least.
    pub(super) fn things_given(
        &self,
        binders: &[Binder],
        binding: &Binding,
    ) -> ThingsGiven {
        let mut given = ThingsGiven::default();
        for b in binders {
            let Binder::Letter { page, ty, .. } = b else {
                continue;
            };
            let Some(value) = binding.get(&Symbol::of(page)) else {
                continue;
            };
            match ty {
                // A term of natural letters, b·d, is a natural; any other
                // number is an integer at least.
                LetterType::Member(Members::Things(var))
                    if self.writer.is_number(value) =>
                {
                    let of_letters = value.walk().iter().any(|m| m.is_name());
                    if of_letters && self.writer.natural(value) {
                        continue;
                    }
                    if let Route::Built(c) = self.writer.carrier(value) {
                        given.raise(*var, c);
                    }
                }
                // A thing given a thing of the citing proof, u := y of a y
                // in B, is of y's type, β where B holds β.
                LetterType::Member(Members::Things(var)) => {
                    match self.writer.member_kind(value) {
                        Some(Members::Numbers(_)) | None => {}
                        Some(m) => {
                            given.others.entry(*var).or_insert(m);
                        }
                    }
                }
                // A set of things given a set of numbers, X := ℝ, sets the
                // things' type at least to that set's; given any other set,
                // X := B, they are what that set holds.
                LetterType::Set(Members::Things(var)) => {
                    match self.writer.set_members(value) {
                        Some(Members::Numbers(n)) => {
                            given.raise(*var, n);
                            given.numbers.insert(*var);
                        }
                        Some(m) => {
                            given.others.entry(*var).or_insert(m);
                        }
                        None => {}
                    }
                }
                _ => {}
            }
        }
        // A map given by its values, n ↦ 9ⁿ, gives what its body is with
        // n of the type its domain's things are taken at, ℚ of n in ℤ.
        for b in binders {
            let Binder::Letter {
                page,
                ty:
                    LetterType::Map {
                        from,
                        to: Members::Things(to),
                    },
                ..
            } = b
            else {
                continue;
            };
            let [Members::Things(from)] = from.as_slice() else {
                continue;
            };
            let value = binding.get(&Symbol::of(page));
            let Some(value) = value.filter(|v| v.notation() == PROPERTY_OF) else {
                continue;
            };
            let [body] = value.children() else {
                continue;
            };
            let takes = given
                .at
                .get(from)
                .copied()
                .unwrap_or(super::super::templates::Num::Nat);
            // Its letter a set where the things are taken at sets, x of x ↦
            // |x| over 𝒫{1, …, k}; a number otherwise.
            let letter = match given.others.get(from) {
                Some(members) => members.letter(),
                None => LetterType::Number(takes),
            };
            let mut letters = self.writer.letters.clone();
            letters.insert(value.text().to_string(), letter);
            if let Route::Built(c) = self.writer.with_letters(letters).carrier(body) {
                given.raise(*to, c);
            }
        }
        // Things the citation gives nothing are what ∅ holds where the
        // lines say: the integers of ∏(x ∈ ∅) x in the base of an induction
        // on the parts of a set of integers.
        if let Some(held) = &self.writer.empty_of {
            let vars: BTreeSet<usize> = binders
                .iter()
                .filter_map(|b| match b {
                    Binder::Letter { ty, .. } => Some(ty.lean_type()),
                    _ => None,
                })
                .flat_map(|ty| things_of_type(&ty))
                .collect();
            for var in vars {
                let told = given.numbers.contains(&var)
                    || given.others.contains_key(&var)
                    || given.at.contains_key(&var);
                match held {
                    _ if told => {}
                    Members::Numbers(n) => {
                        given.numbers.insert(var);
                        given.raise(var, *n);
                    }
                    other => {
                        given.others.insert(var, other.clone());
                    }
                }
            }
        }
        given
    }

    /// The item applied to what the citation gives it, and what it then
    /// says: the theorem with each letter given its value, and each
    /// hypothesis given by the line cited that says it as Lean writes both;
    /// declined where no line does. `refs` is what the citing step names,
    /// the defines its claim may be read with among them.
    pub(super) fn instance_of(
        &self,
        sentence: &Sentence,
        binding: &Binding,
        claim: Option<&Node>,
        cited: &Cited,
        refs: &[String],
    ) -> Route<Instance> {
        let mut given: BTreeMap<String, super::super::expr::Printed> = BTreeMap::new();
        let things = self.things_given(&sentence.binders, binding);
        let general = match self.general_type(sentence, binding, claim, &things) {
            Route::Built(general) => general,
            Route::Declined(d) => return Route::Declined(d),
        };
        let asked = InstanceAsked {
            sentence,
            binding,
            claim,
            things: &things,
            general,
        };
        let mut args = Vec::new();
        let group = self.group_given(sentence, binding);
        let domains = match self.domains_shown(cited) {
            Route::Built(shown) => shown,
            Route::Declined(d) => return Route::Declined(d),
        };
        // The functions given as what the item's header says they are.
        let mut computed: BTreeSet<String> = BTreeSet::new();
        // The functions given as the citing header's own, each with the
        // label of the define that lets it.
        let mut by_name: BTreeMap<String, String> = BTreeMap::new();
        for b in &sentence.binders {
            match b {
                Binder::Letter {
                    name,
                    page,
                    ty,
                    general: in_general,
                } => {
                    // A function the item's header lets, which the citation
                    // gives no value: what its equation says it is.
                    let defined = match binding.get(&Symbol::of(page)) {
                        Some(_) => None,
                        None => HeaderEquation::in_sentence(sentence, name),
                    };
                    let given_letter = match defined {
                        Some(equation) => {
                            match self.header_given(&equation, &given, refs) {
                                Some(ours) => {
                                    by_name.insert(name.clone(), ours.label);
                                    Route::Built(ours.function)
                                }
                                None => {
                                    computed.insert(name.clone());
                                    Route::Built(
                                        super::super::doc::forms::substituted_all(
                                            &equation.value(),
                                            &given,
                                        ),
                                    )
                                }
                            }
                        }
                        None => self.letter_given(&asked, name, page, ty, *in_general),
                    };
                    let p = match given_letter {
                        Route::Built(p) => p,
                        Route::Declined(d) => return Route::Declined(d),
                    };
                    given.insert(name.clone(), p.clone());
                    // A set the page shows to be a subgroup, given for a
                    // letter Lean types `Subgroup G`: the subgroup it is.
                    let value = match (ty, binding.get(&Symbol::of(page))) {
                        (LetterType::Subgroup(_), Some(value)) => {
                            match self.subgroup_of_set(page, value, binding, cited) {
                                Route::Built(shown) => shown.unwrap_or(p),
                                Route::Declined(d) => return Route::Declined(d),
                            }
                        }
                        _ => p,
                    };
                    args.push(super::super::doc::Arg::Named {
                        name: name.clone(),
                        value,
                    });
                }
                // A hypothesis the checker found a line or a requires line
                // supplies (`Cited::supplied`), found by where the item
                // writes it (`Supplied::at`), a letter's number system
                // among them: that line by its name, met with the
                // hypothesis as Lean asks it at the values given, as it
                // stands or by its casts (`supplied_proof`).
                Binder::Fact { at, says, .. } => {
                    // As the statement is, in the type the citation gives
                    // the item's general letters.
                    let says = &match &group {
                        Some(g) => says.with_group(&g.theirs, &g.ours),
                        None => says.clone(),
                    };
                    let wanted =
                        super::super::doc::forms::substituted_all(says, &given)
                            .at_level(self.writer.level);
                    let wanted = match general {
                        Some(at) => {
                            wanted.with_general(super::super::doc::LeanType::Num(at))
                        }
                        None => wanted,
                    };
                    // A property given as what it says applied at a value,
                    // `¬ (fun i => x = v i) 0`, is that, `¬ x = v 0`, as the
                    // line that supplies it says it (`forms::beta_reduced`).
                    // Only where the hypothesis applies one of the item's
                    // properties: a function given as `fun n => …` is left
                    // as the item takes it.
                    let applies_property = says.walk().iter().any(|t| {
                        matches!(&t.kind, super::super::doc::TermKind::App { head, .. }
                            if matches!(&head.kind, super::super::doc::TermKind::Letter(l)
                                if sentence.binders.iter().any(|b| matches!(b,
                                    Binder::Letter { name, ty: LetterType::Property(_), .. }
                                        if name == l))))
                    });
                    let wanted = match applies_property {
                        true => super::super::doc::forms::beta_reduced(&wanted),
                        false => wanted,
                    };
                    let mut unsupplied: Option<Decline> = None;
                    let proof = lean_truth(&wanted).or_else(|| match at {
                        Some(StatedAt::Hypothesis(at)) => cited
                            .supplied
                            .iter()
                            .find(|s| s.at.as_ref() == Some(at))
                            .and_then(|s| {
                                match (
                                    self.supplied_across(s, &wanted, &domains),
                                    self.naming_line(s, &wanted),
                                ) {
                                    (Some(across), _) => Some(across),
                                    (None, Some(line)) => Self::from_naming_line(&line),
                                    (None, None) => match self
                                        .supplied_hypothesis(s, &wanted, binding)
                                    {
                                        Route::Built(p) => Some(p),
                                        Route::Declined(d) => {
                                            unsupplied = Some(d);
                                            None
                                        }
                                    },
                                }
                            }),
                        // The citing proof's define of the same recursion,
                        // whose hypothesis states the rules alike.
                        Some(StatedAt::Recursion(theirs)) => cited
                            .recursions
                            .get(theirs)
                            .map(|ours| super::super::tactics::hyp(&line_name(ours))),
                        // That what the citation gives a letter of a `let`
                        // is one of ZF's sets: the citing statement's own
                        // fact of it, as set.mm's reading has it in scope.
                        Some(StatedAt::Sethood(_)) => self
                            .sethoods
                            .iter()
                            .find(|s| s.says == wanted)
                            .map(|s| super::super::tactics::hyp(&s.name)),
                        // That what the citation gives a letter is at least
                        // 0, by why the record shows it so.
                        Some(StatedAt::Root(letter)) => binding
                            .get(&Symbol::of(letter))
                            .and_then(|value| self.nonneg_proof(value, &[])),
                        // The equation of a function given as what it says,
                        // true by computing it, `fun _ _ => rfl`; of one the
                        // citing header lets, that header's own equation.
                        None => HeaderEquation::of(says).and_then(|e| {
                            match by_name.get(&e.name) {
                                Some(label) => {
                                    Some(super::super::tactics::hyp(&line_name(label)))
                                }
                                None => {
                                    computed.contains(&e.name).then(|| e.by_computing())
                                }
                            }
                        }),
                    });
                    match proof {
                        Some(p) => args.push(proof_arg(p)),
                        None => {
                            const WHAT: &str =
                                "a cited item's hypothesis no line the checker found supplies";
                            return match unsupplied {
                                Some(why) => {
                                    Route::no(format!("{WHAT}: {}", why.reason()))
                                }
                                None => Route::no(WHAT),
                            };
                        }
                    }
                }
            }
        }
        // A type variable the item's sentence holds and none of its letters
        // does, the α of |(∅ : Set α)| = 0, is given by name: no argument
        // tells Lean what it is. It is what ∅ holds where the lines say.
        let lettered: BTreeSet<usize> = sentence
            .binders
            .iter()
            .filter_map(|b| match b {
                Binder::Letter { ty, .. } => Some(ty.lean_type()),
                _ => None,
            })
            .flat_map(|ty| things_of_type(&ty))
            .collect();
        if let Some(held) = &self.writer.empty_of {
            for var in things_in(&sentence.prop) {
                if !lettered.contains(&var) {
                    args.insert(
                        0,
                        super::super::doc::Arg::Named {
                            name: super::super::expr::things_name(var),
                            value: super::super::expr::Printed::of(
                                super::super::doc::TermKind::Letter(
                                    held.letter().lean_type().text(),
                                ),
                                super::super::doc::LeanType::Universe,
                            ),
                        },
                    );
                }
            }
        }
        let mut decl = super::super::expr::Printed::head(
            &sentence.decl,
            super::super::doc::Source::Item(module_of_decl(&sentence.decl)),
        );
        // An item that says something of all groups, or of some, is cited
        // at the universe of the groups here.
        let binds_group = sentence.prop.binds_group()
            || sentence.binders.iter().any(|b| match b {
                Binder::Fact { says, .. } => says.binds_group(),
                Binder::Letter { .. } => false,
            });
        if let (true, TermKind::Const(c)) = (binds_group, &mut decl.kind) {
            c.level = Some(self.writer.level);
        }
        let head = if args.is_empty() {
            decl
        } else {
            super::super::expr::Printed {
                kind: super::super::doc::TermKind::Paren(Box::new(
                    super::super::expr::Printed {
                        kind: super::super::doc::TermKind::App {
                            head: Box::new(decl),
                            args,
                            explicit: false,
                        },
                        ty: Some(super::super::doc::LeanType::Prop),
                    },
                )),
                ty: Some(super::super::doc::LeanType::Prop),
            }
        };
        let term = fields(head, &sentence.part);
        let prop = match &group {
            Some(g) => sentence.prop.with_group(&g.theirs, &g.ours),
            None => sentence.prop.clone(),
        };
        let statement = prop.substituted(&given).at_level(self.writer.level);
        let statement = match general {
            Some(at) => statement.with_general(super::super::doc::LeanType::Num(at)),
            None => statement,
        };
        Route::Built(Instance {
            term,
            statement,
            headers: by_name.into_values().collect(),
        })
    }

    /// The `Subgroup G` a set `value` is, given for an item's letter `page`
    /// that its header says is a subgroup: the bridges' `IsSubgroup.subgroup`
    /// of the line that supplies "H is a subgroup of G" (`Cited::supplied`).
    /// None where the value is a letter Lean types `Subgroup G` already.
    fn subgroup_of_set(
        &self,
        page: &str,
        value: &Node,
        binding: &Binding,
        cited: &Cited,
    ) -> Route<Option<Printed>> {
        let typed = self.writer.letters.get(value.text().as_str());
        if matches!(typed, Some(LetterType::Subgroup(_))) {
            return Route::Built(None);
        }
        let supplied = cited.supplied.iter().find(|s| {
            s.want.notation() == SUBGROUP && s.want.children()[0].text() == page
        });
        let Some(supplied) = supplied else {
            return Route::no("a set given for a subgroup no line says it is");
        };
        let asked = self.at_values(&supplied.want, binding);
        let wanted = match self.writer.formula(&asked) {
            Route::Built(wanted) => wanted,
            Route::Declined(d) => return Route::Declined(d),
        };
        self.supplied_hypothesis(supplied, &wanted, binding)
            .map(|shown| Some(fields(shown, &["subgroup"])))
    }

    /// The function the citing header lets that is the one an item's header
    /// lets by `equation`, at the values `given` its letters have: of the
    /// defines among `refs`, the one whose equation in Lean is that equation
    /// of its own function, `∀ y, y ∈ Y → g y = 0 - y` of the item's `∀ x, x
    /// ∈ X → f x = 0 - x` at X := Y. The item then speaks of g by its name,
    /// under a "for all" and in a set as anywhere. None where no define the
    /// step names lets that function.
    fn header_given(
        &self,
        equation: &HeaderEquation,
        given: &BTreeMap<String, Printed>,
        refs: &[String],
    ) -> Option<HeaderGiven> {
        refs.iter().find_map(|label| {
            let hyp = self.header_function_named(label)?;
            let says = self.header_equations.get(&hyp)?;
            let ours = HeaderEquation::of(says)?;
            let mut values = given.clone();
            values.insert(equation.name.clone(), ours.function.clone());
            let theirs = forms::substituted_all(&equation.says, &values);
            let types = |e: &HeaderEquation| -> Vec<LeanType> {
                e.arguments.iter().map(|a| a.letter_ty.clone()).collect()
            };
            let read = |t: &Printed| forms::bound_renamed(t).untyped();
            (types(equation) == types(&ours) && read(&theirs) == read(says)).then(
                || HeaderGiven {
                    label: label.clone(),
                    function: ours.function,
                },
            )
        })
    }

    /// The group an item is stated of and the one a citation gives it: the
    /// value of the item's letter, or, where it has none, the citing
    /// theorem's own, where it lets one. None of an item of no group.
    fn group_given(
        &self,
        sentence: &Sentence,
        binding: &Binding,
    ) -> Option<GroupGiven> {
        let theirs = sentence.binders.iter().find_map(|b| match b {
            Binder::Letter {
                page,
                ty: LetterType::Group,
                ..
            } => Some(page.clone()),
            _ => None,
        })?;
        let value = binding.get(&Symbol::of(&theirs)).filter(|v| v.is_name());
        let mut groups = self
            .writer
            .letters
            .iter()
            .filter(|(_, ty)| **ty == LetterType::Group)
            .map(|(name, _)| name.clone());
        let ours = match (value, groups.next(), groups.next()) {
            (Some(v), _, _) => v.text().to_string(),
            (None, Some(only), None) => only,
            _ => return None,
        };
        Some(GroupGiven { theirs, ours })
    }

    /// What a cited item's letter `name` is given: the value the citation
    /// gives it, written as Lean writes a letter of its kind, or, where the
    /// citation gives it none, what Lean is left to fill.
    pub(super) fn letter_given(
        &self,
        asked: &InstanceAsked<'_>,
        name: &str,
        page: &str,
        ty: &LetterType,
        in_general: bool,
    ) -> Route<Printed> {
        let InstanceAsked {
            binding,
            claim,
            things,
            general,
            ..
        } = *asked;
        let things_at = |var: &usize| things.taken_at(*var, self.worked_in.get());
        let Some(value) = binding.get(&Symbol::of(page)) else {
            return self.letter_unvalued(asked, name, page, ty);
        };
        // The value of a define that names its number, m/p of
        // `let r = m/p, a positive integer`, is that number, r.
        let value = self
            .witness_letters
            .iter()
            .find(|w| w.value.spelt_alike(value))
            .map_or(value, |w| &w.letter);
        match (ty, general.filter(|_| in_general)) {
            // A value of a wider type that a line says is in the letter's
            // type, its own or the one the item's general letters take, A +
            // B ∈ ℚ of reals or F(p/q) ∈ ℝ of a complex F: the number that
            // line gives.
            (LetterType::Number(own), at) => {
                let n = &at.unwrap_or(*own);
                match self.writer.number_fixed(value, *n) {
                    Route::Declined(d) => match self.said_number(value, *n) {
                        Some(line) => {
                            let printed =
                                super::super::tactics::bracket(line.chosen(*n));
                            self.note_said_used(SaidUsed {
                                line,
                                value: value.clone(),
                            });
                            Route::Built(printed)
                        }
                        None => Route::Declined(d),
                    },
                    built => built,
                }
            }
            // A property given by what it says of t, `fun t : α
            // => …`, t a member of what the property is of.
            (LetterType::Property(members), _) => {
                // Of things the citation gives numbers, the
                // numbers at the type the things are taken at.
                // Of things given sets, a set of them; of sets of
                // things, sets of what is given for those.
                let put = things.put(members, &things_at);
                let (of, of_type) = (put.letter(), put.member_type());
                match (value.notation(), value.children()) {
                    (PROPERTY_OF, [body]) => {
                        let mut letters = self.writer.letters.clone();
                        letters.insert(value.text().to_string(), of);
                        let inner = self.writer.with_letters(letters);
                        inner.formula(body).map(|b| {
                            lambda(
                                &super::super::names::letter(&value.text()),
                                of_type,
                                b,
                            )
                        })
                    }
                    _ if value.is_name() => Route::Built(super::super::tactics::hyp(
                        &super::super::names::letter(&value.text()),
                    )),
                    _ => Route::no("a property given by other than what it says"),
                }
            }
            // A function given for a function letter, of the
            // same types.
            // A function given by its values, k ↦ t, a sum's
            // term: `fun k : ℤ => t`, t in what it gives.
            (LetterType::Function { from, to }, given)
                if value.notation() == PROPERTY_OF =>
            {
                let [from] = from.as_slice() else {
                    return Route::no(
                        "a function by its values for a letter of several arguments",
                    );
                };
                // A function into the general type gives the
                // type chosen for it.
                let gives = given.unwrap_or(*to);
                match value.children() {
                    [body] => {
                        let inner = self.values_writer(value, *from, claim);
                        inner.number_fixed(body, gives).map(|b| {
                            lambda(
                                &super::super::names::letter(&value.text()),
                                super::super::doc::LeanType::Num(*from),
                                b,
                            )
                        })
                    }
                    _ => Route::no("a function by its values of other than one body"),
                }
            }
            // A map into matrices given by its values, k ↦ t^k·F(k), a
            // sum's term: `fun k : ℤ => t ^ k.toNat • F k`, k in the system
            // the claim's sum runs it over, as a function's is above.
            (
                LetterType::Map {
                    from,
                    to: super::super::expr::Members::Matrices(_),
                },
                _,
            ) if let ([super::super::expr::Members::Numbers(from)], PROPERTY_OF) =
                (from.as_slice(), value.notation()) =>
            {
                match value.children() {
                    [body] => {
                        let inner = self.values_writer(value, *from, claim);
                        inner.matrix_term(body).map(|b| {
                            lambda(
                                &super::super::names::letter(&value.text()),
                                super::super::doc::LeanType::Num(*from),
                                b,
                            )
                        })
                    }
                    _ => Route::no("a map by its values of other than one body"),
                }
            }
            (LetterType::Function { from, to }, given) => {
                let [from] = from.as_slice() else {
                    return Route::no(
                        "a function given for a letter of several arguments",
                    );
                };
                match self.writer.function_type(value) {
                    Route::Built(t)
                        if t == (FunctionTypes {
                            from: *from,
                            to: given.unwrap_or(*to),
                        }) =>
                    {
                        self.writer.function_printed(value)
                    }
                    // A function that takes the letter's numbers
                    // and gives numbers within its type, t of ℤ
                    // into ℤ for f of ℕ into ℝ: t between casts.
                    Route::Built(FunctionTypes {
                        from: takes,
                        to: gives,
                    }) if *from <= takes && gives <= given.unwrap_or(*to) => {
                        let wanted = given.unwrap_or(*to);
                        if let Some(map) = self.writer.map_into(value, *from, wanted) {
                            return map;
                        }
                        self.writer.function_printed(value).map(|f| {
                            mapped_through(
                                f,
                                super::super::doc::LeanType::Num(*from),
                                takes,
                                gives,
                                wanted,
                            )
                        })
                    }
                    Route::Built(_) => {
                        Route::no("a function given for a letter of other types")
                    }
                    Route::Declined(d) => Route::Declined(d),
                }
            }
            (LetterType::Statement, _) => self.writer.formula(value),
            // A thing given a number: the number, at the type
            // the things are taken at here.
            (LetterType::Member(super::super::expr::Members::Things(var)), _)
                if self.writer.is_number(value) =>
            {
                self.writer.number_fixed(value, things_at(var))
            }
            // A set of things given a set of numbers: the set at
            // the type the things are taken at here.
            (LetterType::Set(super::super::expr::Members::Things(var)), _)
                if matches!(
                    self.writer.set_members(value),
                    Some(super::super::expr::Members::Numbers(_))
                ) =>
            {
                self.writer.numbers_at(value, things_at(var))
            }
            _ => {
                self.given_to_things(ty, general.filter(|_| in_general), value, things)
            }
        }
    }

    /// The type an item's general letters take: the least that holds the
    /// claim and every value given them, a field's at least where the item
    /// divides; None where the item has no general letters.
    fn general_type(
        &self,
        sentence: &Sentence,
        binding: &Binding,
        claim: Option<&Node>,
        things: &ThingsGiven,
    ) -> Route<Option<super::super::templates::Num>> {
        let Some(g) = sentence.general else {
            return Route::Built(None);
        };
        let least = if g.field {
            super::super::templates::Num::Rat
        } else {
            super::super::templates::Num::Int
        };
        let mut at = self.worked_in.get().map_or(least, |w| w.max(least));
        let numbers: Vec<&Node> = claim
            .into_iter()
            .flat_map(|c| c.children().iter())
            .filter(|c| self.writer.is_number(c))
            .collect();
        for n in numbers {
            match self.writer.carrier(n) {
                Route::Built(c) => at = at.max(c),
                Route::Declined(d) => return Route::Declined(d),
            }
        }
        // A value the claim puts in a hole of a fixed type, A/B of ⌊A/B⌋ in
        // ℝ's, is of that type.
        let values: Vec<&Node> = sentence
            .binders
            .iter()
            .filter_map(|b| match b {
                Binder::Letter {
                    page,
                    general: true,
                    ..
                } => binding.get(&Symbol::of(page)),
                _ => None,
            })
            .collect();
        if let Some(c) = claim {
            at = at.max(self.held_in(c, &values));
        }
        for b in &sentence.binders {
            let Binder::Letter {
                page,
                ty,
                general: true,
                ..
            } = b
            else {
                continue;
            };
            let Some(value) = binding.get(&Symbol::of(page)) else {
                continue;
            };
            match self.given_type(value, ty, things, claim) {
                Route::Built(c) => at = at.max(c),
                Route::Declined(d) => return Route::Declined(d),
            }
        }
        // An item that orders holds in no type without an order, ℂ among
        // them: where each value Lean holds in ℂ is one a line the step
        // names says is real, F(p/q) of `F(p/q) ∈ ℝ`, the item is taken at
        // ℝ, each such value the real number its line gives
        // (`letter_given`).
        if g.ordered && at == Num::Complex {
            let complex_values_real = sentence.binders.iter().all(|b| {
                let Binder::Letter {
                    page,
                    general: true,
                    ..
                } = b
                else {
                    return true;
                };
                let Some(value) = binding.get(&Symbol::of(page)) else {
                    return true;
                };
                match self.writer.carrier(value).built() {
                    Some(Num::Complex) => self.integer_line(value, Num::Real).is_some(),
                    _ => true,
                }
            });
            if complex_values_real {
                at = Num::Real;
            }
        }
        Route::Built(Some(at))
    }

    /// The line that named a number the citation gave one of the item's
    /// letters (`integer_line`), where that line is what the checker found
    /// supplying the hypothesis `wanted` and `wanted` is of that number:
    /// `a/k ∈ ℕ` supplying `0 < a` at `a := a/k`. A line that names a number
    /// is left as it is (`proof_of`), so the hypothesis is not met with it
    /// as written but read from what it says of its number.
    fn naming_line(&self, s: &Supplied, wanted: &Printed) -> Option<SaidLine> {
        let SuppliedBy::Line(at) = &s.by else {
            return None;
        };
        let part = self.line_part(at).built()?;
        let chosen = chosen_witnesses(wanted);
        self.said_used
            .borrow()
            .iter()
            .find(|u| {
                u.line.proof.untyped() == part.proof.untyped()
                    && chosen.iter().any(|h| h.untyped() == u.line.proof.untyped())
            })
            .map(|u| u.line.clone())
    }

    /// The h of a whole number the step named for a term (`name_wholes`)
    /// whose order with 0 `wanted` asks, `0 < Classical.choose whole1`; None
    /// of any other claim.
    pub(super) fn named_order_asked(&self, wanted: &Printed) -> Option<Printed> {
        let TermKind::Infix { op, lhs, rhs } = &bare_term(wanted).kind else {
            return None;
        };
        if !matches!(op.symbol, "<" | "≤") || bare_term(lhs).text() != "0" {
            return None;
        }
        let [named] = chosen_witnesses(rhs).try_into().ok()?;
        self.writer
            .integers
            .iter()
            .find(|i| i.value.is_none() && i.proof.untyped() == named.untyped())?;
        Some(named)
    }

    /// That a whole number the step named for a term (`name_wholes`) is above
    /// 0 or at least 0, `0 < Classical.choose whole1` for a cited item's
    /// `0 < a` at `a := a/k` or an exhibit's a/k ∈ ℕ, from `line`, the proof
    /// of a line putting the term in ℕ or ℕ₀, `∃ m : ℤ, 0 < m ∧ (m : ℚ) =
    /// a/k`, which the checker found supplies it. The named number says only
    /// its equation with the term, so its order is the line's: the line's
    /// witness is the number by the two equations across the cast, and
    /// `omega` carries the order over. None where `wanted` is no such order
    /// or `says`, what the line says, is no such line.
    pub(super) fn named_number_order(
        &self,
        line: &Printed,
        says: &Printed,
        wanted: &Printed,
    ) -> Option<Printed> {
        let named = self.named_order_asked(wanted)?;
        // The line's `∃ m : ℤ, 0 < m ∧ ↑m = t`: its order first, of 0, then
        // the equation of its letter.
        let TermKind::Quantified {
            quant: super::super::doc::Quant::Exists,
            letter,
            guard: Some(order),
            body,
            ..
        } = &bare_term(says).kind
        else {
            return None;
        };
        let ordered = matches!(&bare_term(order).kind,
            TermKind::Infix { op, lhs, .. }
                if matches!(op.symbol, "<" | "≤") && bare_term(lhs).text() == "0");
        if !ordered || witness_equation(body, letter).is_none() {
            return None;
        }
        let line = line.clone();
        let number = Printed::applied(
            "Classical.choose",
            Source::Core,
            vec![named.clone()],
            super::super::doc::LeanType::Num(super::super::templates::Num::Int),
        );
        let spec = Printed::applied(
            "Classical.choose_spec",
            Source::Core,
            vec![named],
            super::super::doc::LeanType::Prop,
        );
        let same = Printed::infix(
            Op::EQUALS,
            number,
            t::hyp("w"),
            super::super::doc::LeanType::Prop,
        );
        // The two casts equal, so the two integers: `Int.cast_injective`, a
        // term, which no tactic after it in the line can be read into.
        let joined =
            applied_to(fields(t::bracket(spec), &["trans"]), t::symm(t::hyp("hw")));
        let injective = applied_to(t::lemma("Int.cast_injective"), joined);
        Some(t::by_term(doc::Proof::By(Tactic::Seq(vec![
            Tactic::Obtain {
                names: vec!["w".to_string(), "hw0".to_string(), "hw".to_string()],
                says: None,
                from: line,
            },
            Tactic::Have {
                name: "e".to_string(),
                says: same,
                proof: Box::new(doc::Proof::Term(injective)),
            },
            t::call("omega", vec![]),
        ]))))
    }

    /// A cited item's hypothesis supplied by a line that named one of the
    /// citation's numbers (`naming_line`): the order that line says of the
    /// number (`SaidLine::besides`), `(Classical.choose_spec h).1`, met with
    /// the hypothesis by `linarith only`. None where the line says nothing of
    /// the number besides its equation.
    fn from_naming_line(line: &SaidLine) -> Option<Printed> {
        let order = line.besides()?;
        Some(t::by_term(doc::Proof::By(t::call(
            "linarith",
            vec![TacticArg::Only, t::rules(vec![order])],
        ))))
    }

    /// What a cited item's letter is given where the citation gives it no
    /// value. A set: a map's domain, the X of `f : X → W`, is the domain of
    /// what f is given, within which its images are taken; the Z a map goes
    /// into is all of its type, which every map goes into; anything else is
    /// left to Lean.
    fn letter_unvalued(
        &self,
        asked: &InstanceAsked<'_>,
        name: &str,
        page: &str,
        ty: &LetterType,
    ) -> Route<Printed> {
        // A cited item's graph, its vertices or its edges, which no line
        // writes as a term to bind: the citing theorem's own, a page having
        // one graph as set.mm's reading does.
        if let Some(ours) = self.graph_part_given(asked.sentence, page) {
            return ours;
        }
        Route::Built(
            match (ty, self.given_domain(asked.sentence, name, asked.binding)) {
                (LetterType::Set(_), Some(Route::Built(d))) => d,
                (LetterType::Set(_), Some(Route::Declined(d))) => {
                    return Route::Declined(d)
                }
                (LetterType::Set(_), None) => super::super::expr::Printed::head(
                    "Set.univ",
                    super::super::doc::Source::Mathlib,
                ),
                // A function of a recursion the file lets, F of
                // D1, is the citing theorem's F, which the same
                // define lets.
                (LetterType::Function { .. }, _)
                    if self.writer.letters.get(page) == Some(ty) =>
                {
                    super::super::expr::Printed::letter(
                        super::super::names::letter(page),
                        ty.lean_type(),
                    )
                }
                // A function the item says nothing of but its type, whose
                // values' type nothing given tells Lean: any one does, and
                // `id` gives them its arguments' type.
                (LetterType::Map { to, .. }, _) if untold(asked, name, to) => {
                    Printed::constant("id", Source::Core, ty.lean_type())
                }
                _ => super::super::expr::Printed::of(
                    super::super::doc::TermKind::Elided,
                    ty.lean_type(),
                ),
            },
        )
    }

    /// Of a cited item's letter that is its graph, or the graph's vertices
    /// or edges, the citing theorem's graph, vertices or edges, by its Lean
    /// name; None for any other letter. Declined where the citing theorem
    /// lets no graph, or more than one.
    fn graph_part_given(
        &self,
        sentence: &Sentence,
        page: &str,
    ) -> Option<Route<Printed>> {
        let theirs = sentence.binders.iter().find_map(|b| match b {
            Binder::Letter {
                page: graph,
                ty:
                    LetterType::Graph {
                        vertices, edges, ..
                    },
                ..
            } => Some([graph.as_str(), vertices.as_str(), edges.as_str()]),
            _ => None,
        })?;
        let part = theirs.iter().position(|l| *l == page)?;
        let mut ours = self
            .writer
            .letters
            .iter()
            .filter_map(|(name, ty)| match ty {
                LetterType::Graph {
                    vertices, edges, ..
                } => Some([name, vertices, edges]),
                _ => None,
            });
        let ours = match (ours.next(), ours.next()) {
            (Some(g), None) => g,
            _ => {
                return Some(Route::no(
                    "a graph cited where the theorem lets no one graph",
                ))
            }
        };
        let name = ours[part];
        let ty = self.writer.letters.get(name.as_str())?.lean_type();
        Some(Route::Built(super::super::expr::Printed::letter(
            super::super::names::letter(name),
            ty,
        )))
    }

    /// What a citation gives a cited item's letter of things, a set of
    /// things or a map of things, the kinds `letter_given` has no rule for:
    /// the value written as Lean writes a letter of that kind, at the types
    /// the things are taken at here.
    fn given_to_things(
        &self,
        ty: &LetterType,
        given: Option<super::super::templates::Num>,
        value: &Node,
        things: &ThingsGiven,
    ) -> Route<Printed> {
        let things_at = |var: &usize| things.taken_at(*var, self.worked_in.get());
        let printed = match (ty, given) {
            // `letter_given` has a rule for each of these, whatever the
            // value, before it comes here.
            (
                LetterType::Number(_)
                | LetterType::Property(_)
                | LetterType::Function { .. }
                | LetterType::Statement,
                _,
            ) => unreachable!("a letter `letter_given` has a rule for"),
            // A map of things given by its values on numbers,
            // n ↦ 9ⁿ: `fun n : ℤ => 9 ^ n`, taking and giving
            // numbers at the types its two sides' things are
            // taken at here.
            (
                LetterType::Map {
                    from,
                    to: super::super::expr::Members::Things(to),
                },
                _,
            ) if let ([super::super::expr::Members::Things(from)], PROPERTY_OF) =
                (from.as_slice(), value.notation()) =>
            {
                match value.children() {
                    // Its letter a member of what the things are taken at here:
                    // numbers, or sets, x of x ↦ |x| over 𝒫{1, …, k}.
                    [body] => {
                        let put = things.put(
                            &super::super::expr::Members::Things(*from),
                            &things_at,
                        );
                        let mut letters = self.writer.letters.clone();
                        letters.insert(value.text().to_string(), put.letter());
                        let inner = self.writer.with_letters(letters);
                        // At its own type where that is wider, a count computed
                        // in ℤ as the step's lines compute it.
                        let at = match inner.carrier(body) {
                            Route::Built(own) => own.max(things_at(to)),
                            Route::Declined(_) => things_at(to),
                        };
                        inner.number_fixed(body, at).map(|b| {
                            lambda(
                                &super::super::names::letter(&value.text()),
                                put.member_type(),
                                b,
                            )
                        })
                    }
                    _ => Route::no("a map by its values of other than one body"),
                }
            }
            // A map from things into numbers given by its
            // values, x ↦ x·c for t : X → ℤ: `fun x : ℤ => x *
            // c`, x a member of what the things are taken at
            // here, its value a number of t's type.
            (
                LetterType::Map {
                    from,
                    to: super::super::expr::Members::Numbers(to),
                },
                given,
            ) if let ([from @ super::super::expr::Members::Things(_)], PROPERTY_OF) =
                (from.as_slice(), value.notation()) =>
            {
                let put = things.put(from, &things_at);
                let gives = given.unwrap_or(*to);
                match value.children() {
                    [body] => {
                        let mut letters = self.writer.letters.clone();
                        letters.insert(value.text().to_string(), put.letter());
                        let inner = self.writer.with_letters(letters);
                        inner.number_fixed(body, gives).map(|b| {
                            lambda(
                                &super::super::names::letter(&value.text()),
                                put.member_type(),
                                b,
                            )
                        })
                    }
                    _ => Route::no("a map by its values of other than one body"),
                }
            }
            // A function of numbers given for a map of things
            // into numbers, f for u : X → K: f itself where it
            // gives the numbers asked, else f's value cast up.
            (
                LetterType::Map {
                    from,
                    to: super::super::expr::Members::Numbers(to),
                },
                given,
            ) if let ([from @ super::super::expr::Members::Things(_)], true) = (
                from.as_slice(),
                self.writer.function_type(value).built().is_some(),
            ) =>
            {
                let wanted = given.unwrap_or(*to);
                let put = things.put(from, &things_at);
                match self.writer.function_type(value) {
                    Route::Built(FunctionTypes { to: gives, .. })
                        if gives == wanted =>
                    {
                        self.writer.function_printed(value)
                    }
                    Route::Built(FunctionTypes {
                        from: takes,
                        to: gives,
                    }) if gives < wanted => {
                        self.writer.function_printed(value).map(|f| {
                            mapped_through(f, put.member_type(), takes, gives, wanted)
                        })
                    }
                    Route::Built(_) => {
                        Route::no("a function given for a map into a narrower type")
                    }
                    Route::Declined(d) => Route::Declined(d),
                }
            }
            // A listed set whose members give no type, {∅},
            // given for a set of things that another letter
            // gives sets: a set of those.
            (LetterType::Set(super::super::expr::Members::Things(var)), _)
                if things.others.contains_key(var)
                    && self.writer.members_of(value).is_none() =>
            {
                self.writer.listed_as(value, &things.others[var])
            }
            // ∅ given for a member, the x := ∅ of |{x}| = 1 for
            // |{∅}|: with the type the writer gives ∅ inside
            // {∅} (`Writer::sets_of_nothing`), which ∅ alone
            // does not give Lean.
            (LetterType::Member(super::super::expr::Members::Things(_)), _)
                if value.notation() == EMPTY_SET =>
            {
                match self.writer.sets_of_nothing(slice::from_ref(value)) {
                    Some(set) => Route::Built(Printed::cast(
                        Printed::constant(
                            "∅",
                            super::super::doc::Source::Core,
                            set.member_type(),
                        ),
                        set.member_type(),
                    )),
                    None => self.writer.set_term(value),
                }
            }
            // A function of numbers given for a map of things, a
            // map `(t ∈ [a, b] ↦ f(t))` or a function letter for
            // E : α → β: the function as the writer writes one.
            (
                LetterType::Map {
                    from,
                    to: super::super::expr::Members::Things(_),
                },
                _,
            ) if matches!(
                from.as_slice(),
                [super::super::expr::Members::Things(_)]
            ) && self.writer.function_type(value).built().is_some() =>
            {
                self.writer.function_printed(value)
            }
            // A function given for a member of a set of functions, w for the u
            // of "u ∈ {x ∈ J : P}": the one of the set's that it is.
            (LetterType::Member(_), _) => self.writer.member_given(value),
            // A set or a map given for one: the term
            // as the writer writes a set's.
            (LetterType::Set(_) | LetterType::Map { .. }, _) => {
                self.writer.set_term(value)
            }
            // A group given for a group: its Lean name, as the type it is, so
            // that the item's types name it too, `(1 : K)` made `(1 : P)`.
            (LetterType::Group, _) => Route::Built(Printed::letter(
                super::super::names::letter(&value.text()),
                super::super::doc::LeanType::Universe,
            )),
            // A subgroup given for a subgroup: the `Subgroup G` itself, not
            // the set it stands for; a set shown to be one, the set
            // (`subgroup_of_set`).
            (LetterType::Subgroup(_), _)
                if !matches!(
                    self.writer.letters.get(value.text().as_str()),
                    Some(LetterType::Subgroup(_))
                ) =>
            {
                self.writer.set_term(value)
            }
            // A graph given for a graph: its function
            // from edges to ends, by its Lean name.
            (LetterType::Subgroup(_) | LetterType::Graph { .. }, _) => Route::Built(
                super::super::tactics::hyp(&super::super::names::letter(&value.text())),
            ),
            // The identity is no binder: `1` of the group.
            (LetterType::Identity(_), _) => {
                Route::no("an identity given as a letter of an item")
            }
            // A matrix over K, at the type K is taken at here: a real
            // matrix raised where K is ℂ.
            (LetterType::Matrix { .. }, Some(at)) => self
                .writer
                .matrix_term_over(value, super::super::templates::Scalars::Of(at)),
            (LetterType::Matrix { entries, .. }, None) => {
                self.writer.matrix_term_over(value, *entries)
            }
        };
        printed
    }

    /// The writer t of a map given by its values, k ↦ t, is written in: k a
    /// number of `from`, the type the map takes, and no longer the page's
    /// letter of that name. An integer k the claim's sum runs over from 0,
    /// 2^k given for a sum's term, is in ℕ₀ there, so that t is written as
    /// the claim's sum writes it.
    fn values_writer(
        &self,
        value: &Node,
        from: Num,
        claim: Option<&Node>,
    ) -> Writer<'a> {
        let mut letters = self.writer.letters.clone();
        letters.insert(value.text().to_string(), LetterType::Number(from));
        let mut inner = self.writer.with_letters(letters);
        inner.wholes.shift_remove(&*value.text());
        let index = claim
            .and_then(|c| super::super::expr::index_letter_system(c, &value.text()));
        if let (Num::Int, Some(system)) = (from, index) {
            inner.introduce(&value.text(), system);
        }
        inner
    }

    /// The type a value given a general letter is in: a number's own, a
    /// function by its values k ↦ t the type of t with k of the type the
    /// function takes, and a function letter's what it gives.
    pub(super) fn given_type(
        &self,
        value: &Node,
        ty: &LetterType,
        things: &ThingsGiven,
        claim: Option<&Node>,
    ) -> Route<super::super::templates::Num> {
        match (ty, value.children()) {
            (LetterType::Function { from, .. }, [body])
                if value.notation() == PROPERTY_OF =>
            {
                let [from] = from.as_slice() else {
                    return Route::no(
                        "a function by its values for a letter of several arguments",
                    );
                };
                let mut letters = self.writer.letters.clone();
                letters.insert(value.text().to_string(), LetterType::Number(*from));
                self.writer.with_letters(letters).carrier(body)
            }
            (LetterType::Function { .. }, _) => {
                self.writer.function_type(value).map(|t| t.to)
            }
            // A map of things into numbers given by its values, x ↦ x·c: the
            // type of x·c with x a number of the type the things are given;
            // given a function, what the function gives.
            (LetterType::Map { from, .. }, [body])
                if let ([super::super::expr::Members::Things(var)], PROPERTY_OF) =
                    (from.as_slice(), value.notation()) =>
            {
                // Things given other members, the maps of τ ↦ sgn(τ) over
                // the permutations: x one of those. Things given things,
                // x ↦ c of a set of the theorem's things: x one of them.
                let x = match (things.at.get(var), things.others.get(var)) {
                    (Some(takes), _) => LetterType::Number(*takes),
                    (None, Some(members)) => members.letter(),
                    (None, None) => {
                        LetterType::Member(super::super::expr::Members::Things(*var))
                    }
                };
                let mut letters = self.writer.letters.clone();
                letters.insert(value.text().to_string(), x);
                self.writer.with_letters(letters).carrier(body)
            }
            // A matrix given for one over K, a vector among them: what its
            // entries are, ℝ for a real matrix.
            (LetterType::Matrix { .. }, _) => self.writer.matrix_entries(value),
            // A map into matrices given by its values, k ↦ t^k·F(k), for one
            // into matrices over K: what t^k·F(k)'s entries are, k a number
            // of the map's domain.
            (
                LetterType::Map {
                    from,
                    to: super::super::expr::Members::Matrices(_),
                },
                [body],
            ) if let ([super::super::expr::Members::Numbers(from)], PROPERTY_OF) =
                (from.as_slice(), value.notation()) =>
            {
                self.values_writer(value, *from, claim).matrix_entries(body)
            }
            // Given a map letter into matrices: what its values' entries are.
            (
                LetterType::Map {
                    to: super::super::expr::Members::Matrices(_),
                    ..
                },
                _,
            ) => match self.writer.letters.get(&*value.text()) {
                Some(LetterType::Map {
                    to: super::super::expr::Members::Matrices(ty),
                    ..
                }) if value.is_name() => match &**ty {
                    LeanType::Matrix { entries, .. } => Route::Built(entries.num()),
                    _ => Route::no("a map into matrices of no matrix type"),
                },
                _ => Route::no(format!(
                    "{} is no map into matrices",
                    self.writer.grammar.print(value)
                )),
            },
            // Given a map letter into numbers, t : X → ℤ, what it gives.
            (LetterType::Map { .. }, _) => {
                match self.writer.letters.get(&*value.text()) {
                    Some(LetterType::Map {
                        to: super::super::expr::Members::Numbers(n),
                        ..
                    }) if value.is_name() => Route::Built(*n),
                    _ => self.writer.function_type(value).map(|t| t.to),
                }
            }
            // A set given for a `Set K` letter: the type of its numbers.
            (LetterType::Set(_), _) => match self.writer.set_members(value) {
                Some(super::super::expr::Members::Numbers(n)) => Route::Built(n),
                _ => Route::no(format!(
                    "{} is no set of numbers",
                    self.writer.grammar.print(value)
                )),
            },
            _ => self.writer.carrier(value),
        }
    }

    /// The item a reason cites, in Lean.
    pub(super) fn cited_item<'r>(&self, reason: Reason<'r>) -> Route<(&Item, &'r Cited)>
    where
        'a: 'r,
    {
        let Some(cited) = reason.cited else {
            return Route::no("a citation the checker did not read");
        };
        match self.sources.items.get(&cited.item) {
            Some(item) => Route::Built((item, cited)),
            None => Route::no(format!("{} has no Lean form", cited.item)),
        }
    }

    /// Sentence `k` of a claim citing a phrase's define, which Lean writes
    /// out as its meaning in the claim and the lines alike: read backward,
    /// the claim's parts each from where the checker found it
    /// (`Cited::unfolded`, `unfolded_proof`), `⟨s7, s6⟩`; read forward,
    /// the line the reading starts from (`Cited::firsts`), the part of its
    /// "and" that met the claim projected (`Concluded::part`), `s12.1`, and
    /// met with the claim as a hypothesis is with its line (`said_proof`).
    /// None where the record gives neither, or a witness's facts must be put
    /// in scope first.
    pub(super) fn phrase_proof(
        &self,
        cited: &Cited,
        k: usize,
        node: &Node,
    ) -> Option<Printed> {
        let wanted = self.writer.formula(node).built()?;
        let concluded = cited.concluded.get(k)?;
        // A "there is" the line cited states whole, with no witness shown:
        // that line says the meaning (`Unfolding::Stated`).
        if concluded.way == Way::Backward
            && cited.unfolding(k) == Some(Unfolding::Stated)
        {
            return self.first_proof(cited, k, &wanted);
        }
        if concluded.way == Way::Backward {
            let parts = cited.unfolded.get(k)?.as_ref()?;
            // What a line said of a witness, put in scope by `known`, is put
            // where each fact of it is proved (`unfolded_fact`).
            let mut known = Vec::new();
            return self.unfolded_proof(&wanted, parts.iter().collect(), &mut known);
        }
        // The definition's right side, in the item's letters.
        let meaning = self
            .sources
            .library
            .groups
            .get(&cited.item)
            .and_then(Option::as_ref)
            .and_then(|gs| gs.iter().flat_map(|g| &g.gives).nth(concluded.sentence))
            .and_then(|says| match (says.notation(), says.children()) {
                (BICONDITIONAL, [_, meaning]) => Some(meaning),
                _ => None,
            });
        cited.firsts.get(k)?.iter().find_map(|first| {
            let ProofSays { proof, says } = self.line_proof(&first.by).built()?;
            // The part of the definition's right side the claim is
            // (`Concluded::part`), projected from the line as Lean states the
            // meaning, `s12.1`; the whole line where the claim, as Lean
            // states it, has as many parts as the line, the right side's
            // parts Lean leaves out, "where W is a set", left out of both.
            let parts = conjoined_parts(&says);
            let whole = parts.len() == conjoined_parts(&wanted).len();
            let (proof, says) = match concluded.part.filter(|_| !whole) {
                Some(part) => {
                    // A part that is a phrase, "a touches b" of "(a touches
                    // b) and there is n …", is an "and" of its own in Lean,
                    // so the line is divided where the meaning's "and"s
                    // stand. A meaning Lean leaves a part out of, "where W
                    // is a set", has fewer in Lean, counted there.
                    let phrase = meaning
                        .filter(|m| (2..parts.len()).contains(&parts_joined(m)))
                        .and_then(|m| part_said(m, &says, part));
                    match phrase {
                        Some(said) => (fields(proof, &said.path), said.says),
                        None => {
                            let at = parts.get(part)?.clone();
                            let path = super::conversions::conjunct_path(&says, part)?;
                            (fields(proof, &path), at)
                        }
                    }
                }
                None => (proof, says),
            };
            self.said_proof(proof, says, &wanted, None).built()
        })
    }

    /// Whether the item is the claim as written, or once the identity
    /// elements the checker dropped are dropped from both, with nothing else
    /// apart; and the differences noted for the build to report. `exact`
    /// takes the two as written: not stated in two known types, which the
    /// comparison, reading a count's relation in ℕ, does not ask. An item's
    /// type variable is Lean's to fill.
    fn agreement(&self, asked: AgreementAsked<'_>) -> Agreement {
        let AgreementAsked {
            found,
            compared,
            claim,
            claim_read,
            counted,
            powered,
            cast_powers,
            bound,
            mut identities,
        } = asked;
        let known = |t: &Printed| {
            forms::relation_type(t).filter(|ty| things_of_type(ty).is_empty())
        };
        let two_types = matches!(
            (known(compared), known(claim)),
            (Some(a), Some(b)) if a != b
        );
        let agrees = found.is_empty()
            && !two_types
            && counted.is_empty()
            && powered.is_empty()
            && !cast_powers
            && bound.is_empty()
            && identities.is_empty()
            && !claim.is_truth()
            && forms::one_term_once_set(compared, claim, &self.set_values());
        let by_identities = found.is_empty()
            && !two_types
            && counted.is_empty()
            && powered.is_empty()
            && !cast_powers
            && bound.is_empty()
            && !identities.is_empty()
            && !claim.is_truth();
        // An identity element Lean writes cast up, `((1 : ℤ) : ℚ)`,
        // taken to the numeral first, so its rewrite meets it.
        if by_identities {
            identities.extend(forms::cast_unit_lemmas(compared));
            identities.extend(forms::cast_unit_lemmas(claim_read));
            identities.sort_unstable();
            identities.dedup();
        }
        Agreement {
            agrees,
            by_identities,
            identities,
        }
    }

    /// The term a citation gives, taken to the part of the item's sentence
    /// the claim is, with what it says. A claim that is itself the "and",
    /// read as its parts, is the whole; a sentence of the claim that one part
    /// of the "and" the reading gives met, "for all d …" of "p > 1 and for
    /// all d …", is that part as the checker's matcher met it
    /// (`Concluded::part`), its projection; and a claim that is one part of
    /// what that part gives read at the values, a property applied taken as
    /// its body (`Cited::within`), is the part of the "and" its body is.
    fn projected_reading(
        &self,
        asked: Projection<'_>,
        term: Printed,
        says: Option<Printed>,
    ) -> Route<ProjectedReading> {
        let Projection {
            node,
            iff,
            sentence,
            part,
            cited,
            k,
        } = asked;
        let whole = self.writer.page_and_sides(node).is_some();
        // What the reading gives: a definition's right side, a theorem's
        // sentence; its "and" is taken apart as its tree nests it.
        let read = match (iff, sentence.says.children()) {
            (true, [_, right]) => right,
            _ => &sentence.says,
        };
        let mut says = says;
        let path = match (whole, part) {
            (false, Some(at)) => match recorded_part_path(read, at, &self.writer) {
                Some(path) => Some(path),
                None => {
                    return Route::no(
                        "a reading whose \"and\" has fewer parts than the part the claim met",
                    )
                }
            },
            _ => None,
        };
        let term = match &path {
            Some(path) => {
                says = says.and_then(|s| along(&s, path));
                projected(term, path)
            }
            None => term,
        };
        let term = match (cited.within.get(k).copied().flatten(), &says) {
            (Some(j), Some(s)) => {
                // The part read at the values, its property applied as its
                // body (`at_values`), and the path to its part j there.
                let part = match &path {
                    Some(path) => node_along(read, path, &self.writer),
                    None => Some(read.clone()),
                };
                let inner = part
                    .map(|p| self.at_values(&p, &cited.binding))
                    .and_then(|at| recorded_part_path(&at, j, &self.writer));
                let Some(inner) = inner else {
                    return Route::no(
                        "a property's body whose \"and\" has fewer parts than the part the claim met",
                    );
                };
                says = along(&super::super::doc::forms::beta_reduced(s), &inner);
                projected(term, &inner)
            }
            _ => term,
        };
        Route::Built(ProjectedReading { term, says, path })
    }

    /// The differences between a cited item and the claim that are an integer
    /// power on one side and the natural power to its exponent's `toNat` on
    /// the other: each integer power whose exponent the record shows at least
    /// 0 (`nonneg_proof`) rewritten as the natural one, as `forms_converted`
    /// rewrites it, and what is left compared. An integer power of a natural
    /// number cast up, `a ^ (k : ℤ)`, is the natural power `a ^ k` with no
    /// fact asked (`zpow_natCast`). `found` is what differs before this.
    fn compare_powers(
        &self,
        found: Vec<super::super::doc::forms::FormDifference>,
        (compared, claim_read): (&Printed, &Printed),
        counted: &[Printed],
        (cited, sentence, node): (&Cited, &Sentence, &Node),
    ) -> PowerForms {
        let templates = self.writer.templates;
        let widen = |head: &str, at| templates.same_function_at(head, at);
        let mut found = found;
        let mut powered: Vec<NonNegative> = Vec::new();
        let mut cast_powers = false;
        let mut bound: Vec<forms::BoundPower> = Vec::new();
        let natural_casts = forms::casts_natural_exponent(compared)
            || forms::casts_natural_exponent(claim_read);
        let apart = |d: &forms::FormDifference| match d {
            forms::FormDifference::ToNat { .. } => true,
            forms::FormDifference::Cast { .. } => natural_casts,
            _ => false,
        };
        if found.iter().any(apart) {
            cast_powers = natural_casts;
            let mut zpow = forms::integer_exponents(compared);
            zpow.extend(forms::integer_exponents(claim_read));
            powered = self
                .exponents_shown_whole(cited, sentence, node)
                .into_iter()
                .filter(|w| zpow.iter().any(|e| forms::alike(e, &w.exponent)))
                .collect();
            // A power under a sum whose exponent names its letter,
            // at least 0 only for each letter in the sum's range
            // (`bound_rewrite`), where the other side takes that
            // exponent to ℕ.
            let apart_at: Vec<&Printed> = found
                .iter()
                .filter_map(|d| match d {
                    forms::FormDifference::ToNat { term, .. } => Some(term),
                    _ => None,
                })
                .collect();
            bound = forms::bound_integer_powers(compared)
                .into_iter()
                .chain(forms::bound_integer_powers(claim_read))
                .filter(|b| range_lower(&b.over).is_some())
                .filter(|b| apart_at.iter().any(|t| forms::alike(t, &b.exponent)))
                .collect();
            if !powered.is_empty() || cast_powers || !bound.is_empty() {
                let exponents: Vec<Printed> = powered
                    .iter()
                    .map(|w| w.exponent.clone())
                    .chain(bound.iter().map(|b| b.exponent.clone()))
                    .collect();
                let read = |t: &Printed| {
                    forms::with_natural_powers(
                        &forms::with_natural_counts(t, counted),
                        &exponents,
                    )
                };
                found = forms::differences(&read(compared), &read(claim_read), &widen);
            }
        }
        PowerForms {
            found,
            powered,
            cast_powers,
            bound,
        }
    }

    /// How the item a citation gives, its letters given their values, says
    /// what the claim says. `way` is how the citation reads the item's
    /// sentence, and `instance` the item applied to what the citation gives.
    pub(super) fn compare_forms(
        &self,
        reason: Reason,
        (k, node): (usize, &Node),
        cited: &Cited,
        sentence: &Sentence,
        (way, instance): (Way, &Instance),
    ) -> Route<FormComparison> {
        // An item read as written says what the claim says: where the two
        // write one term in different forms, the build reports it. The
        // sets whose counts differ only in form are converted.
        let mut counted: Vec<Printed> = Vec::new();
        // The sets the two count, each with why it is finite.
        let mut finite: Vec<ShownFinite> = Vec::new();
        // The exponents whose powers differ only in form, each with why it is
        // at least 0, converted alike.
        let mut powered: Vec<NonNegative> = Vec::new();
        // Whether an integer power of a natural number cast up is converted
        // to the natural power alike.
        let mut cast_powers = false;
        // The powers under a sum whose exponent names its letter, converted
        // for each letter in its range.
        let mut bound: Vec<super::super::doc::forms::BoundPower> = Vec::new();
        // Whether something differs that those conversions leave and the
        // cast table does not cover.
        let mut uncovered: Option<String> = None;
        // The rewrites of the identity elements the checker dropped meeting
        // the reading with the claim (`Cited::meetings`).
        let mut identities: Vec<&'static str> = Vec::new();
        // Whether a numeral's `toNat` is left once a reading is worked out.
        let mut numeral_to_nat = false;
        // A line that is the item's equation turned round, compared turned
        // back and closed by the equation's `symm`.
        let mut turned = false;
        // An item whose statement, its letters given, Lean writes as it
        // writes the line, up to what Lean takes as one term (a function
        // applied worked out, a bound letter renamed, a `set` letter read
        // as its value, `forms::alike_once_set`), closes the line by
        // `exact` alone. Two that are alike but for casts are not enough:
        // an item over any ring given ℤ writes `n ^ (2 : ℤ)`, which ℤ has
        // no power for, and the comparison keeps casts.
        let mut agrees = false;
        // An item that is the line once the identity elements the checker
        // dropped are dropped from both (`Cited::meetings`), with nothing else
        // apart: closed by those rewrites, as a conversion of them alone.
        let mut by_identities = false;
        // What the reading gives, as Lean states it at the citation's values:
        // the sentence as written, or the side a forward reading reaches.
        let compared = match way {
            Way::AsWritten => Some(instance.statement.clone()),
            Way::Forward => consequent(&instance.statement),
            Way::Backward | Way::AtAPoint => None,
        };
        // The claim as the step closes it: a function a cited define gives
        // written out at its argument (`put_define`), f(x) as F(x), as the
        // goal is before the citation closes it. A function a step has
        // narrowed keeps its name, its equation being in the wider type.
        let narrowed: Vec<String> =
            self.narrowings.iter().map(|n| n.function.clone()).collect();
        // So is a function the header lets, as `conclusion` rewrites the
        // goal by its equation (`header_functions_applied`).
        let defines = match self.defines_read(reason.just.line, &reason.just.refs) {
            Route::Built(d) => d,
            Route::Declined(d) => return Route::Declined(d),
        };
        let headers = match way {
            Way::AsWritten | Way::Forward => {
                match self.header_functions_applied(reason.just, &instance.headers) {
                    Route::Built(h) => h,
                    Route::Declined(d) => return Route::Declined(d),
                }
            }
            Way::Backward | Way::AtAPoint => Vec::new(),
        };
        let written = defines
            .iter()
            .filter(|d| {
                (!d.params.is_empty() || sum_of_powers(&d.value, &self.writer))
                    && !narrowed.contains(&d.name.text().to_string())
            })
            .chain(headers.iter().map(|h| &h.define))
            .fold(node.clone(), |n, d| self.put_define(&n, d));
        let stated = match written.spelt_alike(node) {
            true => self.claim_as_stated(reason.just.line, node),
            false => self.writer.formula(&written).built(),
        };
        if let Some(compared) = compared {
            if let Some(claim) = stated {
                let templates = self.writer.templates;
                let widen = |head: &str, at| templates.same_function_at(head, at);
                // Which way the item's equation faces the claim, as the
                // checker met them (`Cited::facings`).
                turned = matches!(
                    cited.facings.get(k).copied().flatten(),
                    Some(Facing::Turned)
                );
                // A denied equation, `0 ≠ aᵐ` of the item's `aᵐ ≠ 0`, has no
                // facing: how the two met says it is turned.
                turned |= forms::denies_equation(&claim)
                    && (cited.meetings.get(k))
                        .is_some_and(|m| m.as_ref().is_some_and(|m| m.turned));
                let claim = match turned {
                    true => forms::turned_statement(&claim),
                    false => claim,
                };
                // The identity elements the checker dropped meeting the two,
                // x − 0 read as x (`Cited::meetings`), dropped from both as
                // the conversion's rewrites drop them, and compared so: each
                // rewrite that has an element to drop in the two as Lean
                // writes them (`rewrites_standing`). A claim the goal was
                // already taken to without its elements (`claim_without`)
                // may leave a drop the checker made nothing to drop.
                identities = cited
                    .meetings
                    .get(k)
                    .cloned()
                    .flatten()
                    .map(|m| m.identities().filter_map(identity_lemma).collect())
                    .unwrap_or_default();
                identities.sort_unstable();
                identities.dedup();
                identities = rewrites_standing(identities, &compared, &claim);
                // With functions given as values applied first, as `simp`
                // reads them: (fun k => x ^ (m + 1 - k)) 0 is x ^ (m + 1 - 0).
                let (compared, claim_read) = match identities.is_empty() {
                    true => (compared, claim.clone()),
                    false => (
                        forms::with_identities_dropped(
                            &forms::beta_reduced(&compared),
                            &identities,
                        ),
                        forms::with_identities_dropped(
                            &forms::beta_reduced(&claim),
                            &identities,
                        ),
                    ),
                };
                numeral_to_nat = leaves_numeral_to_nat(&compared)
                    || leaves_numeral_to_nat(&claim_read);
                let mut found = forms::differences(&compared, &claim_read, &widen);
                // An item that counts the set in ℕ∞ at a value in ℕ₀, for a
                // claim that counts it in ℤ: its count and the value's
                // `toNat` are what `count_value_met` converts, of any set.
                if let [first, second] = node.children() {
                    let value = match turned {
                        true => first,
                        false => second,
                    };
                    if self
                        .count_value_nonneg(value, &compared, &claim_read)
                        .is_some()
                    {
                        found.clear();
                    }
                }
                for d in &found {
                    if let forms::FormDifference::Count {
                        item_set, line_set, ..
                    } = d
                    {
                        for set in [item_set, line_set] {
                            if !counted.contains(set) {
                                counted.push(set.clone());
                            }
                        }
                    }
                }
                // A count is converted only of a set shown finite
                // (`finite_counted`): one not shown so has no count in ℕ to
                // be taken to, and its difference stays. Both rewritten as
                // `forms_converted` rewrites them, what is left is what the
                // conversion leaves.
                if !counted.is_empty() {
                    finite = self.finite_counted(cited, sentence, node);
                    counted.retain(|s| finite.iter().any(|f| forms::alike(&f.set, s)));
                }
                if !counted.is_empty() {
                    found = forms::differences(
                        &forms::with_natural_counts(&compared, &counted),
                        &forms::with_natural_counts(&claim_read, &counted),
                        &widen,
                    );
                }
                PowerForms {
                    found,
                    powered,
                    cast_powers,
                    bound,
                } = self.compare_powers(
                    found,
                    (&compared, &claim_read),
                    &counted,
                    (cited, sentence, node),
                );
                let exponents: Vec<Printed> = powered
                    .iter()
                    .map(|w| w.exponent.clone())
                    .chain(bound.iter().map(|b| b.exponent.clone()))
                    .collect();
                let converted = |t: &Printed| {
                    forms::with_natural_powers(
                        &forms::with_natural_counts(t, &counted),
                        &exponents,
                    )
                };
                let by_casts = found
                    .iter()
                    .all(|d| matches!(d, forms::FormDifference::Cast { .. }));
                let covered = by_casts
                    && super::super::casts::norm_cast_crosses(
                        &converted(&compared),
                        &converted(&claim_read),
                    );
                uncovered = found
                    .first()
                    .filter(|_| !covered)
                    .map(forms::FormDifference::describe);
                Agreement {
                    agrees,
                    by_identities,
                    identities,
                } = self.agreement(AgreementAsked {
                    found,
                    compared: &compared,
                    claim: &claim,
                    claim_read: &claim_read,
                    counted: &counted,
                    powered: &powered,
                    cast_powers,
                    bound: &bound,
                    identities,
                });
            }
        }
        Route::Built(FormComparison {
            counted,
            finite,
            powered,
            cast_powers,
            bound,
            uncovered,
            identities,
            numeral_to_nat,
            turned,
            agrees,
            by_identities,
        })
    }

    /// The sentences of the claim of the step or requires line justified at
    /// `line`, as the checker read them; none of a reason that is neither's.
    pub(super) fn claim_trees(&self, line: usize) -> Vec<Node> {
        let steps = self
            .thm
            .steps
            .iter()
            .filter(|s| s.just.line == line)
            .flat_map(|s| s.claim.sentences());
        // A step's requires lines, a let's and an `assume`'s alike.
        let requires = self
            .thm
            .steps
            .iter()
            .flat_map(|s| &s.requires)
            .chain(self.thm.unstepped_requires())
            .filter(|r| r.by.as_ref().is_ok_and(|just| just.line == line))
            .flat_map(|r| r.fact.sentences());
        steps
            .chain(requires)
            .filter_map(|s| self.rec.page.get(&s).cloned())
            .collect()
    }

    /// Sentence `k` of a claim of `sentences` proved as a whole, joined by
    /// "and" as the page joins them: the whole by `prove`, and its part.
    pub(super) fn sentence_of_whole(
        &self,
        sentences: Vec<Node>,
        k: usize,
        prove: impl Fn(&Node) -> Route<doc::Proof>,
    ) -> Route<doc::Proof> {
        let path = page_sentence_path(k, sentences.len());
        let Some(whole) = page::conjoined(self.writer.grammar, sentences) else {
            return Route::no("a claim whose sentences join by no \"and\"");
        };
        let says = match self.writer.formula(&whole) {
            Route::Built(says) => says,
            Route::Declined(d) => return Route::Declined(d),
        };
        prove(&whole).map(|proof| {
            let whole = super::super::tactics::bracket(shown(says, proof));
            doc::Proof::Term(fields(whole, &path))
        })
    }

    /// The proof of sentence `k`, `node`, of a claim of several sentences by
    /// a method that proves one statement: `prove` of the sentence where it
    /// is the claim's only one, or where each sentence is one part of what
    /// the method gives; of the whole claim where a sentence is an "and" of
    /// its own, `A and B. C` of a line that says `A and B and C`.
    pub(super) fn sentence_proof(
        &self,
        line: usize,
        k: usize,
        node: &Node,
        prove: impl Fn(&Node) -> Route<doc::Proof>,
    ) -> Route<doc::Proof> {
        let sentences = self.claim_trees(line);
        let joined = |s: &Node| conjunct_count(s, &self.writer) > 1;
        match sentences.len() > 1 && sentences.iter().any(joined) {
            true => self.sentence_of_whole(sentences, k, prove),
            false => prove(node),
        }
    }

    /// Sentence `k` of a claim, by the item its reason cites. The record
    /// has a conclusion for each part of the claim, its sentences and their
    /// "and"s taken apart (`Concluded`): a sentence's are those past the
    /// parts of the sentences before it, and one that is an "and" is proved
    /// part by part. An item that concludes a statement letter concludes the
    /// claim whole, of which the sentence is a part.
    pub(super) fn citation(
        &self,
        reason: Reason,
        k: usize,
        node: &Node,
    ) -> Route<super::super::doc::Proof> {
        let sentences = self.claim_trees(reason.just.line);
        // A sentence of numerals alone among others, the `2 = 2` the item
        // says of two pairs alike in it: worked out, as the item's own cast
        // tactics would leave nothing of it to take across.
        if sentences.len() > 1 && node.names().is_empty() {
            let said = self.claim_as_stated(reason.just.line, node);
            if let Some(proof) = said.as_ref().and_then(lean_truth) {
                return Route::Built(doc::Proof::Term(proof));
            }
        }
        let counts: Vec<usize> = sentences
            .iter()
            .map(|s| conjunct_count(s, &self.writer))
            .collect();
        let concluded = reason.cited.map_or(0, |c| c.concluded.len());
        if sentences.len() > 1 && concluded == 1 {
            let prove = |whole: &Node| self.conclusion(reason, 0, whole);
            return self.sentence_of_whole(sentences, k, prove);
        }
        let apart = counts.iter().any(|n| *n > 1);
        if !apart || counts.iter().sum::<usize>() != concluded {
            return self.conclusion(reason, k, node);
        }
        let first = counts.iter().take(k).sum();
        self.conclusion_parts(reason, first, node)
    }

    /// A sentence of a claim whose parts are the conclusions from `first`
    /// on, each side of an "and" proved by its own.
    fn conclusion_parts(
        &self,
        reason: Reason,
        first: usize,
        node: &Node,
    ) -> Route<super::super::doc::Proof> {
        self.conclusion_nest(reason, first, &Nest::of(node, &self.writer))
    }

    /// `conclusion_parts` of the parts `nest` groups.
    fn conclusion_nest(
        &self,
        reason: Reason,
        first: usize,
        nest: &Nest,
    ) -> Route<super::super::doc::Proof> {
        let Nest::And { left, right, .. } = nest else {
            return self.conclusion(reason, first, nest.whole());
        };
        let past = first + left.count();
        let mut sides = Vec::new();
        for (from, side) in [(first, left), (past, right)] {
            let says = match self.writer.formula(side.whole()) {
                Route::Built(says) => says,
                Route::Declined(d) => return Route::Declined(d),
            };
            sides.push(match lean_truth(&says) {
                Some(p) => p,
                None => match self.conclusion_nest(reason, from, side) {
                    Route::Built(doc::Proof::Term(p)) => p,
                    Route::Built(p) => super::super::tactics::by_term(p),
                    Route::Declined(d) => return Route::Declined(d),
                },
            });
        }
        Route::Built(doc::Proof::Term(super::super::expr::anonymous(sides)))
    }

    /// Conclusion `k` of what a reason's claim takes from the item it cites,
    /// which `node` is.
    fn conclusion(
        &self,
        reason: Reason,
        k: usize,
        node: &Node,
    ) -> Route<super::super::doc::Proof> {
        let (item, cited) = match self.cited_item(reason) {
            Route::Built(x) => x,
            Route::Declined(d) => return Route::Declined(d),
        };
        // A phrase's define cited, `D1 n := 6, from 2`: the phrase is
        // written out as its meaning in the claim and in the lines alike, so
        // the claim is what the lines it cites say, in the claim's own
        // words, and the definition, whose two sides are one, adds nothing.
        let phrase = super::super::items::record_of(self.sources.records, &cited.item)
            .filter(|r| r.phrase.is_some() && r.kind == RecordKind::Definition);
        if let Some(r) = phrase {
            // A phrase naming a value, written out, makes its definition the
            // meaning on both sides, `(x + x) / 2 = (x + x) / 2`. Where the
            // checker met it with the claim as written, a bound letter
            // renamed at most (`Cited::meetings`), the claim is that
            // identity, as the define's own item is `rfl`; otherwise the
            // lines the step cites say it.
            let met_as_written = cited.meetings.get(k).is_some_and(|m| {
                m.as_ref().is_some_and(|m| {
                    matching::Meeting {
                        renamed: false,
                        ..m.clone()
                    }
                    .as_written()
                })
            });
            // Read at a point, the define's map applied there is its rule
            // at the point by β-reduction, which `rfl` sees: Lean's function
            // is the rule on its whole type, so the membership in the map's
            // domain the step cites is not needed here (Metamath uses it).
            let at_a_point = cited
                .concluded
                .get(k)
                .is_some_and(|c| c.way == Way::AtAPoint);
            if at_a_point
                || names_value(r, &self.sources.library.groups) && met_as_written
            {
                let Some(stated) = self.claim_as_stated(reason.just.line, node) else {
                    return Route::no("a claim Lean states no form of");
                };
                return Route::Built(doc::Proof::Term(
                    super::super::sets::identity_proof(&stated),
                ));
            }
            return match self.phrase_proof(cited, k, node) {
                Some(p) => Route::Built(doc::Proof::Term(p)),
                None => {
                    Route::no("a phrase's define cited where no line says the claim")
                }
            };
        }
        let Some(concluded) = cited.concluded.get(k) else {
            return Route::no("a claim sentence no conclusion of the item gives");
        };
        let Some(sentence) = item.sentences.get(concluded.sentence) else {
            return Route::no("a conclusion the item does not have in Lean");
        };
        let binding = cited.binding_with_written();
        // The item's values are written as the claim writes them, a rule's
        // letter in the range of the claim's sum: of a claim that names the
        // sum, as it is with the sum put in.
        let asked = self
            .cited_defines(&reason.just.refs)
            .iter()
            .filter(|d| d.params.is_empty() && sum_of_powers(&d.value, &self.writer))
            .filter(|d| read_out_in_claim(cited, k, &d.name.text()))
            .fold(node.clone(), |n, d| self.put_define(&n, d));
        let instance = match self.instance_of(
            sentence,
            &binding,
            Some(&asked),
            cited,
            &reason.just.refs,
        ) {
            Route::Built(i) => i,
            Route::Declined(d) => return Route::Declined(d),
        };
        let comparison = match self.compare_forms(
            reason,
            (k, node),
            cited,
            sentence,
            (concluded.way, &instance),
        ) {
            Route::Built(c) => c,
            Route::Declined(d) => return Route::Declined(d),
        };
        let statement = instance.statement.clone();
        let by_name = instance.headers;
        let inst = instance.term;
        let iff = sentence.says.notation() == BICONDITIONAL;
        let implication = matches!(sentence.says.notation(), CONDITIONAL | IMPLICATION);
        // What the term the reading gives says, as Lean has it: the sentence,
        // or the side a forward reading reaches.
        let says = match concluded.way {
            Way::AsWritten => Some(statement.clone()),
            Way::Forward => consequent(&statement),
            Way::Backward | Way::AtAPoint => None,
        };
        // The claim as Lean states it (`claim_as_stated`), and whether a line
        // states it so (`stated_form`).
        let stated = self.stated_form(reason.just.line, node);
        let claim_lean = self.claim_as_stated(reason.just.line, node);
        let premise = || match self
            .premise(cited, k, &statement)
            .or_else(|| self.premise_through_headers(reason.just, cited, k, &statement))
        {
            Some(p) => Route::Built(p),
            None => Route::no("a premise of a cited sentence no line says"),
        };
        let term = match concluded.way {
            Way::AsWritten => inst,
            Way::Forward if iff => match premise() {
                Route::Built(p) => forwards_of(inst, p),
                Route::Declined(d) => return Route::Declined(d),
            },
            Way::Forward if implication => match premise() {
                Route::Built(p) => applied_to(inst, p),
                Route::Declined(d) => return Route::Declined(d),
            },
            Way::Forward => {
                return Route::no("a forward reading of a sentence that is no ↔ or if")
            }
            // Only a define's sentence is read at a point, and a define
            // cited is closed above (`phrase_proof`).
            Way::AtAPoint => {
                return Route::no("a reading at a point of an item that is no define")
            }
            Way::Backward => {
                // A function the header lets, V(N), rewritten in the goal by
                // its equation first, so the claim read is its rule there
                // (`header_functions_applied`).
                let headers = match self.header_functions_applied(reason.just, &by_name)
                {
                    Route::Built(h) => h,
                    Route::Declined(d) => return Route::Declined(d),
                };
                let written = headers
                    .iter()
                    .fold(node.clone(), |n, h| self.put_define(&n, &h.define));
                let claim_lean = match headers.is_empty() {
                    true => claim_lean,
                    false => self.writer.formula(&written).built(),
                };
                let proof = self.definition_backwards(Backwards {
                    k,
                    node: &written,
                    cited,
                    sentence,
                    statement: &statement,
                    inst,
                    claim_lean: &claim_lean,
                    stated: stated.is_some() && headers.is_empty(),
                });
                let rules = header_rules(&headers, node);
                if rules.is_empty() {
                    return proof;
                }
                let rewrite =
                    super::super::tactics::call("rw", vec![TacticArg::Rules(rules)]);
                return proof.map(|p| haves_then(vec![rewrite], p));
            }
        };
        let ProjectedReading { term, says, path } = match self.projected_reading(
            Projection {
                node,
                iff,
                sentence,
                part: concluded.part,
                cited,
                k,
            },
            term,
            says,
        ) {
            Route::Built(p) => p,
            Route::Declined(d) => return Route::Declined(d),
        };
        // A define the step cites is written out first, as for algebra,
        // where the record read it out in the claim to meet the item
        // (`Meeting::unfolded`); one the item's values name is met by name.
        let mut defines = self.cited_defines(&reason.just.refs);
        defines.retain(|d| read_out_in_claim(cited, k, &d.name.text()));
        // A function a step has narrowed has its define's equation in the
        // wider type, `↑(f x) = F ↑x` (`narrowed_function`), which meets the
        // goal only where Lean writes f applied and cast up: in a goal of
        // f's own type it is left out.
        let narrowed: Vec<String> =
            self.narrowings.iter().map(|n| n.function.clone()).collect();
        let cast_up_in_goal = |name: &str| {
            claim_lean.as_ref().is_some_and(|c| {
                c.walk().iter().any(|n| {
                    let super::super::doc::TermKind::Cast { inner, .. } = &n.kind
                    else {
                        return false;
                    };
                    matches!(&bare_term(inner).kind,
                        super::super::doc::TermKind::App { head, .. }
                            if matches!(&head.kind,
                                super::super::doc::TermKind::Letter(l)
                                    if *l == super::super::names::letter(name)))
                })
            })
        };
        defines.retain(|d| {
            !narrowed.iter().any(|k| *k == *d.name.text())
                || cast_up_in_goal(&d.name.text())
        });
        let in_goal: Vec<String> = defines
            .iter()
            .filter(|d| d.params.is_empty())
            .map(|d| d.proof.clone())
            .collect();
        let outer_in_goal = self.defines_in_goal.replace(in_goal);
        // A function the header lets, V(N), is rewritten in the goal by its
        // equation at each argument the record found its domain said for
        // (`header_functions_applied`).
        let headers = match self.header_functions_applied(reason.just, &by_name) {
            Route::Built(h) => h,
            Route::Declined(d) => {
                self.defines_in_goal.replace(outer_in_goal);
                return Route::Declined(d);
            }
        };
        if let Some(proof) = says
            .as_ref()
            .and_then(|says| self.item_through_headers(reason.just, &term, says))
        {
            self.defines_in_goal.replace(outer_in_goal);
            return Route::Built(proof);
        }
        // A function a define gives, M(X), is written out in the goal before
        // the claim is closed (`written_out`), so the claim closed is its
        // rule at the argument.
        // So is a term a define names, a sum, whose powers the item writes
        // otherwise.
        let written_node = defines
            .iter()
            .filter(|d| !d.params.is_empty() || sum_of_powers(&d.value, &self.writer))
            .chain(headers.iter().map(|h| &h.define))
            .fold(node.clone(), |n, d| self.put_define(&n, d));
        // A claim whose two sides are one term once every define is put in,
        // deg(x) = |T| of T = {a ∈ E : x is incident with a}, is closed by
        // writing them out in it, which leaves `a = a`, as an algebra step's
        // is: the item, a definition written out as itself, adds nothing.
        let all_put = defines
            .iter()
            .fold(node.clone(), |n, d| self.put_define(&n, d));
        // Or Lean writes the two as one: the domain of a function on D is D.
        let same_sides = all_put.notation() == EQUALITY
            && (matches!(all_put.children(), [l, r] if l.spelt_alike(r))
                || claim_lean
                    .as_ref()
                    .is_some_and(|c| self.one_term_with_defines(c, &defines)));
        if same_sides && headers.is_empty() && !all_put.spelt_alike(node) {
            let goal = RewriteAt {
                at: super::super::doc::Location::Goal,
                said: vec![node.clone()],
                stated: self.writer.formula(node).built().into_iter().collect(),
            };
            self.defines_in_goal.replace(outer_in_goal);
            return Route::Built(super::super::doc::Proof::By(Tactic::Seq(
                self.sides_written_out(&defines, goal, &self.writer),
            )));
        }
        // What the item says is the claim once each `set` letter is read as
        // its value, `r(a) = z` of an r the step gives the item by its rule:
        // Lean sees through the letter, and nothing is written out. So is
        // one the record met turned, `z = r(a)`, by the item turned round.
        let as_faced = match (&says, &claim_lean) {
            (Some(says), Some(claim)) => {
                let (faced, proof) = match comparison.turned {
                    true => (
                        forms::turned_statement(says),
                        turned_proof(term.clone(), says),
                    ),
                    false => (says.clone(), term.clone()),
                };
                forms::one_term_once_set(&faced, claim, &self.set_values())
                    .then_some(proof)
            }
            _ => None,
        };
        if let Some(proof) =
            as_faced.filter(|_| !defines.is_empty() && headers.is_empty())
        {
            self.defines_in_goal.replace(outer_in_goal);
            return Route::Built(doc::Proof::By(Tactic::Exact(proof)));
        }
        let (closing_node, claim_lean) = if written_node.spelt_alike(node) {
            (node, claim_lean)
        } else {
            (&written_node, self.writer.formula(&written_node).built())
        };
        // An item that says a natural power of an integer is one gives the
        // claim nothing to read where the claim's exponent is an integer
        // the page shows not negative, 2^(n − 1); the writer gives the
        // witness.
        let closed = self.close_citation(
            CitationClosing {
                node: closing_node,
                k,
                cited,
                sentence,
                way: concluded.way,
                path,
                claim_lean,
                stated: stated.is_some(),
            },
            comparison,
            term,
            says,
        );
        self.defines_in_goal.replace(outer_in_goal);
        let closed = match closed {
            Route::Built(closed) => closed,
            Route::Declined(d) => return Route::Declined(d),
        };
        // The goal alone: each line the item is given puts the defines in
        // itself, where it is passed (`supplied_proof`).
        let goal = RewriteAt {
            at: super::super::doc::Location::Goal,
            said: vec![node.clone()],
            stated: self.writer.formula(node).built().into_iter().collect(),
        };
        let mut before = written_out(&defines, &[goal], &self.writer);
        // The goal's casts pushed in before the citation closes it, where
        // the item states its own as they stand: the item's pushed in the
        // same way, which a complex power of a real, √ of a number not
        // shown at least 0, lets through where lifting them would not.
        let pushes = before.iter().any(|t| {
            matches!(t, Tactic::Call { tactic, .. } if tactic.name() == "push_cast")
        });
        let closed = match (pushes, closed) {
            (true, super::super::doc::Proof::Term(term))
            | (true, super::super::doc::Proof::By(Tactic::Exact(term))) => {
                super::super::doc::Proof::By(t::on_h(
                    &term,
                    vec![
                        t::push_cast(Some(t::at_h(false))),
                        Tactic::Exact(t::hyp(HELD)),
                    ],
                ))
            }
            (_, closed) => closed,
        };
        // Of a function the lines apply and the claim does not, m ∈ A(j) read
        // as what the rule of A says of m, there is nothing to rewrite.
        let rules = header_rules(&headers, node);
        if !rules.is_empty() {
            before.push(super::super::tactics::call(
                "rw",
                vec![TacticArg::Rules(rules)],
            ));
        }
        Route::Built(haves_then(before, closed))
    }

    /// Whether the sides of the equation Lean writes as `claim` are one term
    /// once the names of `defines` are their values, which `simp only` with
    /// the defines' equations closes: `H = D` with H the domain of a
    /// function on D, whose `set` value is D.
    fn one_term_with_defines(&self, claim: &Printed, defines: &[CitedDefine]) -> bool {
        let TermKind::Infix { op, lhs, rhs } = &bare_term(claim).kind else {
            return false;
        };
        let mut values = self.set_values();
        values.retain(|name, _| {
            defines
                .iter()
                .any(|d| d.params.is_empty() && *name == names::letter(&d.name.text()))
        });
        let [left, right] =
            [lhs, rhs].map(|side| forms::with_values(side, &values, values.len()));
        op.symbol == "=" && substitution::written_alike(Some(left), Some(right))
    }

    /// The tactics closing `goal`, an equation whose two sides are one term
    /// on the page once the names of `defines` are written out: the rewrite,
    /// which closes it, or leaves a cast to push first (`values_cast_up`).
    pub(super) fn sides_written_out(
        &self,
        defines: &[CitedDefine],
        goal: RewriteAt,
        writer: &Writer,
    ) -> Vec<Tactic> {
        let push = self.values_cast_up(&goal, defines);
        let mut lines = written_out_as(defines, &[goal], writer, push);
        if push {
            lines.push(super::super::tactics::call("rfl", vec![]));
        }
        lines
    }

    /// Whether writing the names of `defines` out in a goal whose two sides
    /// are then one term on the page leaves a cast to push before Lean has
    /// them one: `((j! : ℤ) : ℝ)` of an integer c = j! cast up, beside the
    /// `(j! : ℝ)` the other side writes.
    fn values_cast_up(&self, goal: &RewriteAt, defines: &[CitedDefine]) -> bool {
        let valued: BTreeSet<String> = defines
            .iter()
            .filter(|d| d.params.is_empty() && !d.value.children().is_empty())
            .map(|d| names::letter(&d.name.text()))
            .collect();
        goal.stated.iter().any(|claim| {
            let casts_one = claim.walk().into_iter().any(|t| {
                let TermKind::Cast { inner, .. } = &t.kind else {
                    return false;
                };
                matches!(&bare_term(inner).kind, TermKind::Letter(l) if valued.contains(l))
            });
            casts_one && !self.one_term_with_defines(claim, defines)
        })
    }

    /// The proof a citation gives of its claim, once its term is projected to
    /// the part of the item's sentence the claim is and the item compared
    /// with the claim: the conversions the comparison found, the item read in
    /// the step's spelling, or the closer's rules.
    fn close_citation(
        &self,
        asked: CitationClosing<'_>,
        comparison: FormComparison,
        term: Printed,
        says: Option<Printed>,
    ) -> Route<super::super::doc::Proof> {
        let CitationClosing {
            node,
            k,
            cited,
            sentence,
            way,
            path,
            claim_lean,
            stated,
        } = asked;
        let FormComparison {
            counted,
            finite,
            powered,
            cast_powers,
            bound,
            uncovered,
            identities,
            numeral_to_nat,
            turned,
            agrees,
            by_identities,
        } = comparison;
        // The part of the item's sentence the reading gives, the sentence as
        // written or the side a forward reading reaches, and of it the part
        // of an "and" the step takes, at the citation's values, written as
        // the step's lines are (`docs/LEAN.md`, a citation). Kept where it is
        // spelt otherwise than Lean's statement of that part, which
        // the reading of the item then reads as it
        // (`spelling::read_as_written`).
        // What the reading gives at the values is the checker's
        // (`Cited::given`); the part of its "and" the step takes is Lean's
        // path through it.
        let given = match way {
            Way::AsWritten | Way::Forward => cited.given.get(k).cloned().flatten(),
            Way::Backward | Way::AtAPoint => None,
        };
        let as_written = match (&given, &path) {
            (Some(given), Some(path)) => node_along(given, path, &self.writer),
            (given, None) => given.clone(),
            (None, Some(_)) => None,
        }
        .and_then(|part| self.written_tree(&part));
        // Where the two are one statement (`one_statement`), the writer's
        // copy, whose terms carry the types Lean's statement of an item over
        // any ring leaves to Lean, is what the closer compares with the
        // claim.
        let domains = match self.domains_shown(cited) {
            Route::Built(shown) => shown,
            Route::Declined(d) => return Route::Declined(d),
        };
        if let (Some(says), Some(claim)) = (&says, &claim_lean) {
            if let Some(met) = self.held_members(&term, says, claim) {
                return Route::Built(doc::Proof::Term(met));
            }
            if let Some(closed) = self.closed_across(&term, says, claim, &domains) {
                return Route::Built(closed);
            }
            // An item that says something of the whole number an integer
            // power is, for a claim that says it of the natural power.
            let whole = || self.exponents_shown_whole(cited, sentence, node);
            if let Route::Built(met) = self.powers_of_witness(&term, says, claim, whole)
            {
                return Route::Built(doc::Proof::Term(met));
            }
        }
        let alike = match (&as_written, &says) {
            (Some(w), Some(s)) => one_statement(w, s),
            _ => false,
        };
        let says = match (&as_written, says) {
            (Some(w), Some(_)) if alike => Some(w.clone()),
            (_, s) => s,
        };
        // A sentence the writer has no spelling of its own for, met with the
        // claim but for its bound letters and the casts on its leaves, t
        // given as 0 in `x + ((0 : ℤ) : ℝ)` beside `x + 0`: the casts moved.
        if let (None, Some(says), Some(claim)) = (&as_written, &says, &claim_lean) {
            let renamed = forms::bound_renamed;
            let straight = cited
                .meetings
                .get(k)
                .and_then(Option::as_ref)
                .is_some_and(|m| m.renamed_only() || m.as_written());
            if straight
                && counted.is_empty()
                && !agrees
                && super::super::casts::leaf_casts_apart(
                    &renamed(says),
                    &renamed(claim),
                )
            {
                return Route::Built(doc::Proof::By(t::exact_mod_cast(term)));
            }
        }
        let read_as_written = match (&as_written, &says, &claim_lean) {
            (Some(written), Some(said), Some(claim))
                if counted.is_empty()
                    && powered.is_empty()
                    && !cast_powers
                    && bound.is_empty()
                    && !agrees =>
            {
                let claim = StepClaim {
                    printed: claim,
                    stated,
                };
                let meeting = cited.meetings.get(k).and_then(Option::as_ref);
                self.read_in_spelling(Some(cited), meeting, &term, said, written, claim)
            }
            _ => None,
        };
        let conversion = Conversion {
            finite: &finite,
            whole: &powered,
            bound: &bound,
            cast_powers,
            identities: &identities,
            numeral_to_nat,
        };
        // Counts and powers converted end in the casts: what they leave is
        // closed only where the cast table covers it.
        let converts = !counted.is_empty()
            || !powered.is_empty()
            || cast_powers
            || !bound.is_empty();
        if let Some(what) = uncovered.filter(|_| converts) {
            return Route::no(format!(
                "{what}, which no conversion of the citation covers"
            ));
        }
        let closed = match read_as_written {
            _ if !counted.is_empty()
                || !powered.is_empty()
                || cast_powers
                || !bound.is_empty() =>
            {
                forms_converted(&term, &conversion, turned)
            }
            // The item is the claim as it stands, or turned round.
            _ if agrees => doc::Proof::By(Tactic::Exact(match (&says, turned) {
                (Some(says), true) => turned_proof(term, says),
                (None, true) => t::symm(term),
                (_, false) => term,
            })),
            // The item read in the step's spelling and met with the claim
            // (`docs/LEAN.md`, a citation); the recorded identities where
            // they are all that stands apart; the closer's rules where
            // neither holds.
            Some(read) => read,
            None if by_identities => forms_converted(&term, &conversion, turned),
            None => match self.closer(
                node,
                claim_lean
                    .as_ref()
                    .map(|printed| StepClaim { printed, stated }),
                term,
                says.as_ref(),
                HowMet {
                    facing: cited.facings.get(k).copied().flatten(),
                    meeting: cited.meetings.get(k).and_then(Option::as_ref),
                },
                cited_bridge(
                    cited,
                    sentence,
                    &Cites::of(
                        node,
                        says.as_ref(),
                        claim_lean.as_ref(),
                        &self.set_values(),
                    ),
                ),
            ) {
                Route::Built(p) => p,
                Route::Declined(d) => return Route::Declined(d),
            },
        };
        Route::Built(closed)
    }

    /// The claim a definition's sentence is read backwards for: the
    /// definition's left side, which its right side gives by the sentence's
    /// `mpr`, given the witness the checker found.
    pub(super) fn definition_backwards(
        &self,
        asked: Backwards<'_>,
    ) -> Route<super::super::doc::Proof> {
        let Backwards {
            k,
            node,
            cited,
            sentence,
            statement,
            inst,
            claim_lean,
            stated,
        } = asked;
        let witness = match self.witnesses(statement, cited, k) {
            Route::Built(w) => w,
            Route::Declined(d) => return Route::Declined(d),
        };
        // A claim a requires line above already states, "0 ≤ b − c"
        // for "b − c ∈ ℕ₀", is that line: tried first, as it is
        // quick and the others may search long.
        // A natural given as an integer's `toNat`, put back by `▸`,
        // which the goal guides in an `exact`; where the claim is in
        // a wider type than the item, the term stated by a `have`
        // and cast to it.
        let by_to_nat = inst.names("Int.toNat_of_nonneg");
        let mpr = Printed {
            kind: super::super::doc::TermKind::App {
                head: Box::new(Printed {
                    kind: super::super::doc::TermKind::Field {
                        inner: Box::new(t::bracket(inst)),
                        field: "mpr".to_string(),
                    },
                    ty: None,
                }),
                args: vec![super::super::doc::Arg::Explicit(witness)],
                explicit: false,
            },
            ty: None,
        };
        // The definition's left side as Lean states it at the
        // citation's values, where it is the claim up to what Lean
        // takes as the same term: a function applied worked out,
        // `(fun n => x n + C) n` as `x n + C`, a bound letter
        // renamed, a `set` letter read as its value
        // (`forms::alike_once_set`), the `toNat` of a natural number
        // cast up that number (`forms::one_term_once_set`). The
        // reading proves the claim as it stands, which the term's
        // type checks by definitional equality.
        let left = left_side(statement);
        let values = self.set_values();
        let as_claimed = match (&left, claim_lean) {
            (Some(left), Some(claim)) => {
                super::super::doc::forms::one_term_once_set(left, claim, &values)
            }
            _ => false,
        };
        if as_claimed && !by_to_nat {
            return Route::Built(doc::Proof::Term(mpr));
        }
        // The definition's left side at the citation's values, which the
        // backwards reading gives (`Cited::given`), as the step's lines
        // write it, met with the claim as a sentence read forwards is.
        let written = cited
            .given
            .get(k)
            .cloned()
            .flatten()
            .and_then(|left| self.written_tree(&left));
        let read = match (&written, &left, claim_lean) {
            (Some(written), Some(left), Some(claim)) if !by_to_nat => {
                let said = match one_statement(written, left) {
                    true => written,
                    false => left,
                };
                let claim = StepClaim {
                    printed: claim,
                    stated,
                };
                let meeting = cited.meetings.get(k).and_then(Option::as_ref);
                self.read_in_spelling(Some(cited), meeting, &mpr, said, written, claim)
            }
            _ => None,
        };
        if let Some(read) = read {
            return Route::Built(read);
        }
        // The left side met with the claim as a cited line is: a member of
        // `{y ∈ Set.univ | …}` beside one of the page's `{y ∈ ℝ : …}`, which
        // a define names (`Meets::Universe`).
        if let (Some(left), Some(claim), false) = (&left, claim_lean, by_to_nat) {
            if let Some(met) = self.proof_meeting(mpr.clone(), left, claim) {
                return Route::Built(doc::Proof::Term(met.term()));
            }
        }
        // An item over any ring or any set, taken at ℤ or ℕ, states
        // a membership in its general terms, where the claim of an
        // integer states its own fact: the Lean facts the record
        // gives (`cited_bridge`).
        let at = Cites::of(node, left.as_ref(), claim_lean.as_ref(), &values);
        match (cited_bridge(cited, sentence, &at), by_to_nat) {
            (Some(CitedBridge::Rules(rules)), false) => {
                return Route::Built(doc::Proof::By(t::simpa_only(rules, mpr)))
            }
            (Some(CitedBridge::Cast), false) => {
                return Route::Built(doc::Proof::By(t::exact_mod_cast(mpr)))
            }
            _ => {}
        }
        let mut ways = vec![
            t::steps(vec![t::call("assumption", vec![]), t::call("done", vec![])]),
            Tactic::Exact(mpr.clone()),
        ];
        if by_to_nat {
            ways.push(t::on_h(&mpr, vec![t::exact_mod_cast(t::hyp(HELD))]));
        }
        ways_proof(ListReason::DefinitionBackwards, ways)
    }

    /// The proof of the right side of a definition a step folds, the `k`th
    /// sentence the citation concludes: its parts as the checker took them
    /// apart at the citation's values (`Cited::unfolded`), each proved where
    /// the checker found it supplied (`unfolded_proofs`); or the side whole,
    /// by the line the checker read it from (`Cited::firsts`), as Lean has
    /// it in `statement`, the definition at the citation's values, where
    /// the checker recorded the line as stating its "there is" with no
    /// witness shown (`Unfolding::Stated`). Declined where no line says it.
    pub(super) fn witnesses(
        &self,
        statement: &Printed,
        cited: &Cited,
        k: usize,
    ) -> Route<Printed> {
        let lean_body = right_side(statement);
        let whole = || match self.shown_by_line(cited, k, lean_body.as_ref(), &[]) {
            Some(p) => Route::Built(p),
            None => {
                Route::no("a definition's right side no line the checker found says")
            }
        };
        if cited.unfolding(k) == Some(Unfolding::Stated) {
            return whole();
        }
        let (Some(Some(parts)), Some(lean)) = (cited.unfolded.get(k), &lean_body)
        else {
            return whole();
        };
        // What a line said of a witness the page wrote as a fraction that
        // is an integer, put in scope where the witness's facts are proved.
        let mut known = Vec::new();
        match self.unfolded_proof(lean, parts.iter().collect(), &mut known) {
            Some(proof) => Route::Built(proof),
            None => whole(),
        }
    }

    /// The proof of `lean`, Lean's statement of a definition's right side or
    /// of a "there is"'s body at its witness, from `parts`, the checker's
    /// parts of the same (`Cited::unfolded`), taken in order, one to each
    /// statement Lean joins by "and". Where the page asks more parts than
    /// Lean states, a membership of a number system that is a Lean type, x
    /// ∈ ℝ, is one Lean does not state, and is left out. None where the two
    /// do not then take the same number of parts, or a "there is" meets no
    /// "there is" of Lean's.
    pub(super) fn unfolded_proof(
        &self,
        lean: &Printed,
        mut parts: Vec<&Unfolded>,
        known: &mut Vec<Tactic>,
    ) -> Option<Printed> {
        let wanted = lean_conjuncts(lean);
        let size =
            |ps: &[&Unfolded]| ps.iter().map(|p| self.part_conjuncts(p)).sum::<usize>();
        while size(&parts) > wanted {
            let at = parts.iter().position(|p| type_membership(p))?;
            parts.remove(at);
        }
        if size(&parts) != wanted {
            return None;
        }
        let mut parts = parts.into_iter().peekable();
        let proof = self.unfolded_tree(lean, &mut parts, known)?;
        parts.next().is_none().then_some(proof)
    }

    /// How many of Lean's conjuncts a part of a definition's right side
    /// states: one, or of a fact the record writes out as an "and", a walk
    /// of n edges as each of its parts, as many as Lean writes it in.
    fn part_conjuncts(&self, part: &Unfolded) -> usize {
        match part {
            Unfolded::Fact { fact, .. } => self
                .writer
                .formula(fact)
                .built()
                .map_or(1, |f| lean_conjuncts(&f)),
            Unfolded::Witness { .. } => 1,
        }
    }

    /// The proof of `lean`, its statements joined by "and" each proved by the
    /// next of `parts`: a fact from where the checker found it supplied, as
    /// Lean states it; a "there is" by its witness, its guard where Lean
    /// writes one, an integer's of ℕ or ℕ₀ or a member's of a set, and its
    /// body at the witness (`unfolded_proof`), the membership the first of
    /// the body's parts where Lean writes it there.
    pub(super) fn unfolded_tree<'u, I: Iterator<Item = &'u Unfolded>>(
        &self,
        lean: &Printed,
        parts: &mut Peekable<I>,
        known: &mut Vec<Tactic>,
    ) -> Option<Printed> {
        let lean = super::super::doc::forms::beta_reduced(&unparenthesized(lean));
        if let super::super::doc::TermKind::Infix { op, lhs, rhs } = &lean.kind {
            // A part that states this whole "and", a phrase the record
            // writes out, is proved whole.
            let whole = parts.peek().is_some_and(|p| {
                matches!(p, Unfolded::Fact { .. })
                    && self.part_conjuncts(p) == lean_conjuncts(&lean)
            });
            if op.symbol == "∧" && !whole {
                let left = self.unfolded_tree(lhs, parts, known)?;
                let right = self.unfolded_tree(rhs, parts, known)?;
                return Some(joined(vec![left], right));
            }
        }
        match parts.next()? {
            Unfolded::Fact { by, meeting, .. } => {
                self.unfolded_fact(&lean, by, meeting.as_deref(), known)
            }
            Unfolded::Witness {
                value,
                member,
                body,
            } => {
                let Unfolded::Fact { fact, by, .. } = member.as_ref() else {
                    return None;
                };
                let term = self.witness_term(value, fact, known)?;
                let ExistsAt { guard, body: at } = exists_at(Some(&lean), &term);
                let at = at?;
                let mut proofs = vec![term];
                let mut inner: Vec<&Unfolded> = body.iter().collect();
                match guard {
                    Some(guard) => {
                        proofs.push(self.unfolded_fact(&guard, by, None, known)?)
                    }
                    None => inner.insert(0, member),
                }
                let body = self.unfolded_proof(&at, inner, known)?;
                Some(joined(proofs, body))
            }
        }
    }

    /// A "there is"'s witness `value` as Lean writes it, `member` its
    /// membership of the letter's domain: in a number system, at the
    /// letter's type (`witness`), with the tactics that put what a line said
    /// of it in scope added to `known`; in a set, a number at its own type
    /// or a member as the writer writes one. None where `member` is no
    /// membership or Lean does not write the value.
    fn witness_term(
        &self,
        value: &Node,
        member: &Node,
        known: &mut Vec<Tactic>,
    ) -> Option<Printed> {
        let [_, set] = member.children() else {
            return None;
        };
        match super::super::expr::system_of(set) {
            Some(s) => {
                let w = self
                    .witness(value, super::super::expr::letter_type(s))
                    .built()?;
                known.extend(w.known);
                Some(w.term)
            }
            None => match self.writer.carrier(value) {
                Route::Built(at) if self.writer.is_number(value) => {
                    self.writer.number_fixed(value, at).built()
                }
                _ => self.writer.set_term(value).built(),
            },
        }
    }

    /// The proof of a "there is" hypothesis no line states whole, `wanted`
    /// as Lean asks it, at the witnesses the checker supplied it at
    /// (`Supplied::witnesses`), outermost first: each witness, its guard
    /// where Lean writes one from where the record places the witness's
    /// membership, and the body at the witnesses from the line `s.by`
    /// names. `⟨b, h⟩` of "there is u ∈ ℝ with u is an upper bound of S"
    /// from `b is an upper bound of S`; `⟨a, h, trivial⟩` of "there is s ∈
    /// S" from `a ∈ S`, whose body Lean writes `True`.
    pub(super) fn supplied_at_witnesses(
        &self,
        s: &Supplied,
        wanted: &Printed,
    ) -> Route<Printed> {
        let mut known = Vec::new();
        let mut proofs = Vec::new();
        let mut lean = wanted.clone();
        for w in &s.witnesses {
            let Some(term) = self.witness_term(&w.value, &w.said, &mut known) else {
                return Route::no("a witness Lean does not write");
            };
            let ExistsAt { guard, body } = exists_at(Some(&lean), &term);
            let Some(body) = body else {
                return Route::no("more witnesses than Lean's \"there is\" binds");
            };
            proofs.push(term);
            if let Some(guard) = guard {
                match self.unfolded_fact(&guard, &w.member, None, &known) {
                    Some(p) => proofs.push(p),
                    None => {
                        return Route::no(
                            "a witness's membership no line says as Lean asks",
                        )
                    }
                }
            }
            lean = body;
        }
        let body = if bare_term(&lean).is_truth() {
            Printed::constant("trivial", Source::Core, LeanType::Prop)
        } else {
            match self.unfolded_fact(&lean, &s.by, s.meeting.as_ref(), &known) {
                Some(p) => p,
                None => {
                    return Route::no(
                        "a \"there is\"'s body no line says at its witnesses",
                    )
                }
            }
        };
        Route::Built(joined(proofs, body))
    }

    /// The proof of one fact of a definition's right side, `wanted` as Lean
    /// states it at the citation's values: from where the checker found it
    /// supplied, met as the record met the two (`met`): turned at the
    /// places it records, or otherwise as `said_proof` reads a meeting,
    /// the identity elements dropped; after the tactics `known` that put a
    /// witness's facts in scope. None where no line supplies it or the line
    /// says it otherwise than Lean asks.
    pub(super) fn unfolded_fact(
        &self,
        wanted: &Printed,
        by: &SuppliedBy,
        met: Option<&matching::Meeting>,
        known: &[Tactic],
    ) -> Option<Printed> {
        let turned = met.filter(|m| !m.turns.is_empty());
        // Turned first, and then met as any line is.
        let supplied = match turned {
            Some(met) => {
                let ProofSays { proof, says } = self.line_proof(by).built()?;
                let proof = super::terms::turned_at(proof, &says, &met.turns)?;
                let says = forms::turned_statement_at(&says, &met.turns);
                self.said_proof(proof, says, wanted, None)
            }
            None => self.supplied_proof(by, wanted, met),
        };
        match supplied.built() {
            Some(p) => Some(after_known(known, p)),
            None => self.with_known(by, wanted, turned, known),
        }
    }

    /// The proof of `wanted`, a relation of a number a line names, after
    /// the tactics `known` that put its spec in scope as `this`, `(c : ℝ) =
    /// m^2`, from the line `by` names stating the number's term in a wider
    /// type, `p² + q² = 3·m²`: the line at the number, its term put back as
    /// the number by the spec, then cast down, as a cited line is met at
    /// the numbers lines name (`line_at_named`). None where no tactic is
    /// known first or the relation is no equation or order.
    pub(super) fn with_known(
        &self,
        by: &SuppliedBy,
        wanted: &Printed,
        turned: Option<&matching::Meeting>,
        known: &[Tactic],
    ) -> Option<Printed> {
        if known.is_empty()
            || !matches!(relation_symbol(wanted)?, "=" | "<" | "≤" | ">" | "≥")
        {
            return None;
        }
        let ProofSays { proof, says } = self.line_proof(by).built()?;
        let proof = match turned {
            Some(met) => super::terms::turned_at(proof, &says, &met.turns)?,
            None => proof,
        };
        let at = TacticArg::At(vec![super::super::doc::Location::Hypothesis(
            HELD.to_string(),
        )]);
        let mut tactics = known.to_vec();
        tactics.push(t::on_h(
            &proof,
            vec![
                t::call(
                    "rw",
                    vec![TacticArg::Rules(vec![t::backwards(t::hyp("this"))]), at],
                ),
                t::exact_mod_cast(t::hyp(HELD)),
            ],
        ));
        Some(t::by_term(super::super::doc::Proof::By(Tactic::Seq(
            tactics,
        ))))
    }

    /// A witness of a "there is" over `ty`: the value as Lean computes it
    /// there, or, for a value the page writes as a fraction that a line
    /// says is an integer, the integer that line gives, with what it says
    /// of it put in scope where the witness's facts are proved.
    pub(super) fn witness(
        &self,
        value: &Node,
        ty: super::super::templates::Num,
    ) -> Route<Witness> {
        match self.writer.number_fixed(value, ty) {
            Route::Built(p) => Route::Built(Witness {
                term: p,
                known: None,
            }),
            Route::Declined(d) => match self.integer_line(value, ty) {
                Some(line) => Route::Built(Witness {
                    term: line.chosen(ty),
                    known: Some(Tactic::Fact(Printed::applied(
                        "Classical.choose_spec",
                        super::super::doc::Source::Core,
                        vec![line.proof],
                        super::super::doc::LeanType::Prop,
                    ))),
                }),
                None if ty == super::super::templates::Num::Int => {
                    match self.named_witness(value) {
                        Route::Built(w) => Route::Built(w),
                        Route::Declined(_) => Route::Declined(d),
                    }
                }
                None => Route::Declined(d),
            },
        }
    }

    /// A witness in ℤ of a term Lean computes wider, m² of an m a line the
    /// step names puts in ℕ: the whole number the step's lines name
    /// (`whole_witness`), chosen from the proof that there is one, and that
    /// proof's spec put in scope where the witness's facts are proved.
    pub(super) fn named_witness(&self, value: &Node) -> Route<Witness> {
        let NamedWhole { says, proof } = match self.named_whole(value) {
            Route::Built(n) => n,
            Route::Declined(d) => return Route::Declined(d),
        };
        let name = "named_witness".to_string();
        let have = have_bracketed(Tactic::Have {
            name: name.clone(),
            says,
            proof: Box::new(proof),
        });
        let chosen = Printed::applied(
            "Classical.choose",
            super::super::doc::Source::Core,
            vec![t::hyp(&name)],
            LeanType::Num(super::super::templates::Num::Int),
        );
        let spec = Printed::applied(
            "Classical.choose_spec",
            super::super::doc::Source::Core,
            vec![t::hyp(&name)],
            LeanType::Prop,
        );
        let term = t::bracket(t::by_term(doc::Proof::By(Tactic::Seq(vec![
            have.clone(),
            Tactic::Exact(chosen),
        ]))));
        Route::Built(Witness {
            term,
            known: Some(Tactic::Seq(vec![have, Tactic::Fact(spec)])),
        })
    }

    /// `∃ m : ℤ, ↑m = t` of a term `value` Lean computes wider, with its
    /// proof from the whole number the step's lines name (`whole_witness`),
    /// on one line, since it stands inside a term.
    fn named_whole(&self, value: &Node) -> Route<NamedWhole> {
        let Some(i) = self.step_now.get() else {
            return Route::no("a whole number named outside a step");
        };
        let Some(letters) = self.rec.introduced.get(i) else {
            return Route::no("a step the checker's record has no letters for");
        };
        let facts = self.step_facts(i);
        let proof = match self.whole_witness(value, letters, &facts) {
            Route::Built(p) => on_one_line(p),
            Route::Declined(d) => return Route::Declined(d),
        };
        let at = match self.writer.carrier(value) {
            Route::Built(n) => n,
            Route::Declined(d) => return Route::Declined(d),
        };
        let written = match self.writer.number_fixed(value, at) {
            Route::Built(p) => p,
            Route::Declined(d) => return Route::Declined(d),
        };
        let ty = self.writer.num_type(at);
        let letter = super::super::expr::witness_letter(value);
        let says = Printed::of(
            super::super::doc::TermKind::Quantified {
                quant: super::super::doc::Quant::Exists,
                letter: letter.clone(),
                letter_ty: LeanType::Num(super::super::templates::Num::Int),
                guard: None,
                body: Box::new(Printed::infix(
                    Op::EQUALS,
                    Printed::cast(t::hyp(&letter), ty),
                    written,
                    LeanType::Prop,
                )),
                bounded: false,
            },
            LeanType::Prop,
        );
        Route::Built(NamedWhole { says, proof })
    }

    /// The line giving the number `value` is in `ty`, where Lean computes it
    /// wider: one the step names that says so (`integer_line`), or, of an
    /// integer, the whole number the step's lines name
    /// (`named_whole_line`), a^(p − 2) of a line saying p − 2 ∈ ℕ.
    fn said_number(
        &self,
        value: &Node,
        ty: super::super::templates::Num,
    ) -> Option<SaidLine> {
        match self.integer_line(value, ty) {
            Some(line) => Some(line),
            None if ty == super::super::templates::Num::Int => {
                self.named_whole_line(value).built()
            }
            None => None,
        }
    }

    /// The whole number the step's lines name for `value`, as a line that
    /// says it is one (`SaidLine`): the number written out, `a ^ (p -
    /// 2).toNat % p`, so that what a cited item asks of it is proved of it
    /// as written, and its equation with the term, `(show ↑n = t by …)`.
    /// Declined where a named number is a witness, which its have alone
    /// names.
    pub(super) fn named_whole_line(&self, value: &Node) -> Route<SaidLine> {
        let Some(i) = self.step_now.get() else {
            return Route::no("a whole number named outside a step");
        };
        let Some(letters) = self.rec.introduced.get(i) else {
            return Route::no("a step the checker's record has no letters for");
        };
        let facts = self.step_facts(i);
        let whole = match self.whole_written(value, letters, &facts) {
            Route::Built(w) if w.written_out => w,
            Route::Built(_) => {
                return Route::no("a whole number named only by a line's witness")
            }
            Route::Declined(d) => return Route::Declined(d),
        };
        let at = match self.writer.carrier(value) {
            Route::Built(n) => n,
            Route::Declined(d) => return Route::Declined(d),
        };
        let written = match self.writer.number_fixed(value, at) {
            Route::Built(p) => p,
            Route::Declined(d) => return Route::Declined(d),
        };
        let says = Printed::infix(
            Op::EQUALS,
            Printed::cast(whole.number.clone(), self.writer.num_type(at)),
            written,
            LeanType::Prop,
        );
        let proof = on_one_line(haves_then(whole.haves, doc::Proof::Term(whole.equal)));
        Route::Built(SaidLine {
            proof: t::bracket(shown(says, proof)),
            beside: Beside::Nothing,
            value: Some(t::bracket(whole.number)),
        })
    }

    /// Keeps that the step's proof names the number `used.line` gives for
    /// its term (`said_used`): once, however many parts of the claim name
    /// it, since the step's proof says what the number's line says of it
    /// once before its parts.
    pub(super) fn note_said_used(&self, used: SaidUsed) {
        let mut all = self.said_used.borrow_mut();
        let named = all.iter().any(|u| {
            u.value.spelt_alike(&used.value) && u.line.proof == used.line.proof
        });
        if !named {
            all.push(used);
        }
    }

    /// A line the step names saying `value` is an integer, `(N − 1)/2 ∈ ℤ`,
    /// or that it is in a range, with its Lean name and what it says beside
    /// the equation, from where the check found the line
    /// (`HeldByLines::stated_at`); None where no line the step names states
    /// it. Lean states that line as `∃ m : ℤ, (m : ℚ) = …`, so the integer
    /// is the witness it gives.
    pub(super) fn integer_line(
        &self,
        value: &Node,
        ty: super::super::templates::Num,
    ) -> Option<SaidLine> {
        let asked = match ty {
            super::super::templates::Num::Int => rules::System::Z,
            super::super::templates::Num::Rat => rules::System::Q,
            super::super::templates::Num::Real => rules::System::R,
            _ => return None,
        };
        // The check reads a step with the defines it names written out, d of
        // `from D3` as its value 2^(r!), and records what it found so.
        let held = self.held_entry(&self.with_named_defines(value), asked)?;
        let at = held.stated_at?;
        let (MEMBERSHIP, [_, set]) = (at.written.notation(), at.written.children())
        else {
            return None;
        };
        let found = self.line_says(&at).built()?;
        // The line as the check read it, where that is without identity
        // elements (`held_line_read`).
        let found = match &held.shown {
            Shown::Stated { line } => {
                self.held_line_read(line, &found).unwrap_or(found)
            }
            _ => found,
        };
        // The line as Lean stated it where it was written: the number of T
        // the wider term is, `∃ m : T, ↑m = x`, and of ℕ and ℕ₀ with the
        // order beside m, whose witness is an integer too (`member_form`);
        // the guard is read off that statement. A range of a wider term, k ∈
        // {1, …, n} of a real k, is its integer with the range, `∃ m : ℤ, ↑m
        // = k ∧ m ∈ …` (`wide_range_member`).
        let system = super::super::expr::system_of(set);
        let beside = match (system, exists_guarded(&found.says)) {
            (Some(s), Some(guarded)) if super::super::expr::letter_type(s) == ty => {
                match guarded {
                    true => Beside::Order,
                    false => Beside::Nothing,
                }
            }
            (None, _)
                if ty == super::super::templates::Num::Int
                    && wide_range_member(&self.writer, &at.written) =>
            {
                Beside::Range
            }
            _ => return None,
        };
        Some(SaidLine {
            proof: found.proof,
            beside,
            value: None,
        })
    }

    /// The term as the check reads the step being written: each define of
    /// one name the step names put for by its value, d of `let d = 2^(r!)`
    /// as 2^(r!), as its equation line says it.
    pub(super) fn with_named_defines(&self, term: &Node) -> Node {
        let named = self.named_now.borrow();
        let mut out = term.clone();
        for d in &self.thm.defines {
            if !named.as_ref().is_some_and(|n| n.contains(&d.label)) {
                continue;
            }
            for line in self.trees.get(&d.label).into_iter().flatten() {
                if let ([name, value], EQUALITY) =
                    (line.node.children(), line.node.notation())
                {
                    if name.is_name() {
                        out = super::super::expr::put_for(&out, name, value);
                    }
                }
            }
        }
        out
    }

    /// `obtain`: the witnesses of a "there is" an item gives, named as the
    /// claim names them.
    /// The "there is" an `obtain` takes its witnesses from: a line of the
    /// page it names, or a sentence of the item it cites.
    pub(super) fn obtained_from(&self, i: usize) -> Route<Obtained> {
        let step = &self.thm.steps[i];
        if self.rec.cited[i].is_none() && step.just.obtained_from.is_none() {
            // The "there is" where the checker found it among what the line
            // says: a sentence, a part of one, or a "for all" read at the
            // block's letter (`CheckedTheorem::obtained_from`).
            let Some(at) = self.rec.obtained_from.get(&step.just.line) else {
                return Route::no("an obtain from no line that says \"there is\"");
            };
            return self.line_says(at).map(|ProofSays { proof: term, says }| {
                Obtained {
                    term,
                    says: at.written.clone(),
                    binding: Binding::new(),
                    lean: Some(says),
                }
            });
        }
        let reason = Reason {
            just: &step.just,
            cited: self.rec.cited[i].as_ref(),
        };
        let (item, cited) = match self.cited_item(reason) {
            Route::Built(x) => x,
            Route::Declined(d) => return Route::Declined(d),
        };
        let Some(at) = cited.obtained else {
            return Route::no("an obtain that takes no sentence of its item");
        };
        let Some(sentence) = item.sentences.get(at) else {
            return Route::no("an obtain of a sentence the item does not have in Lean");
        };
        let binding = cited.binding_with_written();
        let (inst, statement) =
            match self.instance_of(sentence, &binding, None, cited, &[]) {
                Route::Built(i) => (i.term, i.statement),
                Route::Declined(d) => return Route::Declined(d),
            };
        // A definition's right side is the "there is"; a theorem's sentence
        // is one.
        let iff = sentence.says.notation() == BICONDITIONAL;
        let says = match (iff, sentence.says.children()) {
            (true, [_, right]) => right.clone(),
            _ => sentence.says.clone(),
        };
        // At the citation's values, a property given applied where the
        // sentence applies it: P(d) of set-builder is "there are m, n with
        // d = a·m + b·n". The item's other letters stay as Lean's statement
        // of it has them.
        let properties: Binding = binding
            .iter()
            .filter(|(_, value)| value.notation() == PROPERTY_OF)
            .map(|(letter, value)| (*letter, value.clone()))
            .collect();
        let says = filled(&says, &properties, self.sources.ctx);
        // A definition read forwards from the line that says its left side.
        let term = match iff {
            // An obtain takes one reading, the group's "there is".
            true => match self.premise(cited, 0, &statement) {
                Some(p) => forwards_of(inst, p),
                None => {
                    return Route::no("a premise of a cited definition no line says")
                }
            },
            false => inst,
        };
        // The "there is" as Lean states it: the sentence, or the side of a
        // definition the forward reading reaches.
        let lean = match iff {
            true => consequent(&statement),
            false => Some(statement),
        };
        Route::Built(Obtained {
            term,
            says,
            binding,
            lean,
        })
    }
}

/// Each identity law of `lemmas` with an element to drop in `compared` or
/// `claim` as Lean writes them, their functions applied
/// (`forms::beta_reduced`): `simp only` with a law that drops nothing in
/// either makes no progress, which Lean refuses.
fn rewrites_standing(
    lemmas: Vec<&'static str>,
    compared: &Printed,
    claim: &Printed,
) -> Vec<&'static str> {
    let forms = [forms::beta_reduced(compared), forms::beta_reduced(claim)];
    lemmas
        .into_iter()
        .filter(|lemma| {
            forms.iter().any(|form| {
                forms::with_identities_dropped(form, &[lemma]).text() != form.text()
            })
        })
        .collect()
}

/// Of a "there is" as Lean states it, `∃ m : ℤ, 0 ≤ m ∧ …` or `∃ m : ℤ, …`,
/// whether it states a guard beside its letter; None of any other
/// statement.
fn exists_guarded(says: &Printed) -> Option<bool> {
    match &says.kind {
        TermKind::Paren(inner) => exists_guarded(inner),
        TermKind::Quantified {
            quant: super::super::doc::Quant::Exists,
            guard,
            ..
        } => Some(guard.is_some()),
        _ => None,
    }
}

/// The integer t of `((t.toNat : ℕ) : ℕ∞)`, a whole number the page says
/// is one, cast up to ℕ∞; None for any other term.
fn whole_in_extended(term: &Printed) -> Option<Printed> {
    let TermKind::Cast {
        inner,
        to: LeanType::ENat,
    } = &unparenthesized(term).kind
    else {
        return None;
    };
    let mut at = &**inner;
    while let TermKind::Cast { inner, .. } | TermKind::Paren(inner) = &at.kind {
        at = inner;
    }
    match &at.kind {
        TermKind::ToNat(t) => Some((**t).clone()),
        _ => None,
    }
}

/// `fun t : ℤ => ((t.toNat : ℕ) : ℕ∞)`: an integer as the whole number it
/// is, in ℕ∞ (`whole_in_extended`).
fn whole_cast_up() -> Printed {
    let t = Printed::letter("t", LeanType::Num(Num::Int));
    let to_nat = Printed::of(TermKind::ToNat(Box::new(t)), LeanType::Num(Num::Nat));
    lambda(
        "t",
        LeanType::Num(Num::Int),
        Printed::cast(
            Printed::cast(to_nat, LeanType::Num(Num::Nat)),
            LeanType::ENat,
        ),
    )
}
