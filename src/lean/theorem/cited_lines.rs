//! Proof methods: lines cited and met with a claim.

use crate::lean::names::HELD;
use std::collections::{BTreeMap, BTreeSet};

use super::super::doc::forms::Meets;
use super::super::doc::CountForm::{Extended, Natural};
use super::super::doc::{
    forms, BoundForm, CountForm, LeanType, PrefixMark, Quant, Source, TermKind,
};
use super::super::templates::Num;
use super::super::{doc, tactics as t};
use super::*;
use crate::checker::record::{
    AppliedDomain, BodyPart, ChainTerms, DomainSaid, First, Instantiated, ObtainedPart,
    OrSide, Restated, SuppliedPart,
};
use crate::citing::{claimed_member, filled, Implication, ReadAtMember};
use crate::formula::node::Sort;
use crate::formula::page;
use crate::matching::{Binding, Meeting, Tree};
use crate::methods::membership::Shown;
use crate::notations::{
    DISJUNCTION, EQUALS, FOR_ALL, FUNCTIONS_FROM, INTEGER_RANGE, MAP, MEMBERSHIP,
    SET_BUILDER, THERE_IS, THERE_IS_SOME,
};
use crate::rules;
use crate::rules::RANGE_BOUNDS;

/// The proof of `∃ m : ℤ, 0 < m ∧ (m : ℝ) = ↑(Classical.choose h)` from
/// `term`, which says `0 < Classical.choose h`: the number, what is said of
/// it, and its equation. None of a statement of no one named number.
/// Only where the item's order is the one the claim asks; and where what it
/// is said of is a term of that number, `|Classical.choose h|`, only where
/// the table moves every cast of it, which its equation then is.
fn named_member(says: &Printed, claim: &Printed, term: &Printed) -> Option<Printed> {
    let TermKind::Infix { op, rhs, .. } = &bare_term(says).kind else {
        return None;
    };
    let asked = match &bare_term(claim).kind {
        TermKind::Quantified { guard: Some(g), .. } => (**g).clone(),
        TermKind::Quantified { body, .. } => and_sides(body)?.left,
        _ => return None,
    };
    let TermKind::Infix { op: asked, .. } = &bare_term(&asked).kind else {
        return None;
    };
    let [_] = chosen_witnesses(rhs).as_slice() else {
        return None;
    };
    if op != asked || !matches!(op.symbol, "<" | "≤") {
        return None;
    }
    let same = Printed::constant(
        "rfl",
        super::super::doc::Source::Core,
        super::super::doc::LeanType::Prop,
    );
    let alone = matches!(&bare_term(rhs).kind, TermKind::App { head, .. }
        if matches!(&head.kind, TermKind::Const(c) if c.name == "Classical.choose"));
    let up = Printed::cast(
        (**rhs).clone(),
        LeanType::Num(super::super::templates::Num::Real),
    );
    let rfl = match alone {
        true => same,
        false if super::super::casts::norm_cast_moves_all(&up) => {
            t::by_term(super::super::doc::Proof::By(t::exact_mod_cast(same)))
        }
        false => return None,
    };
    Some(super::super::expr::anonymous(vec![
        (**rhs).clone(),
        term.clone(),
        rfl,
    ]))
}

/// One sentence of a line, and the part of an "and" it gives.
struct SentenceAsked {
    /// The part, as Lean asks it.
    asked: Printed,
    /// The sentence. None where Lean's types say it and no line does.
    said: Option<super::super::algebra::Cited>,
    /// How the two meet, where equations in the sentence are turned.
    met: Option<Meeting>,
}

/// The proof of `wanted`, an "and", from those of its parts in order, as
/// Lean nests it: `⟨⟨a, b⟩, c⟩` of (A ∧ B) ∧ C. None where too few are left.
pub(super) fn proofs_nested(
    wanted: &Printed,
    proofs: &mut impl Iterator<Item = Printed>,
) -> Option<Printed> {
    match and_sides(wanted) {
        Some(AndSides { left, right }) => {
            let left = proofs_nested(&left, proofs)?;
            let right = proofs_nested(&right, proofs)?;
            Some(joined(vec![left], right))
        }
        None => proofs.next(),
    }
}

impl<'a> Proof<'a> {
    /// A claim "for all j ∈ S" proved by a header function's equation at
    /// the member, `intro j h_j; simp only [hD1 j h]`, worked out after as
    /// the checker met the sides (`define_links`). `h` puts the member in
    /// the function's domain as the record says (`domains_read`): a line,
    /// or the member's own fact, which is the domain's fact itself where S
    /// is the domain, and the range's lower bound where S is a range inside
    /// it, `1 ≤ j` being `0 < j` in ℤ.
    pub(super) fn for_all_by_header(
        &self,
        hyp: &str,
        node: &Node,
        line: usize,
    ) -> Route<super::super::doc::Proof> {
        let (Some(said), Some(met)) = (
            self.rec
                .domains_read
                .get(&line)
                .and_then(|applied| applied.first()),
            self.rec.define_links.get(&line),
        ) else {
            return Route::no("a claim \"for all\" with no domain or meeting recorded");
        };
        let Some(ReadAtMember { member, .. }) =
            claimed_member(node, self.writer.grammar)
        else {
            return Route::no("a claim \"for all\" over no set");
        };
        let (intros, body, writer) = self.peel(node);
        let ([letter, h], false) = (intros.as_slice(), body.notation() == FOR_ALL)
        else {
            return Route::no("a claim \"for all\" of more than one letter");
        };
        // The member's own fact, where it is what the equation asks.
        let asked = self.header_guard(hyp).map(|g| g.at(letter).untyped());
        let stated = writer.formula(&member).built().map(|m| m.untyped());
        let member_fact = match asked.is_some() && asked == stated {
            true => Route::Built(t::hyp(h)),
            false => member_fact(&member, h, &writer),
        };
        let member_fact = match member_fact {
            Route::Built(p) => p,
            Route::Declined(d) => return Route::Declined(d),
        };
        let domain = match self.domain_proof(said, Some(member_fact)) {
            Route::Built(p) => p,
            Route::Declined(d) => return Route::Declined(d),
        };
        let equation = hyp_applied(hyp, vec![t::hyp(letter), domain]);
        let alone = met.as_ref().is_some_and(Meeting::renamed_or_read_out);
        Route::Built(super::super::doc::Proof::By(Tactic::Seq(vec![
            Tactic::Intro(intros.clone()),
            simp_unfolded(vec![t::forwards(equation)], alone, false),
        ])))
    }

    /// The proof of a claim the checker found a line states
    /// (`CheckedTheorem::restated`): the line, its sentence or part, read at
    /// a block's letter where the line says it for all, or what it implies
    /// (`line_says`), met with the claim as Lean states it (`proof_meeting`).
    /// None where the record has no place, or Lean states the two apart.
    pub(super) fn restated_proof(
        &self,
        just: &Justification,
        k: usize,
        node: &Node,
    ) -> Option<super::super::doc::Proof> {
        let line = just.line;
        // A line that states it, alone or under the claim's "for all"; Lean
        // proves a narrowed "for all" or what lines give together its own
        // way. Of a step of several sentences, the one that is sentence `k`.
        let restated = match self.rec.restated.get(&line) {
            Some(restated) => restated,
            None => self.rec.restated_sentences.get(&line)?.get(k)?.as_ref()?,
        };
        let (at, meeting) = match restated {
            Restated::Stated { at, meeting }
            | Restated::UnderClaim { at, meeting, .. } => (at, meeting.as_ref()),
            Restated::Narrowed { .. } | Restated::Lines(_) => return None,
        };
        let ProofSays { proof, says } = self.line_says(at).built()?;
        let claim = self.claim_as_stated(line, node)?;
        let by_defines = meeting
            .and_then(|met| self.restated_by_defines(just, met, &proof, &says, &claim));
        if by_defines.is_some() {
            return by_defines;
        }
        if !super::super::doc::forms::relation_types_agree(&says, &claim) {
            return None;
        }
        if let Some(read) = meeting.and_then(|met| self.restated_by_map(met, &proof)) {
            return Some(read);
        }
        // The line met otherwise than as written, as the record says:
        // turned, identities dropped (`Restated::Stated`, `met_proof`), the
        // line the second tree.
        let proved = match meeting {
            Some(met) => self.met_proof(proof, &says, &claim, met, Tree::Second),
            None => self.proof_meeting(proof, &says, &claim),
        };
        proved.map(|p| super::super::doc::Proof::By(p.closer()))
    }

    /// A line restated with the names a define gives written out, `W ≥ 0`
    /// from `Σ|a(k)| ≥ 0` of W = Σ|a(k)|: each name's equation put in the line
    /// and the claim alike, the casts pushed in, then the equations Lean
    /// states in a wider type than the name's, `(G : ℝ) = g 0`, which meet
    /// the name only cast up, with the identity elements the record drops.
    /// None where the restating writes out no such name, or where Lean sees
    /// the two as one through its `set` letters.
    fn restated_by_defines(
        &self,
        just: &Justification,
        met: &Meeting,
        proof: &Printed,
        says: &Printed,
        claim: &Printed,
    ) -> Option<super::super::doc::Proof> {
        let read: BTreeSet<&str> =
            met.read_outs().map(|r| r.unfold.name.as_str()).collect();
        let defines: Vec<CitedDefine> = self
            .cited_defines(&just.refs)
            .into_iter()
            .filter(|d| read.contains(&*d.name.text()))
            .collect();
        // The line as the claim faces, where the record met them turned.
        let facing = match met.turned {
            true => forms::turned_statement(says),
            false => says.clone(),
        };
        if defines.is_empty()
            || forms::one_term_once_set(&facing, claim, &self.set_values())
        {
            return None;
        }
        let read_line =
            match met.turned && matches!(relation_symbol(says), Some("=" | "≠")) {
                true => t::symm(t::hyp(HELD)),
                false => t::hyp(HELD),
            };
        let (wider, own): (Vec<&CitedDefine>, Vec<&CitedDefine>) = defines
            .iter()
            .partition(|d| value_wider(d, &self.writer).is_some());
        let equations = |of: Vec<&CitedDefine>| -> Vec<super::super::doc::Rule> {
            of.into_iter()
                .map(|d| t::forwards(t::hyp(&d.proof)))
                .collect()
        };
        let laws: Option<BTreeSet<&'static str>> =
            met.identities().map(super::terms::identity_lemma).collect();
        let after = equations(wider)
            .into_iter()
            .chain(laws?.into_iter().map(|l| t::forwards(t::lemma(l))))
            .collect();
        let written = |rules: Vec<super::super::doc::Rule>| {
            (!rules.is_empty())
                .then(|| t::simp_only(false, None, rules, Some(t::at_h(true))))
        };
        let steps = written(equations(own))
            .into_iter()
            .chain([t::push_cast(Some(t::at_h(true)))])
            .chain(written(after))
            .chain([match forms::relation_types_agree(says, claim) {
                true => Tactic::Exact(read_line),
                false => t::exact_mod_cast(read_line),
            }])
            .collect();
        Some(doc::Proof::By(t::on_h(proof, steps)))
    }

    /// A line restated with a function the header lets read out as its map
    /// (`Meeting::read_outs`), S of `lim(n → ∞) S(n) = K` where the claim
    /// writes S's sums: `proof`, the line, and the claim both rewritten by
    /// the function's equation, `have hyp := hH3; simp +contextual (disch :=
    /// omega) only [hD1] at hyp ⊢; exact hyp`, each argument in the function's
    /// domain by the bounds it is under there. None where the two meet with
    /// no such function read out.
    fn restated_by_map(
        &self,
        met: &Meeting,
        proof: &Printed,
    ) -> Option<super::super::doc::Proof> {
        let read: Vec<&str> = met
            .read_outs()
            .filter(|r| r.unfold.read.notation() == MAP)
            .map(|r| r.unfold.name.as_str())
            .collect();
        let rules: Vec<super::super::doc::Rule> = self
            .thm
            .defines
            .iter()
            .filter(|d| match corpus::define_parts(&d.text) {
                Route::Built(DefineParts::One(one)) => read.contains(&&*one.name),
                _ => false,
            })
            .filter_map(|d| self.header_function_named(&d.label))
            .map(|hyp| t::forwards(t::hyp(&hyp)))
            .collect();
        if rules.is_empty() {
            return None;
        }
        Some(doc::Proof::By(t::on_h(
            proof,
            vec![
                t::simp_only(
                    true,
                    Some(t::call("omega", vec![])),
                    rules,
                    Some(t::at_h(true)),
                ),
                Tactic::Exact(t::hyp(HELD)),
            ],
        )))
    }

    /// The line the checker found states a claim (`restated`), where it met
    /// the two as written and Lean states the two alike, a term it does not
    /// compute as a whole number given its witness in both. None of any other
    /// claim, or of one with no such term, which is restated as any is.
    pub(super) fn restated_whole(
        &self,
        line: usize,
        k: usize,
        node: &Node,
    ) -> Option<doc::Proof> {
        let restated = match self.rec.restated.get(&line) {
            Some(restated) => restated,
            None => self.rec.restated_sentences.get(&line)?.get(k)?.as_ref()?,
        };
        let Restated::Stated { at, meeting } = restated else {
            return None;
        };
        // A whole number in a slot of its own, in a part of an "or" or an
        // "and", or said to be one, |A| ∈ ℕ₀.
        let wide = !self.leaf_wides(node).is_empty()
            || !self.wide_in_parts(node).is_empty()
            || self.wide_member(node).is_some();
        if !wide || !meeting.as_ref().is_none_or(Meeting::as_written) {
            return None;
        }
        let ProofSays { proof, says } = self.line_says(at).built()?;
        let claim = self.writer.formula(node).built()?;
        (says.untyped() == claim.untyped())
            .then_some(doc::Proof::By(Tactic::Exact(proof)))
    }

    /// The proof of `wrapped`, a requires fact under the claim's "for all",
    /// from the part of a line's own "for all" body the record found it to
    /// be (`restated_under_claim`): the line at each member, that part taken,
    /// `intro x; exact (s4 x).1`.
    pub(super) fn body_part_proof(
        &self,
        line: usize,
        wrapped: &Node,
        part: BodyPart,
    ) -> Route<super::super::doc::Proof> {
        let Some(Restated::UnderClaim { at, .. }) = self.rec.restated.get(&line) else {
            return Route::no("a requires line under the claim no line was found for");
        };
        let found = match self.line_part(at) {
            Route::Built(f) => f,
            Route::Declined(d) => return Route::Declined(d),
        };
        let (intros, _, _) = self.peel(wrapped);
        let applied = Printed {
            kind: super::super::doc::TermKind::App {
                head: Box::new(found.proof),
                args: intros
                    .iter()
                    .map(|i| {
                        super::super::doc::Arg::Explicit(super::super::tactics::hyp(i))
                    })
                    .collect(),
                explicit: false,
            },
            ty: None,
        };
        let taken = fields(
            super::super::tactics::bracket(applied),
            &projection_path(part.part, part.of),
        );
        Route::Built(after_intros(
            &intros,
            super::super::doc::Proof::By(Tactic::Exact(taken)),
        ))
    }

    /// The proof that a define's argument is in its domain, as the record
    /// says (`AppliedDomain::said`): the line's sentence or part that says
    /// it, or what one implies (`line_says`); of a claim said of every member, the member's own fact, `member`,
    /// where the claim's step has one; or, of the one membership rule's walk
    /// over the page's letters alone, `0 ≤ e` in ℕ₀ (`nonneg_by`) and `0 <
    /// e` in ℕ (`positive_by`).
    pub(super) fn domain_proof(
        &self,
        applied: &AppliedDomain,
        member: Option<Printed>,
    ) -> Route<Printed> {
        match (&applied.said, member) {
            (DomainSaid::Line { at, .. } | DomainSaid::Introduced(at), _)
                if at.implied.is_none() =>
            {
                self.line_part(at).map(|found| found.proof)
            }
            (DomainSaid::Line { at, .. } | DomainSaid::Introduced(at), _) => {
                self.line_says(at).map(|found| found.proof)
            }
            (DomainSaid::TakenFrom(_), _) => {
                Route::no("a domain with points taken out, which a line says")
            }
            (DomainSaid::Member { .. } | DomainSaid::SumRange { .. }, Some(fact)) => {
                Route::Built(fact)
            }
            (DomainSaid::Member { .. }, None) => {
                Route::no("a domain the claim's member says, of a claim not peeled")
            }
            (DomainSaid::SumRange { .. }, None) => {
                Route::no("a domain a sum's range gives, outside the sum")
            }
            (
                DomainSaid::Shown {
                    system,
                    shown: Shown::Walked { reason, taken },
                },
                _,
            ) if taken.is_empty() => {
                let proof = match system {
                    rules::System::N0 => self.nonneg_by(&applied.arg, reason, &[]),
                    rules::System::N => self.positive_by(&applied.arg, reason, &[]),
                    _ => None,
                };
                match proof {
                    Some(p) => Route::Built(p),
                    None => {
                        Route::no("a domain the membership rule gives, of no bound")
                    }
                }
            }
            (DomainSaid::Shown { .. }, _) => Route::no(
                "a domain the membership rule gives, which no citation records",
            ),
            (DomainSaid::Supplied(_), _) => {
                Route::no("a domain supplied as a citation's hypothesis")
            }
            (DomainSaid::ShownReadOut { .. }, _) => Route::no(
                "a domain the membership rule gives of the argument written out",
            ),
            // Asked of a map alone, which Lean applies with no such fact.
            (DomainSaid::Between { .. } | DomainSaid::Valued { .. }, _) => {
                Route::no("a map's domain, which Lean does not ask")
            }
        }
    }

    /// The sentence or part of a line `at` names, as the page writes it, with
    /// the term that proves it; of an implied fact, what implies it.
    pub(super) fn line_part(
        &self,
        at: &FirstAt,
    ) -> Route<super::super::algebra::Cited> {
        let line = &at.line;
        let Some(sentences) = self.trees.get(line) else {
            return Route::no(format!("line {line}, which no name in Lean holds"));
        };
        let own = self.written_sentences(line);
        let found = match (at.sentence, sentences.as_slice()) {
            (None, [one]) => Some(one.cited()),
            // The sentences together, which Lean names apart: `⟨s2_4a,
            // s2_4b⟩`, saying the "and" of what each says.
            (None, many) => {
                let parts: Vec<super::super::algebra::Cited> =
                    many.iter().map(LineSentence::cited).collect();
                let mut says = Vec::new();
                for part in &parts {
                    match self.line_statement(part) {
                        Route::Built(s) => says.push(s),
                        Route::Declined(d) => return Route::Declined(d),
                    }
                }
                let Some(node) = page::conjoined(
                    self.writer.grammar,
                    parts.iter().map(|p| p.node.clone()).collect(),
                ) else {
                    return Route::no(format!(
                        "the sentences of line {line}, which join by no \"and\""
                    ));
                };
                let said = says.into_iter().rev().reduce(|right, left| Printed {
                    kind: super::super::doc::TermKind::Infix {
                        op: super::super::doc::Op::AND,
                        lhs: Box::new(left),
                        rhs: Box::new(right),
                    },
                    ty: Some(super::super::doc::LeanType::Prop),
                });
                Some(super::super::algebra::Cited {
                    node,
                    proof: super::super::expr::anonymous(
                        parts.into_iter().map(|p| p.proof).collect(),
                    ),
                    says: said,
                })
            }
            (Some(k), _) if k < own => sentences
                .iter()
                .find(|s| s.at == k)
                .map(LineSentence::cited),
            (Some(k), _) => {
                let letters: BTreeSet<String> =
                    at.written.names().into_iter().collect();
                sentences
                    .iter()
                    .filter_map(|s| self.at_recorded_letter(&s.cited(), &letters))
                    .nth(k - own)
            }
        };
        let Some(found) = found else {
            return Route::no(format!(
                "sentence {:?} of line {line}, which Lean has no line for",
                at.sentence
            ));
        };
        // The equation between two terms of the chain the sentence is
        // (`FirstAt::pair`): the links between them joined, `Eq.trans`.
        if let Some(pair) = at.pair {
            return self.chain_pair(&found, pair, &at.written);
        }
        // A part of a chain is its link from that term to the next, `|MA| =
        // |MC|` of `|MA| = |MC| = |MB|`.
        if let Some(j) = at.part {
            if page::chain_links(self.writer.grammar, &found.node).is_some() {
                let link = ChainTerms { from: j, to: j + 1 };
                return self.chain_pair(&found, link, &at.written);
            }
        }
        // A part that is a "for all", read at the letter the check read it at.
        if let (true, Some(j)) = (at.at_letter, at.part) {
            let names: BTreeSet<String> =
                at.line_writes().names().into_iter().collect();
            let read = super::terms::recorded_part_path(&found.node, j, &self.writer)
                .and_then(|path| {
                    let part = super::super::algebra::Cited {
                        node: node_along(&found.node, &path, &self.writer)?,
                        proof: fields(found.proof.clone(), &path),
                        says: found.says.as_ref().and_then(|s| along(s, &path)),
                    };
                    self.at_recorded_letter(&part, &names)
                });
            return match read {
                Some(read) => Route::Built(read),
                None => Route::no(format!(
                    "part {j} of line {line}, read at no letter Lean has"
                )),
            };
        }
        match at.part {
            None => Route::Built(found),
            // The part as the page writes it (`FirstAt::written`), found in
            // the line's "and"s with Lean's statement taken apart alike: a
            // phrase the tree holds written out is the one part the checker
            // counts it as, `d is a common divisor of a and b` of H4.
            Some(j) => match part_written(
                &found.node,
                found.proof,
                found.says,
                at.line_writes(),
                &self.writer,
            ) {
                Some(part) => Route::Built(part),
                None => Route::no(format!(
                    "part {j} of what line {line} says, which Lean does not join by \"and\""
                )),
            },
        }
    }

    /// The equation between the terms at `pair` of the chain `chain` says,
    /// `written` as the page writes it, x = w of x = y = z = w: the links
    /// between the two, each the projection the writer joins it as (`a = b
    /// ∧ b = c`, the first by `.1`, the last by `.2`), joined by `Eq.trans`.
    pub(super) fn chain_pair(
        &self,
        chain: &super::super::algebra::Cited,
        pair: ChainTerms,
        written: &Node,
    ) -> Route<super::super::algebra::Cited> {
        let Some(links) = page::chain_links(self.writer.grammar, &chain.node) else {
            return Route::no("a pair of a chain from a sentence that is no chain");
        };
        if pair.from >= pair.to || pair.to > links.len() {
            return Route::no("a pair of a chain's terms the chain does not have");
        }
        let last = links.len() - 1;
        let link = |k: usize| {
            let mut path = vec!["2"; k];
            if k < last {
                path.push("1");
            }
            super::headers::fields(chain.proof.clone(), &path)
        };
        let mut proof = link(pair.from);
        for k in pair.from + 1..pair.to {
            proof = Printed::applied(
                "Eq.trans",
                super::super::doc::Source::Core,
                vec![super::super::tactics::bracket(proof), link(k)],
                super::super::doc::LeanType::Prop,
            );
        }
        let says = match self.writer.formula(written) {
            Route::Built(s) => s,
            Route::Declined(d) => return Route::Declined(d),
        };
        Route::Built(super::super::algebra::Cited {
            node: written.clone(),
            proof,
            says: Some(says),
        })
    }

    /// Whether Lean writes the membership `node` as a bound, `0 < x` or
    /// `0 ≤ x`.
    pub(super) fn written_as_bound(&self, node: &Node) -> bool {
        written_as_bound(node, &self.writer)
    }
}

/// The fact of a claim's member `member`, j ∈ S, introduced as `h`, as a
/// fact of the define's domain: `h` itself where S is the domain, the
/// range's lower bound where S is a range inside it, `1 ≤ j` being `0 < j`
/// in ℤ.
pub(super) fn member_fact(member: &Node, h: &str, writer: &Writer) -> Route<Printed> {
    if member.children().get(1).map(Node::notation) != Some(INTEGER_RANGE) {
        return Route::Built(t::hyp(h));
    }
    let says = match writer.formula(member) {
        Route::Built(s) => s,
        Route::Declined(d) => return Route::Declined(d),
    };
    match range_bounds(&says, &t::hyp(h)).into_iter().next() {
        Some(ProofSays { proof, .. }) => Route::Built(proof),
        None => Route::no("a range member Lean writes otherwise"),
    }
}

/// Whether `writer` writes the membership `node` as a bound, `0 < x` or `0
/// ≤ x`.
pub(super) fn written_as_bound(node: &Node, writer: &Writer) -> bool {
    match writer.formula(node) {
        Route::Built(says) => matches!(
            &says.kind,
            super::super::doc::TermKind::Infix { op, .. } if op.symbol == "<" || op.symbol == "≤"
        ),
        Route::Declined(_) => false,
    }
}

impl<'a> Proof<'a> {
    /// The proof of what `found`, a sentence or part of a line, implies by
    /// `rule` (`FirstAt::implied`), from how Lean writes `found`: a range
    /// membership is `x ∈ Finset.Icc a b`, whose bounds `Finset.mem_Icc`
    /// gives; a membership of ℕ or ℕ₀ is the bound `0 < x` or `0 ≤ x`
    /// itself, which is also `x ≥ 1` in ℤ. `target` is what it implies as
    /// Lean writes it.
    pub(super) fn implied_proof(
        &self,
        found: &super::super::algebra::Cited,
        rule: Implication,
        target: &Printed,
    ) -> Route<Printed> {
        match rule {
            // A membership of a wider number system: of one Lean's type
            // already holds, `True`; of ℕ₀ from ℕ, `le_of_lt` of the bound
            // `0 < x`, which Lean writes `0 ≤ x`.
            Implication::WiderSystem if target.is_truth() => Route::Built(Printed::constant(
                "True.intro",
                super::super::doc::Source::Core,
                super::super::doc::LeanType::Prop,
            )),
            Implication::WiderSystem => {
                let at_most = matches!(
                    &target.kind,
                    super::super::doc::TermKind::Infix { op, .. } if op.symbol == "≤"
                );
                let positive = matches!(
                    membership_of_whole(&found.node),
                    Some((_, rules::System::N))
                );
                match (at_most, positive && self.written_as_bound(&found.node)) {
                    (true, true) => Route::Built(nonneg_of(
                        rules::System::N,
                        found.proof.clone(),
                    )),
                    _ => Route::no(format!(
                        "a membership of a wider system, {}, which Lean writes otherwise",
                        target.text()
                    )),
                }
            }
            // A system a range puts its member in: one Lean's type holds,
            // `True`; ℕ₀ or ℕ, the bound Lean writes it as, `0 ≤ k` or `0 <
            // k`, from the range's lower bound by the lemma
            // `rules::RANGE_WITHIN` names for that bound.
            Implication::RangeSystem { .. } if target.is_truth() => {
                Route::Built(Printed::constant(
                    "True.intro",
                    super::super::doc::Source::Core,
                    super::super::doc::LeanType::Prop,
                ))
            }
            Implication::RangeSystem { lemma } => {
                let system = match &target.kind {
                    super::super::doc::TermKind::Infix { op, .. } if op.symbol == "≤" => {
                        Some(rules::System::N0)
                    }
                    super::super::doc::TermKind::Infix { op, .. } if op.symbol == "<" => {
                        Some(rules::System::N)
                    }
                    _ => None,
                };
                let row = system.and_then(|s| {
                    rules::RANGE_WITHIN
                        .iter()
                        .find(|r| rules::System::of_label(r.system) == Some(s))
                });
                match row.and_then(|r| r.lean) {
                    Some(lean) => Route::Built(range_bound(
                        lean,
                        "Finset.mem_Icc",
                        found.proof.clone(),
                    )),
                    None => Route::no(format!(
                        "the system {lemma} puts a range's member in, which Lean writes otherwise"
                    )),
                }
            }
            Implication::RangeBound { lemma } => {
                let says = match self.line_statement(found) {
                    Route::Built(s) => s,
                    Route::Declined(d) => return Route::Declined(d),
                };
                let side = RANGE_BOUNDS
                    .iter()
                    .position(|(_, l)| *l == lemma);
                // A term of a wider type in the range, `∃ m : ℤ, (m : ℝ) = s
                // ∧ m ∈ Finset.Icc 1 9`: the number taken out, put in for the
                // term, and the bound the number's own, cast up.
                if let (Some(k), Some(range)) = (side, witness_range(&says)) {
                    let bound = range_bounds(range, &t::hyp("hw")).into_iter().nth(k);
                    if let Some(ProofSays { proof: bound, .. }) = bound {
                        let steps = vec![
                            Tactic::Obtain {
                                names: ["w", "ew", "hw"].map(String::from).to_vec(),
                                says: None,
                                from: found.proof.clone(),
                            },
                            t::call(
                                "rw",
                                vec![TacticArg::Rules(vec![t::backwards(t::hyp("ew"))])],
                            ),
                            t::exact_mod_cast(bound),
                        ];
                        return Route::Built(t::bracket(shown(
                            target.clone(),
                            super::super::doc::Proof::By(Tactic::Seq(steps)),
                        )));
                    }
                }
                match side.and_then(|k| range_bounds(&says, &found.proof).into_iter().nth(k)) {
                    Some(ProofSays { proof, .. }) => Route::Built(proof),
                    None => Route::no(format!(
                        "the bound {lemma} of {}, which Lean does not write as a range",
                        says.text()
                    )),
                }
            }
            // Lean writes a letter's membership as its bound, and a term's
            // as a whole number equal to it, `∃ m₀, 0 < m₀ ∧ ↑m₀ = 3 ^ m`.
            // A term's membership Lean writes as a whole number equal to it,
            // `∃ m₀ : ℤ, 0 < m₀ ∧ (m₀ : ℚ) = 3 ^ m`: the number taken out,
            // put in for the term, and the bound taken from the number's own,
            // `by obtain ⟨w, hw, ew⟩ := s6; rw [← ew]; exact_mod_cast hw`
            // (in ℤ, `0 < w` is `0 + 1 ≤ w`, so it gives `1 ≤ w` too).
            Implication::SystemFact { lemma } if !self.written_as_bound(&found.node) => {
                let whole = match self.line_statement(found) {
                    Route::Built(s) => matches!(
                        s.kind,
                        super::super::doc::TermKind::Quantified {
                            quant: super::super::doc::Quant::Exists,
                            ..
                        }
                    ),
                    Route::Declined(d) => return Route::Declined(d),
                };
                let field = match (whole, system_fact_field(lemma)) {
                    (true, Some(field)) => field,
                    _ => {
                        return Route::no(format!(
                            "what {lemma} gives of a membership Lean writes as a whole number"
                        ))
                    }
                };
                let steps = vec![
                    Tactic::Obtain {
                        names: vec!["w".to_string(), "hw".to_string(), "ew".to_string()],
                        says: None,
                        from: found.proof.clone(),
                    },
                    t::call("rw", vec![TacticArg::Rules(vec![t::backwards(t::hyp("ew"))])]),
                    // The bound, or what the lemma's field takes from it,
                    // `hw.ne'` of nnne0.
                    t::exact_mod_cast(match field {
                        None => t::hyp("hw"),
                        Some(f) => fields(t::hyp("hw"), &[f]),
                    }),
                ];
                Route::Built(t::bracket(shown(
                    target.clone(),
                    super::super::doc::Proof::By(Tactic::Seq(steps)),
                )))
            }
            Implication::SystemFact { lemma } => match system_fact_field(lemma) {
                Some(None) => Route::Built(found.proof.clone()),
                Some(Some(field)) => Route::Built(fields(found.proof.clone(), &[field])),
                None => Route::no(format!(
                    "what {lemma} gives of a membership, which Lean's bound does not"
                )),
            },
            // A form Lean writes as the other, `X ∈ Set.powerset S` as
            // `X ⊆ S` by definition, has the line's proof as its own
            // (`rules::OTHER_FORMS`).
            Implication::OtherForm { form } => match form.lean {
                None => Route::Built(found.proof.clone()),
                Some(lemma) => Route::no(format!(
                    "{} as {}, which Lean crosses by {lemma}",
                    form.written, form.also
                )),
            },
            // A sentence about a function, which Lean writes with the
            // function's type first, `Set.MapsTo f A B ∧ Set.InjOn f A`
            // (`sets::map_claim_parts`): that first part.
            Implication::FunctionType { .. } => {
                let says = match self.line_statement(found) {
                    Route::Built(s) => s,
                    Route::Declined(d) => return Route::Declined(d),
                };
                match &unparenthesized(&says).kind {
                    super::super::doc::TermKind::Infix { op, lhs, .. }
                        if op.symbol == "∧" && is_maps_to(lhs) =>
                    {
                        Route::Built(fields(found.proof.clone(), &["1"]))
                    }
                    _ => Route::no(format!(
                        "a function's type Lean does not write first in {}",
                        says.text()
                    )),
                }
            }
            // The three differences a triangle opens with, `P ≠ Q`, `Q ≠ R`
            // and `P ≠ R` of `P, Q, R form a triangle`: the first three parts
            // of Lean's `Triangle`, by the two vertices the checker recorded.
            Implication::TriangleApart { first, second } => {
                let path: &[&str] = match (first, second) {
                    (0, 1) => &["1"],
                    (1, 2) => &["2", "1"],
                    (0, 2) => &["2", "2", "1"],
                    _ => return Route::no("a triangle's difference in another order"),
                };
                Route::Built(fields(found.proof.clone(), path))
            }
            other => Route::no(format!(
                "a fact a line implies by {other:?}, which the Lean build does not prove yet"
            )),
        }
    }

    /// Whether the two sides of an equation, as Lean writes them, are left
    /// apart in casts once the defines' equations are put in, which
    /// `push_cast` then moves in. `simp only [hD]` puts each `set` letter's
    /// value where the letter stood, and closes a goal that is then `x = x`
    /// itself: where the two sides are alike with each such letter read as
    /// its value (`forms::alike_once_set`), nothing is left. Where Lean
    /// casts such a letter to a type its value is not in, `(S 1 : ℚ)` of an
    /// S in ℤ, the cast stands around the value once it is put in, to be
    /// pushed into it; and so does the cast a function's rule writes of its
    /// letter, `((n + 1 : ℤ) : ℝ) + 1` of `d k = (k : ℝ) + 1` at n + 1
    /// (`forms::casts_an_argument`). A header function is read the same, by
    /// its value (`define_values`).
    pub(super) fn unfolds_to_casts(&self, one: &Printed, other: &Printed) -> bool {
        let values = self.define_values();
        !forms::alike_once_set(one, other, &values)
            && [one, other].into_iter().any(|side| {
                forms::casts_set_letter(side, &values)
                    || forms::casts_an_argument(side, &values)
            })
    }

    /// How many sentences the line `line` writes, by the reference that
    /// cites it: a step's claim, a hypothesis, a block's opening line; one
    /// for any other line the writer names, a define or a requires line.
    pub(super) fn written_sentences(&self, line: &str) -> usize {
        let thm = self.thm;
        let count = |w: Written| w.sentences().len();
        if let Some(step) = thm
            .steps
            .iter()
            .find(|s| s.number.number().is_some_and(|n| n.to_string() == line))
        {
            return step.claim.sentences().len();
        }
        for (i, h) in thm.hypotheses.iter().enumerate() {
            let label = h.label.clone().unwrap_or_else(|| format!("H{}", i + 1));
            if label == line {
                // What a line that lets a graph or a group in full asserts is
                // read as its sentences.
                let asserted = self.rec.asserted.get(i).map_or(0, Vec::len);
                return count(h.body(&thm.path)).max(asserted);
            }
        }
        for o in thm.steps.iter().flat_map(|s| &s.openers) {
            if o.label == line {
                return count(o.body(&thm.path));
            }
        }
        1
    }

    /// How `proof`, a line that says `says`, proves `wanted` as Lean has it
    /// (`forms::meets`): as it is, turned round, or by a tactic that moves
    /// the one to the other; None where the two differ in more. A number the
    /// step names as an integer's `toNat`, cast back, `((2^p − 1).toNat :
    /// ℤ)`, is put back as the integer first where the line writes that
    /// integer outside any `toNat` (`put_back`), by its name's own equation.
    /// A claim that something is in the whole of a type, x ∈ ℝ, holds by the
    /// type whatever the line says (`terms::in_univ`): the page says it of x
    /// where Lean has x's type and no statement.
    pub(super) fn proof_meeting(
        &self,
        proof: Printed,
        says: &Printed,
        wanted: &Printed,
    ) -> Option<Proved> {
        let back = self
            .put_back(wanted)
            .filter(|b| b.integers.iter().any(|u| writes_outside_to_nat(says, u)));
        let Some(back) = back else {
            return self
                .proof_meeting_as_written(proof, says, wanted)
                .or_else(|| super::terms::in_univ(wanted).map(Proved::Term));
        };
        let met = self.proof_meeting_as_written(proof, says, &back.left)?;
        Some(Proved::Term(back.then(met.term())))
    }

    /// The proof of `f = heldTo g X`, an equation of members of the functions
    /// on X, from `proof` of `SameFunction f g X X`: the two held to X are one
    /// (`heldTo_eq`), and one written as a member is itself held
    /// (`heldTo_self`), by its membership. None where the two are no such
    /// pair, or no line in scope gives a member's membership.
    pub(super) fn held_members(
        &self,
        proof: &Printed,
        says: &Printed,
        wanted: &Printed,
    ) -> Option<Printed> {
        let forms::HeldEquation { left, right } = forms::held_equation(says, wanted)?;
        let bridge =
            |name: &str| t::bridge_lemma(name, doc::bridges::BridgeModule::Functions);
        let itself = |(function, held): (&Printed, bool)| match held {
            true => Some(None),
            false => self.among_functions(function).map(|m| {
                Some(applied_to(bridge("LeanBridges.Functions.heldTo_self"), m))
            }),
        };
        let mut equal = applied_to(
            fields(bridge("LeanBridges.Functions.heldTo_eq"), &["mpr"]),
            proof.clone(),
        );
        if let Some(own) = itself(left)? {
            let turned = projected(own, &["symm", "trans"]);
            equal = applied_to(turned, t::bracket(equal));
        }
        if let Some(own) = itself(right)? {
            equal = applied_to(projected(equal, &["trans"]), t::bracket(own));
        }
        Some(equal)
    }

    /// The proof that `function`, a letter for a member of a set of
    /// functions, is one of the functions from X to Y the set is made from:
    /// from the line in scope that introduces it, σ ∈ J, through each set J is
    /// made as. None where no line introduces it, or its set is made
    /// otherwise.
    fn among_functions(&self, function: &Printed) -> Option<Printed> {
        let TermKind::Letter(name) = &bare_term(function).kind else {
            return None;
        };
        self.trees.values().flatten().find_map(|s| {
            let (MEMBERSHIP, [letter, set]) = (s.node.notation(), s.node.children())
            else {
                return None;
            };
            let named = letter.is_name()
                && super::super::names::letter(&letter.text()) == *name;
            named
                .then(|| self.member_among(set, s.proof.clone()))
                .flatten()
        })
    }

    /// `among_functions` of a member of `set`, by `member` of its membership.
    fn member_among(&self, set: &Node, member: Printed) -> Option<Printed> {
        match (set.notation(), set.children()) {
            (FUNCTIONS_FROM, _) => Some(member),
            (SET_BUILDER, [_, whole, _]) => {
                self.member_among(whole, projected(member, &["1"]))
            }
            _ if set.is_name() => {
                self.member_among(&self.define_value_tree(&set.text())?, member)
            }
            _ => None,
        }
    }

    /// `proof_meeting` of `wanted` as it is written.
    fn proof_meeting_as_written(
        &self,
        proof: Printed,
        says: &Printed,
        wanted: &Printed,
    ) -> Option<Proved> {
        if let Some(met) = self.held_members(&proof, says, wanted) {
            return Some(Proved::Term(met));
        }
        if forms::alike_once_held(says, wanted) {
            return Some(Proved::Term(t::by_term(doc::Proof::By(t::reads_held(
                proof,
            )))));
        }
        // A product over a range as a set, for one over it as a finite set:
        // the line read so first, and then met.
        if let Some(read) = super::super::spelling::ranges_finite(says, wanted) {
            let met = self.proof_meeting(t::hyp(HELD), &read.says, wanted)?;
            let by = read
                .by
                .into_iter()
                .map(|l| t::forwards(t::lemma(l)))
                .collect();
            return Some(Proved::Term(t::by_term(doc::Proof::By(t::on_h(
                &proof,
                vec![
                    t::simp_only(false, None, by, Some(t::at_h(false))),
                    Tactic::Exact(met.term()),
                ],
            )))));
        }
        let meets = forms::meets(says, wanted, &self.set_values())?;
        // A count is taken from ℕ to ℕ∞ only as `forms_converted` takes it:
        // a line counting one way meets one counting another not by its
        // casts. Two that count in ℕ alone may stand apart in casts, ℚ and
        // ℝ. The other meetings compare the two read alike, so their counts
        // are in one form.
        let extended = says.has_count(Extended) || wanted.has_count(Extended);
        let one_form = says.has_count(Natural) == wanted.has_count(Natural);
        if (extended || !one_form) && matches!(meets, Meets::Casts { .. }) {
            return None;
        }
        Some(match meets {
            Meets::Same | Meets::Unfolded => Proved::Term(proof),
            Meets::Turned { negated: false } => {
                Proved::Term(super::super::tactics::symm(proof))
            }
            Meets::Turned { negated: true } => Proved::Term(Printed::applied(
                "Ne.symm",
                super::super::doc::Source::Core,
                vec![proof],
                super::super::doc::LeanType::Prop,
            )),
            Meets::Identities(rules) => Proved::Simplified { rules, line: proof },
            // A range Lean writes as a finite set beside one written as a
            // set, and a member of a set-builder beside what it says of
            // the member, `Set.mem_ofPred_eq`, as `forms::meets` reads them.
            Meets::Ranges => {
                let mut rules = vec!["Finset.mem_Icc", "Set.mem_Icc"];
                if has_set_builder(says) || has_set_builder(wanted) {
                    rules.push("Set.mem_ofPred_eq");
                }
                Proved::Simplified { rules, line: proof }
            }
            // Each entry of a matrix written entry by entry read as its
            // rule, i and j in range by the "for all"s they are under.
            Meets::Entries => {
                Proved::Term(t::by_term(super::super::doc::Proof::By(t::call(
                    "simpa",
                    vec![
                        super::super::doc::TacticArg::Flag("+contextual"),
                        super::super::doc::TacticArg::Only,
                        t::rules(vec![t::lemma(
                            "LeanBridges.Matrices.entry_ofEntries",
                        )]),
                        super::super::doc::TacticArg::Using(proof),
                    ],
                ))))
            }
            // The whole of a type read away, each `set` letter named by its
            // equation first.
            Meets::Universe { rules, through } => {
                let mut by: Vec<Printed> = through.iter().map(|e| t::hyp(e)).collect();
                by.extend(rules.into_iter().map(t::lemma));
                Proved::Term(t::by_term(super::super::doc::Proof::By(t::call(
                    "simpa",
                    vec![
                        super::super::doc::TacticArg::Only,
                        t::rules(by),
                        super::super::doc::TacticArg::Using(proof),
                    ],
                ))))
            }
            // Two "for all"s apart in casts are met under their binders
            // (`casts_under`), where a relation of ℚ is taken to ℝ.
            Meets::Casts { .. } => {
                match self.casts_under(proof.clone(), says, wanted) {
                    Some(met) => Proved::Term(met),
                    None => match self.casts_apart(says, wanted) {
                        Some(apart) => cast_proved(apart, proof, says, wanted)?,
                        None => Proved::Term(proof),
                    },
                }
            }
        })
    }

    /// How `says` and `wanted` are apart in casts (`forms::casts_differ`),
    /// each side's `set` letters to be rewritten by their equations, but
    /// for those a citation has already put into the goal
    /// (`defines_in_goal`).
    pub(super) fn casts_apart(
        &self,
        says: &Printed,
        wanted: &Printed,
    ) -> Option<super::super::doc::forms::CastsApart> {
        let mut apart =
            super::super::doc::forms::casts_differ(says, wanted, &self.set_values())?;
        let in_goal = self.defines_in_goal.borrow();
        apart.at_line.retain(|e| !in_goal.contains(e));
        Some(apart)
    }

    /// The proof that closes the claim `node`, which Lean writes as `claim`,
    /// from `term`, which says `says` where that is known: one tactic where
    /// the two meet as Lean has them (`proof_meeting`); the alternatives of
    /// `closers` where they do not.
    /// A part of a cited item's sentence at the citation's values, as a
    /// tree: the values put into it, a function or property given as a value
    /// applied where the sentence applies it.
    pub(super) fn at_values(&self, part: &Node, binding: &Binding) -> Node {
        filled(part, binding, self.sources.ctx)
    }

    /// A tree written as the step's lines are, in the calculation's type
    /// where it is a row of one: a part of a cited item or line at the
    /// citation's values, as the checker read it there. None where the
    /// writer cannot write it.
    pub(super) fn written_tree(&self, tree: &Node) -> Option<Printed> {
        match self.worked_in.get() {
            Some(at) if tree.notation() == EQUALITY || tree.notation() == ORDER => {
                self.writer.closed_formula(tree, at).built()
            }
            _ => self.writer.formula(tree).built(),
        }
    }

    /// The claim from a cited item, or an instance of a line, read in the
    /// step's spelling (`docs/LEAN.md`, a citation): `term` proves Lean's
    /// statement of the item's part, `said`, which the step's lines write as
    /// `written`; `cited` is the citation, None for a line's instance; the
    /// item is read as `written` (`spelling::read_as_written`), or is it where the two
    /// are one statement, and the claim follows as the two meet: as written,
    /// turned round, or by the identities the meeting names. None where the
    /// bridge has no fact to read the item by, or the meeting gives no one
    /// way.
    /// The proof of `written`, the cited item as the citing step spells it,
    /// from `term`, the item as Lean states it, `said`, where the two differ
    /// only in how they spell the parts of a finite Y with j elements: the
    /// item counts a part as some natural number, `{S ∈ 𝒫 Y | ∃ m : ℕ,
    /// S.encard = m ∧ m = j}`, its Y being any set, and the step counts it
    /// in ℕ, `{S ∈ 𝒫 Y | S.ncard = j}`, its Y finite. Each such Y is the
    /// value the citation gives a letter, shown finite by the record
    /// (`shown_finite`), and the bridge `builder_count_spelt` takes the one
    /// form to the other. None where no set is so spelt, or the two differ
    /// otherwise too.
    fn parts_respelt(
        &self,
        cited: Option<&Cited>,
        term: &Printed,
        said: &Printed,
        written: &Printed,
        claim: &Printed,
    ) -> Option<super::super::doc::Proof> {
        let cited = cited?;
        let turned = !forms::written_alike(written, claim)
            && cited
                .facings
                .iter()
                .any(|f| matches!(f, Some(Facing::Turned)));
        let mut rules = Vec::new();
        let mut respelt = said.clone();
        let mut found = Vec::new();
        parts_counted_extended(said, &mut found);
        for y in &found {
            let value = cited.binding.values().find(|v| {
                self.writer
                    .set_term(v)
                    .built()
                    .is_some_and(|p| p.untyped() == y.untyped())
            })?;
            let finite = self.shown_finite(value)?;
            rules.push(t::forwards(Printed::applied(
                "LeanBridges.Counting.builder_count_spelt",
                super::super::doc::Source::Bridge(
                    super::super::doc::bridges::BridgeModule::Counting,
                ),
                vec![y.clone(), t::bracket(finite.proof)],
                super::super::doc::LeanType::Prop,
            )));
        }
        if rules.is_empty() {
            return None;
        }
        parts_counted_natural(&mut respelt);
        if !super::super::doc::forms::written_alike(&respelt, written) {
            return None;
        }
        Some(super::super::doc::Proof::By(t::on_h(
            term,
            vec![
                t::simp_only(false, None, rules, Some(t::at_h(true))),
                Tactic::Exact(match turned {
                    true => t::symm(t::hyp(HELD)),
                    false => t::hyp(HELD),
                }),
            ],
        )))
    }

    /// A citation's conclusion, `term` of what Lean states the item gives,
    /// `said`, read in the step's spelling, `written`, and met with the
    /// claim: as the record met the two (`meeting`, `Cited::meetings`) where
    /// it met them turned, with identity elements dropped or with parts in
    /// another order, and as Lean reads them otherwise. None where they do
    /// not meet so.
    pub(super) fn read_in_spelling(
        &self,
        cited: Option<&Cited>,
        meeting: Option<&Meeting>,
        term: &Printed,
        said: &Printed,
        written: &Printed,
        claim: StepClaim<'_>,
    ) -> Option<super::super::doc::Proof> {
        let StepClaim {
            printed: claim,
            stated: claim_stated,
        } = claim;
        // Not of a fact Lean's types make true, which says nothing to read;
        // nor in a step that works through numbers lines or the step name,
        // whose goal those numbers' equations rewrite before the step's
        // proof (`specs_in`), so that it is not the claim as written; nor a
        // claim that counts a set printed afresh, whose line may count in
        // ℕ∞, which the claim so printed does not show (as `closer` holds).
        // A claim as the step's `have` states it (`claim_stated`) shows the
        // form its counts are in.
        let through_named =
            !self.named_specs.is_empty() || !self.said_used.borrow().is_empty();
        // An integer power under a binder is read across only where the two
        // write it alike: taken to `toNat` on one side alone, its exponent's
        // fact holds only under the binder, where `omega` is not asked.
        let binder_powers_apart =
            integer_powers_under_binders(written) != integer_powers_under_binders(said);
        // An item that counts a set in ℕ∞ at a value in ℕ₀ for a claim that
        // counts it in ℤ is no other spelling of the claim: the two are met
        // by the count's definition (`count_value_met`).
        // Nor is one written the other way round.
        let counts_value =
            |c: &Printed| super::orders::count_value_shape(said, c).is_some();
        let count_value =
            counts_value(claim) || counts_value(&forms::turned_statement(claim));
        if written.is_truth()
            || through_named
            || (item_counts(claim) && !claim_stated)
            || binder_powers_apart
            || count_value
        {
            return None;
        }
        // The item and the step apart only in how they count the parts of
        // a finite set (`parts_respelt`).
        if let Some(respelt) = self.parts_respelt(cited, term, said, written, claim) {
            return Some(respelt);
        }
        // A count in ℕ∞ is no spelling of one in ℕ: the set's finiteness, or
        // the count's definition, takes the one to the other.
        if said.has_count(CountForm::Extended) != written.has_count(CountForm::Extended)
        {
            return None;
        }
        // Of an item in a wider type: not a value given it that is a numeral
        // alone, `Complex.cos 0`, which stands at the wider type with no cast
        // to move; nor a complex exponent; nor a fact of numerals alone,
        // `(abs 0 : ℤ) = 0` for a row in ℝ, which `norm_cast` works out to
        // `True` and takes nothing across, so it is worked out where it is
        // asked (as `forms::meets` holds). An item in ℝ at a step in ℚ
        // lifts the step instead (`rify`) and leaves the item as it is.
        let letters = cited.map(|c| c.item_letters.as_slice()).unwrap_or_default();
        // Only where the item applies a function to a numeral: in
        // arithmetic, `(2 : ℚ) ^ n`, `norm_cast` reads the numeral as the
        // cast of the claim's.
        let bare_widened = function_of_numeral(said)
            && letters.iter().any(|l| {
                matches!(
                    (l.item_system, l.value_system),
                    (Some(rules::System::C | rules::System::R), Some(v))
                        if Some(v) != l.item_system
                ) && cited
                    .and_then(|c| c.binding.get(&l.letter))
                    .is_some_and(|v| v.names().is_empty())
            });
        let lettered = said
            .walk()
            .iter()
            .any(|n| matches!(n.kind, super::super::doc::TermKind::Letter(_)));
        let fields = super::super::spelling::InstanceFields::of(said, written);
        if fields == super::super::spelling::InstanceFields::Wider
            && (bare_widened || complex_exponent(said) || !lettered)
        {
            return None;
        }
        // A root the item writes as the complex power and the claim as the
        // real one is no spelling: the two forms are crossed by
        // `roots_crossed`, where the closer meets them.
        if !self.roots_apart(said, written).is_empty() {
            return None;
        }
        let read = match one_statement(written, said) {
            true => term.clone(),
            false => t::hyp("hI"),
        };
        // An item the record met turned, or with identities dropped or a
        // listed set's members in another order, is met so; any other as
        // it stands; the item's sentence is the first tree (`Cited::meetings`).
        let recorded = meeting.filter(|m| m.permuted || m.turned || m.drops_identity());
        let met = match recorded {
            Some(m) => self.met_proof(read, written, claim, m, Tree::First),
            None => self.proof_meeting(read, written, claim),
        }?;
        // Where the table does not say one tactic moves the casts, only two
        // that ask none to move, once each `set` letter is its value.
        let values = self.set_values();
        let valued = |p: &Printed| forms::with_values(p, &values, 8);
        if matches!(met, Proved::Unsettled { .. })
            && !super::super::casts::leaf_casts_apart(&valued(written), &valued(claim))
        {
            return None;
        }
        // Two apart in casts are met by what stands apart.
        let by_casts = matches!(
            forms::meets(written, claim, &values),
            Some(Meets::Casts { .. })
        );
        if by_casts
            && matches!(met, Proved::Term(_))
            && self.casts_apart(written, claim).is_none()
        {
            return None;
        }
        // An instance written of numbers lines name for terms,
        // `↑(Classical.choose hD1) = A` where the item says `|A| = A`, is read
        // from the item as a cited line is (`named_numbers_proof`).
        let one = one_statement(written, said);
        let at_named = match one {
            true => None,
            false => match self.named_numbers_proof(term, said, written, None) {
                Some(Route::Built(p)) => Some(p),
                Some(Route::Declined(_)) => return None,
                None => None,
            },
        };
        Some(match (one, at_named) {
            (true, _) => doc::Proof::By(met.closer()),
            (false, Some(at_named)) => doc::Proof::Block(vec![
                Tactic::Have {
                    name: "hI".to_string(),
                    says: written.clone(),
                    proof: Box::new(doc::Proof::Term(at_named)),
                },
                met.closer(),
            ]),
            (false, None) => doc::Proof::Block(vec![
                Tactic::Have {
                    name: "hI".to_string(),
                    says: written.clone(),
                    proof: Box::new(doc::Proof::By(
                        super::super::spelling::read_as_written(
                            &t::bracket(term.clone()),
                            said,
                            written,
                            fields,
                            &self.set_values(),
                            letters.iter().any(|l| {
                                matches!((l.item_system, l.value_system),
                                    (Some(item), Some(value)) if item != value)
                            }),
                        ),
                    )),
                },
                met.closer(),
            ]),
        })
    }

    pub(super) fn closer(
        &self,
        node: &Node,
        claim: Option<StepClaim<'_>>,
        term: Printed,
        says: Option<&Printed>,
        met: HowMet<'_>,
        bridge: Option<CitedBridge>,
    ) -> Route<super::super::doc::Proof> {
        let HowMet { facing, meeting } = met;
        let claim_stated = claim.is_some_and(|c| c.stated);
        let claim = claim.map(|c| c.printed);
        // A claim Lean's types make true says nothing a term is met with; one
        // in another type than the term's is not known to be its; and one
        // that counts a set, printed afresh, stands where a calculation of
        // counts may take its rows in ℕ∞, which the claim so printed does not
        // show. One as the step's `have` states it (`claim_stated`) shows
        // the form its counts are in.
        let counts_unknown = |c: &Printed| item_counts(c) && !claim_stated;
        let unstated = match claim {
            Some(c) if c.is_truth() => ListReason::CitedClaimTruth,
            Some(c) if counts_unknown(c) => ListReason::CitedClaimCounts,
            _ => ListReason::CitedUnstated,
        };
        let claim = claim.filter(|c| !c.is_truth() && !counts_unknown(c));
        // An item that counts a set in ℕ∞ at a value in ℕ₀, for a claim that
        // counts it finite and is written the other way round: the claim
        // turned is met as one facing it is (`count_value_met`).
        if let (Some(Facing::Turned), Some(claim), Some(says), [value, _]) =
            (facing, claim, says, node.children())
        {
            let facing_it = forms::turned_statement(claim);
            let reduced = forms::beta_reduced(says);
            if let Some(met) = self.count_value_met(value, &term, &reduced, &facing_it)
            {
                return Route::Built(doc::Proof::Term(t::symm(t::bracket(
                    super::conversions::shown(facing_it, met),
                ))));
            }
        }
        // An item the checker met turned and nothing else, facing the claim
        // the other way: turned first, and then met as one facing the claim.
        let turned_first = meeting.is_some_and(Meeting::turned_only)
            && matches!(facing, Some(Facing::Turned))
            && claim.is_some()
            && says.is_some();
        let turned_says = says.filter(|_| turned_first).map(forms::turned_statement);
        let (term, says, facing, meeting) = match &turned_says {
            Some(turned) => (
                t::symm(term),
                Some(turned),
                Some(Facing::Straight),
                None::<&Meeting>,
            ),
            None => (term, says, facing, meeting),
        };
        if let (Some(claim), Some(says)) = (claim, says) {
            // The item met with the claim only with the parts of a notation
            // that stands in no order in another order (`Cited::meetings`,
            // `Meeting::flips`): turned by the notation's lemmas, the item's
            // sentence the first tree.
            if let Some(met) = meeting.filter(|m| {
                !m.flips.is_empty()
                    && !m.drops_identity()
                    && super::terms::flips_turned(&self.writer, m)
            }) {
                if let Some(Proved::Term(t)) =
                    self.met_proof(term.clone(), says, claim, met, Tree::First)
                {
                    return Route::Built(super::super::doc::Proof::Term(t));
                }
            }
            let agree = super::super::doc::forms::relation_types_agree(says, claim);
            // The item met with the claim turned, or with identity elements
            // dropped (`Cited::meetings`): met as the record met them, where
            // the two state their relation in one type.
            if let Some(met) = meeting
                .filter(|m| m.turned || m.drops_identity())
                .filter(|_| agree)
            {
                return match self.met_proof(term.clone(), says, claim, met, Tree::First)
                {
                    Some(p) => Route::Built(super::super::doc::Proof::Term(p.term())),
                    None => Route::no("an item met otherwise than one tactic takes"),
                };
            }
            // Where the two are alike but for the types of their terms, or
            // apart only in casts, and `norm_cast` moves every cast in both
            // to the letters and numerals (`casts::norm_cast_moves_all`), it
            // brings the two to one form, and `exact_mod_cast` closes the one
            // by the other. It relates them only through the casts they hold:
            // two stated in different types, an item in ℝ for a claim in ℚ,
            // with no cast from the one to the other, have no form in common.
            let one_type = !super::super::doc::forms::relation_types_apart(says, claim);
            let by_norm_cast = one_type
                && super::super::casts::norm_cast_moves_all(says)
                && super::super::casts::norm_cast_moves_all(claim);
            // Where `norm_cast` does not and `push_cast` moves every cast
            // within the sides of each relation of both, a numeral's integer
            // power cast whole among them (`CastOp::NumeralIntPow`), the two
            // pushed down alike are one statement: `push_cast at hyp ⊢; exact
            // h`. Not where the line is in a narrower field than the
            // claim's, which `push_cast` does not lift.
            let fields = super::super::spelling::fields_of;
            let by_push_cast = one_type
                && !by_norm_cast
                && fields(says).last() >= fields(claim).last()
                && super::super::casts::push_cast_moves_all_in_sides(says)
                && super::super::casts::push_cast_moves_all_in_sides(claim);
            match self.proof_meeting(term.clone(), says, claim) {
                Some(Proved::Term(t)) if agree => {
                    return Route::Built(super::super::doc::Proof::Term(t))
                }
                Some(Proved::Term(_) | Proved::Cast { .. }) if by_norm_cast => {
                    return Route::Built(super::super::doc::Proof::By(
                        super::super::tactics::exact_mod_cast(term),
                    ))
                }
                Some(Proved::Term(_) | Proved::Cast { .. }) if by_push_cast => {
                    return Route::Built(super::super::doc::Proof::By(t::on_h(
                        &term,
                        vec![
                            t::push_cast(Some(t::at_h(true))),
                            Tactic::Exact(t::hyp(HELD)),
                        ],
                    )))
                }
                // Identity elements dropped, or a cast `norm_cast` does not
                // move, are no fact a tactic is known to take the one to the
                // other by.
                Some(
                    Proved::Term(_)
                    | Proved::Cast { .. }
                    | Proved::Simplified { .. }
                    | Proved::Unsettled { .. },
                )
                | None => {}
            }
            // Statements the writer's comparison does not meet, `0 ≤ ‖(C : ℂ)‖`
            // beside `|C| ≥ 0`, whose forms as `norm_cast` leaves them are
            // alike (`casts::norm_cast_form`): `exact_mod_cast`.
            let values = self.set_values();
            let formed = super::super::doc::forms::alike_once_set(
                &super::super::casts::norm_cast_form(says),
                &super::super::casts::norm_cast_form(claim),
                &values,
            );
            if by_norm_cast && formed {
                return Route::Built(super::super::doc::Proof::By(
                    super::super::tactics::exact_mod_cast(term),
                ));
            }
            // Two stated in different types that the checker met as they
            // stand (`Cited::meetings`: no identity dropped, nothing spelt
            // otherwise), Lean's statements of them apart in no form the
            // writer chose (`forms::differences`), where `norm_cast` moves
            // every cast of both: `exact_mod_cast` takes the one up to the
            // other. Not a fact of numerals alone, with no letter or
            // function, which `norm_cast` does not take across every order;
            // nor one alike only by a library function read at another type,
            // `Real.exp` as `Complex.exp` of the cast, which `norm_cast` does
            // not take either: no function is widened here.
            let widen = |_: &str, _| None;
            let met_as_written =
                meeting.is_some_and(|m| !m.drops_identity() && !m.applies_map());
            let lifted = met_as_written
                && super::super::doc::forms::differences(says, claim, &widen)
                    .is_empty()
                && (says.lettered() || claim.lettered());
            if !one_type
                && lifted
                && super::super::casts::norm_cast_moves_all(says)
                && super::super::casts::norm_cast_moves_all(claim)
            {
                return Route::Built(super::super::doc::Proof::By(
                    super::super::tactics::exact_mod_cast(term),
                ));
            }
            // The checker paired the parts of a notation whose parts stand in
            // any order out of their places, and took nothing else to meet
            // the two (`Cited::meetings`, `permuted`): where the claim lists a
            // set's members, Lean's `{w, u}` beside the item's `{u, w}`, the
            // item taken in the claim's order.
            let listed = claim.walk().iter().any(|n| {
                matches!(
                    n.kind,
                    super::super::doc::TermKind::Listed {
                        brackets: super::super::doc::Brackets::Brace,
                        ..
                    }
                )
            });
            let only_permuted = meeting.is_some_and(|m| {
                m.permuted_only() && super::terms::permuted_only_listed(&self.writer, m)
            });
            if listed && only_permuted {
                return Route::Built(super::super::doc::Proof::By(reordered(
                    &term,
                    node.notation() == EQUALITY,
                )));
            }
            // A root the item writes as a complex power and the claim as a
            // real one: crossed by the root's two forms, which the complex
            // power's ℂ is no wider field than the claim's for.
            if !self.roots_apart(says, claim).is_empty() {
                return match self.roots_crossed(&term, says, claim) {
                    Some(by) => Route::Built(doc::Proof::By(by)),
                    None => {
                        Route::no("a root in two forms whose casts no tactic moves")
                    }
                };
            }
            // An item worked in a wider field than the claim's, ℂ for a claim
            // in ℝ, turned round where the checker turned it and taken down
            // to it by the writer's own conversion, as an instance is
            // (`instance_closed`).
            let as_met = super::terms::faced(
                term.clone(),
                super::terms::facing_of_turned(meeting.is_some_and(|m| m.turned)),
            );
            if let Some(down) = read_down(&as_met, says, claim) {
                return Route::Built(super::super::doc::Proof::By(down));
            }
            // The checker met the item's conclusion at its values with the
            // claim, so in one type the two differ only in spelling and
            // casts: an equation of numbers whose casts `push_cast` all moves
            // is the item's once pushed in and put by the ring's laws,
            // `linear_combination`, its casts pushed in first; an order
            // with the item's casts is it over
            // the same atoms, `linarith`. `linear_combination e` checks that
            // the claim's left side less its right, less e's, is 0, so an e
            // Lean states turned round is given as `e.symm`. A `toNat` the
            // writer put on one side only, `2 ^ (n.toNat - 1)` beside
            // `2 ^ (n - 1)`, is another atom to `ring1` and to `linarith`,
            // and no cast moves it.
            // The item's statement as `simp` reads it, its functions given
            // as rules applied, `(fun k => 1 / k) 1` as `1 / 1`
            // (`forms::beta_reduced`): `push_cast` reads it so.
            let reduced = super::super::doc::forms::beta_reduced(says);
            let of_numbers = node.children().iter().all(|c| c.sort().is("number"));
            let pushed = super::super::casts::push_cast_moves_all_in_sides(&reduced)
                && super::super::casts::push_cast_moves_all_in_sides(claim);
            let same_to_nat = to_nat_texts(&reduced) == to_nat_texts(claim);
            let atoms = same_ring_atoms(&reduced, claim, &values);
            // An item that counts a set in ℕ∞ at a value in ℕ₀, for a claim
            // that counts it finite (`count_value_met`).
            if let (false, [_, value]) =
                (matches!(facing, Some(Facing::Turned)), node.children())
            {
                if let Some(met) = self.count_value_met(value, &term, &reduced, claim) {
                    return Route::Built(met);
                }
            }
            match node.notation() {
                EQUALITY
                    if one_type && of_numbers && pushed && same_to_nat && atoms =>
                {
                    // Which way the item faces the claim, as the checker met
                    // them (`Cited::facings`); where it records none, the
                    // step is declined.
                    let turned = matches!(facing, Some(Facing::Turned));
                    let facing = match facing {
                        Some(facing) => faced(term, facing),
                        None => return several_ways(ListReason::CitedFacingUnknown),
                    };
                    let says = match turned {
                        false => reduced.clone(),
                        true => super::super::doc::forms::turned_statement(&reduced),
                    };
                    // Counts in ℕ∞, which is no ring for `linear_combination`
                    // to work in, differ only by casts: `exact_mod_cast`.
                    if in_extended(claim) {
                        return Route::Built(super::super::doc::Proof::By(
                            super::super::tactics::exact_mod_cast(facing),
                        ));
                    }
                    return Route::Built(super::super::doc::Proof::By(
                        ring_combination(&facing, &says, claim),
                    ));
                }
                ORDER
                    if one_type
                        && same_to_nat
                        && atoms
                        && cast_texts(&reduced) == cast_texts(claim) =>
                {
                    return Route::Built(super::super::doc::Proof::By(
                        super::super::tactics::call(
                            "linarith",
                            vec![super::super::tactics::rules(vec![term])],
                        ),
                    ))
                }
                _ => {}
            }
            // An item stated over more than its values are in, as the record
            // says (`cited_bridge`): the Lean facts that read it as the claim.
            let turned_term = || match facing {
                Some(facing) => faced(term.clone(), facing),
                None => term.clone(),
            };
            match bridge {
                Some(CitedBridge::Rules(rules)) => {
                    return Route::Built(super::super::doc::Proof::By(
                        super::super::tactics::simpa_only(rules, turned_term()),
                    ))
                }
                Some(CitedBridge::Cast) => {
                    return Route::Built(super::super::doc::Proof::By(
                        super::super::tactics::exact_mod_cast(turned_term()),
                    ))
                }
                None => {}
            }
            // The checker met the item with the claim as written
            // (`Cited::meetings`), and the step's proof first puts each term
            // the citation gave as a named number as the cast of that number
            // (`specs_in`, `proof_of`): what is left is the item's relation
            // with each side cast up, which `norm_cast` takes back to the
            // item where the cast table says it moves a cast through the
            // relation (`casts::norm_cast_lifts_relation`).
            // Turned, it is as written too: `facing` says which way.
            let as_written = turned_says.is_some()
                || meeting.is_some_and(|m| m.renamed_only() || m.turned_only());
            let through_named =
                !self.specs_in(node, &self.said_used.borrow()).is_empty();
            if as_written && through_named {
                match node.notation() {
                    // An equation the way the checker found it faces, or an
                    // order: `exact_mod_cast` of the item, of a relation in
                    // the claim's type, its casts within the sides, or one
                    // `norm_cast` lifts to it.
                    EQUALITY | ORDER
                        if super::super::doc::forms::relation_type(claim)
                            .is_some_and(|to| {
                                (super::super::doc::forms::relation_type(says).as_ref()
                                    == Some(&to)
                                    && super::super::casts::norm_cast_moves_all(says))
                                    || super::super::casts::norm_cast_lifts_relation(
                                        says, &to,
                                    )
                            }) =>
                    {
                        let faced_term = match (node.notation(), facing) {
                            (ORDER, _) => Some(term.clone()),
                            (_, Some(f)) => Some(faced(term.clone(), f)),
                            (_, None) => None,
                        };
                        if let Some(t) = faced_term {
                            return Route::Built(super::super::doc::Proof::By(
                                super::super::tactics::exact_mod_cast(t),
                            ));
                        }
                    }
                    // A range member Lean writes as the integer that is it
                    // (`wide_range_member`): that integer, the named number,
                    // its equation `rfl`, and the item's membership.
                    _ if wide_range_member(&self.writer, node) => {
                        let rfl = Printed::constant(
                            "rfl",
                            super::super::doc::Source::Core,
                            super::super::doc::LeanType::Prop,
                        );
                        return Route::Built(super::super::doc::Proof::By(
                            Tactic::Exact(range_member_made(rfl, term.clone())),
                        ));
                    }
                    // A membership of ℕ or ℕ₀, which the goal says of the
                    // named number: that number, the item, its equation.
                    MEMBERSHIP if number_member(claim).is_some() => {
                        if let Some(p) = named_member(says, claim, &term) {
                            return Route::Built(super::super::doc::Proof::Term(p));
                        }
                    }
                    // A "there is", or an "or" of statements, whose relations
                    // and casts the table says `norm_cast` takes across.
                    // The claim as the goal then has it, each such term the
                    // cast of its number.
                    THERE_IS | THERE_IS_SOME | DISJUNCTION
                        if super::super::casts::norm_cast_crosses(
                            says,
                            &self.numbers_put(node, claim),
                        ) =>
                    {
                        return Route::Built(super::super::doc::Proof::By(
                            super::super::tactics::exact_mod_cast(term),
                        ));
                    }
                    // A claim joined by "and": part by part (`parts_closed`).
                    _ => {
                        if let Some(proof) =
                            parts_closed(node, claim, says, &term, &self.writer)
                        {
                            return Route::Built(proof);
                        }
                    }
                }
            }
            // The checker met the item as written, and the two are one
            // statement with their casts gone and each rule read where it is
            // applied (`forms::beta_reduced`): a series' value, whose terms
            // the item casts one by one and the claim as a sum. `push_cast`
            // brings the casts of both to the letters.
            let said_bare = super::super::casts::norm_cast_form(&reduced);
            let claim_read = super::super::doc::forms::beta_reduced(claim);
            let claim_bare = super::super::casts::norm_cast_form(&claim_read);
            let to_letters = super::super::casts::push_cast_reaches_letters;
            let one_pushed = one_type
                && to_letters(&reduced)
                && to_letters(&claim_read)
                && fields(says).last() >= fields(claim).last()
                && !matches!(facing, Some(Facing::Turned))
                && forms::alike_once_set(&said_bare, &claim_bare, &values);
            if as_written && one_pushed {
                return Route::Built(super::super::doc::Proof::By(t::on_h(
                    &term,
                    vec![
                        t::push_cast(Some(t::at_h(true))),
                        Tactic::Exact(t::hyp(HELD)),
                    ],
                )));
            }
            // The checker met the item as written, and Lean writes one set
            // two ways in the two: the domain of functions combined at each
            // point as the common part of theirs, `D ∩ D`, where the item
            // writes the set its letter is typed on, `D`. The lemmas of
            // `forms::one_once_intersected` take both to the one form.
            let once = forms::one_once_intersected(says, claim);
            if let Some(rules) = once.filter(|_| as_written) {
                return Route::Built(super::super::doc::Proof::By(t::simpa_only(
                    rules, term,
                )));
            }
            return several_ways(apart(node, &reduced, claim, &values, facing));
        }
        // A claim Lean's types make true, `True`, is closed as it stands.
        if unstated == ListReason::CitedClaimTruth {
            return Route::Built(super::super::doc::Proof::By(
                super::super::tactics::call("trivial", vec![]),
            ));
        }
        several_ways(unstated)
    }

    /// The proof of a definition's left side, which a citation that
    /// concludes its right side takes as its premise, from the line the
    /// checker read reading `k` from (`first_proof`); None where none says
    /// it.
    pub(super) fn premise(
        &self,
        cited: &Cited,
        k: usize,
        statement: &Printed,
    ) -> Option<Printed> {
        left_side(statement).and_then(|wanted| self.first_proof(cited, k, &wanted))
    }

    /// The premise of a definition cited through a function the header lets,
    /// `m ∈ A(j)` read as `m ∈ {m ∈ {1, …, x} : …}` by A's define: the line
    /// the checker read it from, rewritten by the function's equation at the
    /// argument (`header_functions_applied`). None where the line so written
    /// out is not the premise Lean asks.
    pub(super) fn premise_through_headers(
        &self,
        just: &Justification,
        cited: &Cited,
        k: usize,
        statement: &Printed,
    ) -> Option<Printed> {
        let wanted = left_side(statement)?;
        let headers = self.header_functions_applied(just, &[]).built()?;
        let [First {
            by: SuppliedBy::Line(at),
            ..
        }] = cited.firsts.get(k)?.as_slice()
        else {
            return None;
        };
        let line = self.line_part(at).built()?;
        let written = headers
            .iter()
            .fold(line.node.clone(), |n, h| self.put_define(&n, &h.define));
        let says = self.writer.formula(&written).built()?;
        if headers.is_empty()
            || !super::super::doc::forms::taken_as_is(
                &wanted,
                &says,
                &self.define_values(),
            )
        {
            return None;
        }
        let rules = headers
            .iter()
            .map(|h| t::forwards(h.equation.clone()))
            .collect();
        let at_h = doc::Location::Hypothesis(HELD.to_string());
        let rewrite = t::call(
            "rw",
            vec![TacticArg::Rules(rules), TacticArg::At(vec![at_h])],
        );
        Some(t::by_term(doc::Proof::By(t::on_h(
            &line.proof,
            vec![rewrite, Tactic::Exact(t::hyp(HELD))],
        ))))
    }

    /// What proves a fact a definition's right side asks, `wanted` as Lean
    /// has it: the line the checker read reading `k` from. None where none
    /// says it, or a witness's facts must be put in scope first (`known`).
    pub(super) fn shown_by_line(
        &self,
        cited: &Cited,
        k: usize,
        wanted: Option<&Printed>,
        known: &[Tactic],
    ) -> Option<Printed> {
        match (known.is_empty(), wanted) {
            (true, Some(w)) => self.first_proof(cited, k, w),
            _ => None,
        }
    }

    /// The proof of `wanted` from the lines the checker read the citation's
    /// reading `k` from (`Cited::firsts`), met as Lean has it as any line
    /// that supplies a fact is (`supplied_proof`); None where none says it.
    pub(super) fn first_proof(
        &self,
        cited: &Cited,
        k: usize,
        wanted: &Printed,
    ) -> Option<Printed> {
        let stated: Vec<&First> = cited
            .firsts
            .get(k)
            .into_iter()
            .flatten()
            .filter(|f| !matches!(f.by, SuppliedBy::Unstated))
            .collect();
        if stated.is_empty() {
            return lean_truth(wanted);
        }
        // An "and" read from two lines, one-to-one-onto from a one-to-one
        // line and an onto line: each side from its line, in the order the
        // checker read them (`⟨p, q⟩`).
        if let ([left_at, right_at], Some(AndSides { left, right })) =
            (stated.as_slice(), and_sides(wanted))
        {
            let side = |f: &First, w: &Printed| {
                self.supplied_proof(&f.by, w, f.meeting.as_ref()).built()
            };
            return Some(super::super::expr::anonymous(vec![
                side(left_at, &left)?,
                side(right_at, &right)?,
            ]));
        }
        stated.iter().find_map(|f| {
            self.supplied_proof(&f.by, wanted, f.meeting.as_ref())
                .built()
        })
    }

    /// The part of the "there is" `step` obtains from at `owed`, its place
    /// in the body, as the checker read it, with each letter obtained put in
    /// (`ObtainedPart::owed_written`). None where no sentence of the step
    /// is that part.
    pub(super) fn recorded_part(&self, step: &Step, owed: usize) -> Option<Node> {
        self.rec
            .obtained_parts
            .get(&step.just.line)?
            .iter()
            .find(|p| p.owed == owed)
            .map(|p| p.owed_written.clone())
    }

    /// The part of a "there is"'s body as Lean states it, `stated` taken
    /// apart at every "and", that the record's part `owed` is: the one at
    /// its place; a phrase whose meaning Lean writes as several parts, `W
    /// is a clique of size at least 1` as `1 ≤ |W| ∧ ∀ Y …`, those parts
    /// from its place; or, where the parts from its place on meet it and
    /// that one alone does not, those, as Lean's pattern gives them to the
    /// name that takes the rest. Several parts are the one "and" the
    /// statement holds them in, grouped as it groups them
    /// (`StatedBody::spanning`). None where the writer does not write the
    /// record's part, or the statement holds no such "and".
    pub(super) fn stated_part(
        &self,
        stated: &StatedBody<'_>,
        owed: &ObtainedPart,
    ) -> Option<Printed> {
        let single = stated.parts.get(owed.owed)?;
        let written = self.writer.formula(&owed.owed_written).built()?;
        let several =
            super::conversions::parts_along(&written, &owed.owed_written, &self.writer)
                .len();
        if several > 1 {
            return stated.spanning(owed.owed, several, &self.writer);
        }
        let values = self.set_values();
        let meets = |p: &Printed| {
            super::super::doc::forms::meets(p, &written, &values).is_some()
        };
        let rest = stated.parts.len() - owed.owed;
        match stated.spanning(owed.owed, rest, &self.writer) {
            Some(rest) if !meets(single) && meets(&rest) => Some(rest),
            _ => Some(single.clone()),
        }
    }

    /// The line in scope whose proof is `h` read as a line naming a whole
    /// number (`SaidLine`), by what it says besides its equation, as Lean
    /// states it: `∃ m, 0 ≤ m ∧ ↑m = t`, its order; `∃ m, ↑m = t ∧ m ∈ …`, its
    /// range; `∃ m, ↑m = t`, nothing. None where no line in scope has that
    /// proof, or it says no "there is".
    pub(super) fn said_line_of(&self, h: &Printed) -> Option<SaidLine> {
        let says = self.statement_proved(h)?;
        let TermKind::Quantified {
            quant: Quant::Exists,
            guard,
            body,
            ..
        } = &bare_term(&says).kind
        else {
            return None;
        };
        let beside = match (guard, and_sides(body)) {
            (Some(_), _) => Beside::Order,
            (None, Some(AndSides { left: first, .. }))
                if relation_symbol(&first) == Some("=") =>
            {
                Beside::Range
            }
            (None, Some(_)) => Beside::Order,
            (None, None) => Beside::Nothing,
        };
        Some(SaidLine {
            proof: h.clone(),
            beside,
            value: None,
        })
    }

    /// What the sentence in scope whose proof is `h` says, or the part of
    /// one, `hH6.1.2` of an assumption that is an "and": as it was stated,
    /// or, of one not stated so, as the writer writes its tree with no
    /// number named. None where no sentence in scope has that proof.
    fn statement_proved(&self, h: &Printed) -> Option<Printed> {
        let PartProved { sentence, path } = self.part_proved(h)?;
        let whole = match &sentence.says {
            Some(says) => says.clone(),
            None => {
                let mut plain = self.writer.with_letters(self.writer.letters.clone());
                plain.integers.clear();
                plain.formula(&sentence.node).built()?
            }
        };
        along(&whole, &path)
    }

    /// The sentence in scope that `h` proves, or proves a part of, and the
    /// part's path in it; None where no sentence in scope has that proof.
    fn part_proved<'h>(&self, h: &'h Printed) -> Option<PartProved<'_, 'h>> {
        let mut path: Vec<&str> = Vec::new();
        let mut at = h;
        loop {
            let found = self
                .trees
                .values()
                .flatten()
                .find(|s| s.proof.untyped() == at.untyped());
            if let Some(sentence) = found {
                path.reverse();
                return Some(PartProved { sentence, path });
            }
            let TermKind::Field { inner, field } = &at.kind else {
                return None;
            };
            path.push(field);
            at = inner;
        }
    }

    /// The term the number a line in scope names is, the `t` of its
    /// `∃ m, 0 < m ∧ ↑m = t` whose proof is `h`; None where no line in scope
    /// has that proof or it says no such equation.
    fn term_named_by(&self, h: &Printed) -> Option<Printed> {
        let says = self.statement_proved(h)?;
        let TermKind::Quantified {
            quant: Quant::Exists,
            letter,
            guard,
            body,
            ..
        } = &bare_term(&says).kind
        else {
            return None;
        };
        let mut parts: Vec<Printed> = guard.iter().map(|g| (**g).clone()).collect();
        match and_sides(body) {
            Some(AndSides { left, right }) => parts.extend([left, right]),
            None => parts.push((**body).clone()),
        }
        parts.iter().find_map(|p| witness_equation(p, letter))
    }

    /// The term the number `h` names stands for, as the line `line` writes
    /// it, and the number's equation with it: of a line naming it, `a/k ∈
    /// ℕ`, what that line says (`term_named_by`, `SaidLine::equation`); of a
    /// number the step names (`name_wholes`), `Classical.choose_spec h`, and
    /// its term found in `line`'s tree and written as the writer writes it
    /// with no number named. A line no sentence in scope proves, an item's
    /// instance, has no tree, and the term is found in the tree of the line
    /// `h` proves, which says the term is a whole number. None where `h` is
    /// neither, or the line writes no such term.
    fn number_named(&self, h: &Printed, line: &Printed) -> Option<NumberNamed> {
        if let (Some(said), Some(term)) = (self.said_line_of(h), self.term_named_by(h))
        {
            return Some(NumberNamed {
                term,
                equation: said.equation(),
            });
        }
        let named = self
            .writer
            .integers
            .iter()
            .find(|i| i.value.is_none() && i.proof.untyped() == h.untyped())?;
        let node = self
            .part_proved(line)
            .or_else(|| self.part_proved(h))?
            .sentence
            .node
            .walk()
            .into_iter()
            .find(|n| n.spelt_alike(&named.term))?;
        let mut plain = self.writer.with_letters(self.writer.letters.clone());
        plain.integers.retain(|i| i.proof.untyped() != h.untyped());
        let at = plain.carrier(&node).built()?;
        Some(NumberNamed {
            term: plain.number(&node, at).built()?,
            equation: spec_of(named),
        })
    }

    /// `wanted`, said of numbers lines name for terms, `Classical.choose
    /// s1b ^ 2 + … = Classical.choose s1d ^ 2`, from a line `says` of those
    /// terms, `(a/k)² + (b/k)² = (c/k)²`: the line with each number put for
    /// its term by the equation of the line naming it, then cast down,
    /// `rw [← (Classical.choose_spec s1b).2, …] at hyp; exact_mod_cast hyp`.
    /// None where `wanted` names no such number, the line is one that names
    /// one, or a number's term is not in the line as Lean writes it.
    fn line_at_named(
        &self,
        proof: &Printed,
        says: &Printed,
        wanted: &Printed,
    ) -> Option<Printed> {
        let chosen = chosen_witnesses(wanted);
        if chosen.is_empty() || chosen.iter().any(|h| h.untyped() == proof.untyped()) {
            return None;
        }
        let parts: Vec<Printed> = says.walk().iter().map(|n| n.untyped()).collect();
        let mut tactics = Vec::new();
        let mut rules = Vec::new();
        for h in &chosen {
            let named = self.number_named(h, proof)?;
            if !parts.contains(&named.term.untyped()) {
                return None;
            }
            // A number chosen from a part of an assumption has that
            // assumption's statement in its type, terms and all, where a
            // rewrite of a term would put the number: it is given a name
            // first, `have e1 := (Classical.choose_spec hH6.1.2).2; set n1
            // := Classical.choose hH6.1.2 with hn1`.
            let TermKind::Field { .. } = &h.kind else {
                rules.push(t::backwards(named.equation));
                continue;
            };
            let equation = format!("e{}", tactics.len() / 2 + 1);
            let number = format!("n{}", tactics.len() / 2 + 1);
            tactics.push(Tactic::Name {
                name: equation.clone(),
                term: named.equation,
            });
            // The number as the goal holds it, in the type it has there.
            let value = wanted
                .walk()
                .into_iter()
                .find(|n| chosen_from(n, h))?
                .clone();
            tactics.push(Tactic::Set {
                with: format!("h{number}"),
                name: number,
                ty: value.ty.clone()?,
                value,
                folds: true,
            });
            rules.push(t::backwards(t::hyp(&equation)));
        }
        let at = TacticArg::At(vec![super::super::doc::Location::Hypothesis(
            HELD.to_string(),
        )]);
        tactics.push(t::call("rw", vec![TacticArg::Rules(rules), at]));
        tactics.push(t::exact_mod_cast(t::hyp(HELD)));
        Some(t::by_term(super::super::doc::Proof::By(t::on_h(
            proof, tactics,
        ))))
    }

    /// A line Lean states of the whole number a term is
    /// (`Writer::slot_witness`), `∃ m : ℤ, (m : ℚ) = a/k ∧ …`, where what is
    /// asked of it is said of a number a line names for that term,
    /// `Classical.choose s1b` of `a/k ∈ ℕ`: the line at that number
    /// (`parley_witness_at`), once for each such term it opens with, and what
    /// it then says. None where it opens with no such term, or with one no
    /// number `wanted` holds is named for.
    fn at_named_numbers(
        &self,
        proof: &Printed,
        says: &Printed,
        wanted: &Printed,
    ) -> Option<LineAtNumbers> {
        let chosen = chosen_witnesses(wanted);
        let line = proof;
        let mut proof = proof.clone();
        let mut says = bare_term(says).clone();
        let mut opened = false;
        while let TermKind::Quantified {
            quant: Quant::Exists,
            letter,
            letter_ty: LeanType::Num(ty @ (Num::Int | Num::Nat)),
            guard: Some(guard),
            body,
            ..
        } = &says.kind
        {
            let Some(term) = witness_equation(guard, letter) else {
                break;
            };
            let (h, named) = chosen.iter().find_map(|h| {
                let named = self.number_named(h, line)?;
                (named.term.untyped() == term.untyped()).then_some((h, named))
            })?;
            let lemma = match ty {
                Num::Nat => "parley_witness_at_nat",
                _ => "parley_witness_at",
            };
            let number = Printed::applied(
                "Classical.choose",
                Source::Core,
                vec![h.clone()],
                LeanType::Num(*ty),
            );
            proof = Printed {
                kind: TermKind::App {
                    head: Box::new(super::super::tactics::bridge_lemma(
                        lemma,
                        BridgeModule::PowerTactics,
                    )),
                    args: [proof, number.clone(), named.equation]
                        .into_iter()
                        .map(super::super::doc::Arg::Explicit)
                        .collect(),
                    explicit: false,
                },
                ty: Some(LeanType::Prop),
            };
            let values = BTreeMap::from([(letter.clone(), number)]);
            let next = super::super::doc::forms::substituted_all(body, &values);
            says = bare_term(&next).clone();
            opened = true;
        }
        opened.then_some(LineAtNumbers { proof, says })
    }

    /// `claim`, which Lean states of `node`, with each term the citation gave
    /// as a named number (`number_rules`) the cast of an integer, as the
    /// step's proof puts it before the item is met.
    fn numbers_put(&self, node: &Node, claim: &Printed) -> Printed {
        let mut put = claim.clone();
        for rule in self.number_rules(node, &self.said_used.borrow()) {
            let Some((lean, ty)) = rule.lean.and_then(|l| Some((l.clone(), l.ty?)))
            else {
                continue;
            };
            let number = Printed::letter("w", LeanType::Num(Num::Int));
            put = with_term_put(&put, &lean, &Printed::cast(number, ty));
        }
        put
    }

    /// What is asked stated of the whole number a term is, `∃ m : ℤ, (m : ℚ)
    /// = a/k ∧ …`, of a line said of a number the step names for that term,
    /// `Classical.choose whole1`: that number and its equation, once for
    /// each such term `wanted` opens with, and the line's proof of what is
    /// then asked, `⟨Classical.choose whole1, Classical.choose_spec whole1,
    /// h⟩`. The other way of `at_named_numbers`. None where `wanted` opens
    /// with no such term, or with one no number the line holds is named for.
    fn of_named_numbers(
        &self,
        proof: &Printed,
        says: &Printed,
        wanted: &Printed,
    ) -> Option<Printed> {
        let chosen = chosen_witnesses(says);
        let mut asked = bare_term(wanted).clone();
        let mut given: Vec<Printed> = Vec::new();
        while let TermKind::Quantified {
            quant: Quant::Exists,
            letter,
            letter_ty: LeanType::Num(ty @ (Num::Int | Num::Nat)),
            guard: Some(guard),
            body,
            ..
        } = &asked.kind
        {
            let term = witness_equation(guard, letter)?;
            let (h, named) = chosen.iter().find_map(|h| {
                let named = self.number_named(h, proof)?;
                (named.term.untyped() == term.untyped()).then_some((h, named))
            })?;
            let number = Printed::applied(
                "Classical.choose",
                Source::Core,
                vec![h.clone()],
                LeanType::Num(*ty),
            );
            given.extend([number.clone(), named.equation]);
            let values = BTreeMap::from([(letter.clone(), number)]);
            asked = bare_term(&forms::substituted_all(body, &values)).clone();
        }
        if given.is_empty() {
            return None;
        }
        given.push(self.proof_meeting(proof.clone(), says, &asked)?.term());
        Some(super::super::expr::anonymous(given))
    }

    /// The proof of `wanted` from `proof` of `says` where one of the two is
    /// said of numbers lines name for terms, by the one shape the two have:
    /// a line opening with the whole number a term is, read at the number
    /// named for it (`at_named_numbers`); a claim opening so, given that
    /// number (`of_named_numbers`); a named number's order, from the line
    /// putting its term in ℕ or ℕ₀ (`named_number_order`); a claim of the
    /// numbers from a line of their terms, where no claim's proof has put
    /// the line in terms of them, each number put for its term
    /// (`line_at_named`). Declined where the shape is one of the first
    /// three and its proof does not follow; None where it is none of them
    /// and the last does not apply.
    fn named_numbers_proof(
        &self,
        proof: &Printed,
        says: &Printed,
        wanted: &Printed,
        meeting: Option<&Meeting>,
    ) -> Option<Route<Printed>> {
        let asks_named = !chosen_witnesses(wanted).is_empty();
        if asks_named && opens_with_number(bare_term(says)) {
            return Some(match self.at_named_numbers(proof, says, wanted) {
                Some(at) => self.said_proof(at.proof, at.says, wanted, meeting),
                None => Route::no("a line of whole numbers no line names a number for"),
            });
        }
        if opens_with_number(bare_term(wanted)) && !chosen_witnesses(says).is_empty() {
            return Some(match self.of_named_numbers(proof, says, wanted) {
                Some(p) => Route::Built(p),
                None => {
                    Route::no("whole numbers asked that the line names no number for")
                }
            });
        }
        if self.named_order_asked(wanted).is_some() {
            return Some(match self.named_number_order(proof, says, wanted) {
                Some(p) => Route::Built(p),
                None => Route::no("a named number's order from a line of no order"),
            });
        }
        if !asks_named || self.line_put_in_numbers(proof, wanted) {
            return None;
        }
        self.line_at_named(proof, says, wanted).map(Route::Built)
    }

    /// The proof of the line `by` names and what it says in Lean: a line or
    /// sentence the step names, one of its requires lines, or a `let` line
    /// that says it once, where the record places it. Declined for anything
    /// else.
    pub(super) fn line_proof(&self, by: &SuppliedBy) -> Route<ProofSays> {
        match by {
            SuppliedBy::Line(at) | SuppliedBy::SaidOnce(at) => self.line_says(at),
            _ => Route::no("a fact no one line says"),
        }
    }

    /// The member a membership `by` places, written as a number of type
    /// `n`: the claim's bound letter, or the term the line or the
    /// said-once walk says is in its set. Declined for any other place.
    fn member_term(&self, by: &SuppliedBy, n: Num) -> Route<Printed> {
        let fact = match by {
            SuppliedBy::Bound { letter } => {
                return Route::Built(Printed::letter(
                    super::super::names::letter(letter),
                    LeanType::Num(n),
                ))
            }
            SuppliedBy::Line(at) | SuppliedBy::SaidOnce(at) => &at.written,
            SuppliedBy::Walked(walked) => &walked.fact,
            _ => return Route::no("a member no one membership places"),
        };
        match fact.children() {
            [term, _] if fact.notation() == MEMBERSHIP => {
                self.writer.number_fixed(term, n)
            }
            _ => Route::no("a member placed by a line that is no membership"),
        }
    }

    /// The proof of a hypothesis of a cited item from where the checker
    /// found it supplied (`Cited::supplied`): the line, the sentence or
    /// the part of one the citation names or the `let` line that says it
    /// once, or the step's requires line, or what one of those implies,
    /// meeting `wanted`, the hypothesis as Lean asks it at the citation's
    /// values. Declined where no line supplies it, or the line says it
    /// otherwise than Lean asks.
    pub(super) fn supplied_proof(
        &self,
        by: &SuppliedBy,
        wanted: &Printed,
        meeting: Option<&Meeting>,
    ) -> Route<Printed> {
        // What Lean proves as it stands, whatever line supplies it.
        if let Some(p) = lean_truth(wanted) {
            return Route::Built(p);
        }
        if let SuppliedBy::Line(at) = by {
            if let Some(each) = self.sentences_asked(at, wanted, meeting) {
                return self.sentences_supplied(each);
            }
        }
        let ProofSays { proof, says } = match by {
            SuppliedBy::Line(_) | SuppliedBy::SaidOnce(_) => {
                match self.line_proof(by) {
                    Route::Built(p) => p,
                    Route::Declined(d) => return Route::Declined(d),
                }
            }
            SuppliedBy::Walked(walked) => return self.walked_proof(walked, wanted),
            // A membership a function's type or a subset carries: the one
            // applied to the other, `hH4 s8_1a`, as Mathlib's `Set.MapsTo`
            // and `⊆` each take a membership to one.
            // A "for all" line takes the member itself first, `hH6 x h_x`.
            // Turned back where the record met it from its other side.
            SuppliedBy::Through {
                carrier,
                member,
                meeting: at_member,
            } => {
                let faced = |p: Printed| match at_member {
                    Some(met) if met.turned => {
                        match super::terms::turned_at(p, wanted, &met.turns) {
                            Some(p) => Route::Built(p),
                            None => Route::no("a line turned where no lemma turns it"),
                        }
                    }
                    _ => Route::Built(p),
                };
                let ProofSays { proof: c, says } = match self.line_proof(carrier) {
                    Route::Built(p) => p,
                    Route::Declined(d) => return Route::Declined(d),
                };
                // A "for all" over a type, `∀ x : ℝ, …`, takes the member
                // alone: Lean's type holds what its membership says.
                if let super::super::doc::TermKind::Quantified {
                    quant: super::super::doc::Quant::ForAll,
                    letter_ty: LeanType::Num(n),
                    guard: None,
                    ..
                } = &bare_term(&says).kind
                {
                    return match self.member_term(member, *n) {
                        Route::Built(x) => faced(applied_to(c, x)),
                        declined => declined,
                    };
                }
                let (m, m_says) = match &**member {
                    SuppliedBy::Bound { letter } => (bound_proof(letter), None),
                    other => match self.line_proof(other) {
                        Route::Built(ProofSays { proof: m, says: s }) => (m, Some(s)),
                        Route::Declined(d) => return Route::Declined(d),
                    },
                };
                // A range Lean writes as a `Finset` where it is counted over
                // and as a `Set` in a subset or a function's type: a
                // membership crosses between the two by `Finset.mem_Icc`,
                // each the bounds alike.
                let crossed = |p: Printed,
                               from: Option<&Printed>,
                               to: Option<&Printed>| {
                    let way = match (from.and_then(range_head), to.and_then(range_head))
                    {
                        (Some("Finset.Icc"), Some("Set.Icc")) => "mp",
                        (Some("Set.Icc"), Some("Finset.Icc")) => "mpr",
                        _ => return p,
                    };
                    applied_to(
                        fields(super::super::tactics::lemma("Finset.mem_Icc"), &[way]),
                        p,
                    )
                };
                let (small, big) =
                    sets_carried(&says).map(|s| (s.from, s.into)).unzip();
                let m = crossed(m, m_says.as_ref(), small.as_ref());
                let c = match small {
                    Some(_) => {
                        return Route::Built(crossed(
                            applied_to(c, m),
                            big.as_ref(),
                            Some(wanted),
                        ))
                    }
                    None => c,
                };
                return match &bare_term(&says).kind {
                    super::super::doc::TermKind::Quantified {
                        quant: super::super::doc::Quant::ForAll,
                        letter_ty,
                        ..
                    } => {
                        let SuppliedBy::Bound { letter } = &**member else {
                            return Route::no(
                                "a \"for all\" line at a member a line names",
                            );
                        };
                        let x = Printed::letter(
                            super::super::names::letter(letter),
                            letter_ty.clone(),
                        );
                        faced(applied_to(applied_to(c, x), m))
                    }
                    _ => Route::Built(applied_to(c, m)),
                };
            }
            // The membership the claim's own "for all" gives, which Lean
            // introduces with the letter (`peel`).
            SuppliedBy::Bound { letter } => return Route::Built(bound_proof(letter)),
            // An equation the same on both sides once the identity elements
            // the checker dropped are dropped (`identity_lemma`).
            SuppliedBy::Identity(met) if met.reads_out_define() => {
                // Its two sides one once the defines the checker read out
                // are (`Meeting::read_outs`), `s = (a + b)/2` of s := (a +
                // b)/2: each rewritten by the equation its `set` gives, then
                // each flip as below, after which the two are one.
                if met.drops_identity() {
                    return Route::no(
                        "an equation met through a define with an identity element dropped",
                    );
                }
                let values = self.set_values();
                let mut names: Vec<String> = Vec::new();
                for read_out in met.read_outs() {
                    let name = &read_out.unfold.name;
                    let Some(v) = values.get(&super::super::names::letter(name)) else {
                        return Route::no(
                            "an equation met through a define the proof does not set",
                        );
                    };
                    if !names.contains(&v.equation) {
                        names.push(v.equation.clone());
                    }
                }
                let Some(flips) = super::terms::flip_rewrites(
                    &self.writer,
                    &met.flips,
                    super::terms::Toward::FromFirst,
                ) else {
                    return Route::no(
                        "an equation met through a define in an order no lemma turns",
                    );
                };
                let rules = names
                    .iter()
                    .map(|n| t::hyp(n))
                    .chain(flips)
                    .map(t::forwards)
                    .collect();
                return Route::Built(t::by_term(super::super::doc::Proof::By(
                    t::call("rw", vec![TacticArg::Rules(rules)]),
                )));
            }
            SuppliedBy::Identity(met) => {
                // Its two sides alike but for the order of the parts of a
                // notation that stands in no order, |CA| beside |AC|: the
                // left side turned to the right's by exact instances of the
                // notation's swap lemmas, after which the two are one.
                let turned = met
                    .flips
                    .iter()
                    .any(|f| super::terms::turns_notation(&self.writer, &f.notation));
                if !met.drops_identity() && turned {
                    if let super::super::doc::TermKind::Infix { op, .. } =
                        &unparenthesized(wanted).kind
                    {
                        // The checker met the left side with the right
                        // (`Known::alike_how`), so each flip's term is the
                        // left side's, which the rewrite takes to the right's.
                        let rewrites = super::terms::flip_rewrites(
                            &self.writer,
                            &met.flips,
                            super::terms::Toward::FromFirst,
                        )
                        .unwrap_or_default();
                        if op.symbol == "=" && !rewrites.is_empty() {
                            return Route::Built(t::by_term(
                                super::super::doc::Proof::By(t::call(
                                    "rw",
                                    vec![TacticArg::Rules(
                                        rewrites.into_iter().map(t::forwards).collect(),
                                    )],
                                )),
                            ));
                        }
                    }
                }
                if !met.drops_identity() {
                    return Route::Built(super::super::sets::identity_proof(wanted));
                }
                let mut rules: Vec<&'static str> = Vec::new();
                for d in met.identities() {
                    let Some(rule) = identity_lemma(d) else {
                        return Route::no(
                            "an identity element dropped that no lemma names",
                        );
                    };
                    if !rules.contains(&rule) {
                        rules.push(rule);
                    }
                }
                return Route::Built(super::super::tactics::by_term(
                    super::super::doc::Proof::By(super::super::tactics::simp_only(
                        false,
                        None,
                        rules
                            .into_iter()
                            .map(|r| {
                                super::super::tactics::forwards(
                                    super::super::tactics::lemma(r),
                                )
                            })
                            .collect(),
                        None,
                    )),
                ));
            }
            // An "and" part by part, each from where it stands.
            SuppliedBy::Parts(parts) => {
                let asked = conjoined_parts(wanted);
                // A part Lean's types make true, `r ∈ ℤ`, is none of those
                // it asks, where it asks fewer than the page.
                let stated: Vec<&SuppliedPart> = parts
                    .iter()
                    .filter(|p| {
                        asked.len() == parts.len()
                            || !self
                                .writer
                                .formula(&p.fact)
                                .built()
                                .is_some_and(|f| f.is_truth())
                    })
                    .collect();
                // A part whose phrase Lean writes out as an "and" of its own
                // is one part of the page's, x cuts a to b into n pieces:
                // the parts as the page joins them, each whole.
                if asked.len() > stated.len() {
                    let whole = joined_from_left(wanted, stated.len());
                    let mut proof: Option<Printed> = None;
                    for (part, by) in whole.into_iter().flatten().zip(&stated) {
                        let made = match self.supplied_proof(
                            &by.by,
                            &part,
                            by.meeting.as_ref(),
                        ) {
                            Route::Built(p) => p,
                            Route::Declined(d) => return Route::Declined(d),
                        };
                        proof = Some(match proof {
                            Some(left) => {
                                super::super::expr::anonymous(vec![left, made])
                            }
                            None => made,
                        });
                    }
                    if let Some(proof) = proof {
                        return Route::Built(proof);
                    }
                }
                if asked.len() != stated.len() {
                    return Route::no("an \"and\" Lean joins otherwise than the page");
                }
                let mut proofs = Vec::new();
                for (part, by) in asked.iter().zip(stated) {
                    // Each part met as the record met it.
                    match self.supplied_proof(&by.by, part, by.meeting.as_ref()) {
                        Route::Built(p) => proofs.push(p),
                        Route::Declined(d) => return Route::Declined(d),
                    }
                }
                return match proofs_nested(wanted, &mut proofs.into_iter()) {
                    Some(p) => Route::Built(p),
                    None => Route::no("an \"and\" of fewer parts than its sides"),
                };
            }
            // Numerals alone decide it.
            SuppliedBy::Numerals { .. } => {
                return Route::Built(super::conversions::norm_num_term())
            }
            // An "or" from the side the checker found supplied.
            SuppliedBy::Either { side, by } => {
                let TermKind::Infix { op, lhs, rhs } = &bare_term(wanted).kind else {
                    return Route::no("an \"or\" Lean writes as no infix");
                };
                if op.symbol != "∨" {
                    return Route::no("an \"or\" Lean writes otherwise");
                }
                let (part, intro) = match side {
                    OrSide::Left => (&**lhs, "Or.inl"),
                    OrSide::Right => (&**rhs, "Or.inr"),
                };
                return self
                    .supplied_proof(by, part, None)
                    .map(|p| applied_to(t::lemma(intro), p));
            }
            // Lean's types carry a rule's type, into a set of matrices too,
            // which is the whole type `Matrix`, and a function's type over a
            // part of its domain, or over a set its values are said on, is a
            // guard over the whole type, each of which `lean_truth` proves
            // above where Lean asks it at all.
            SuppliedBy::Pointwise(_)
            | SuppliedBy::MatrixPointwise(_)
            | SuppliedBy::OnAPart { .. }
            | SuppliedBy::DefinedValues { .. }
            | SuppliedBy::Unstated => return Route::no("no line states it"),
        };
        self.said_proof(proof, says, wanted, meeting)
    }

    /// Each sentence of the line at `at` with the part of `wanted` it gives,
    /// where the line's sentences together are what is asked
    /// (`FirstAt::sentence` None) and met as written but for a spelling, `n²`
    /// for `n^2`, a bound letter, or equations turned, each in its sentence.
    /// None of any other place, or where `wanted` joins another number of
    /// parts.
    fn sentences_asked(
        &self,
        at: &FirstAt,
        wanted: &Printed,
        meeting: Option<&Meeting>,
    ) -> Option<Vec<SentenceAsked>> {
        let whole = at.sentence.is_none() && at.implied.is_none() && at.pair.is_none();
        let apart = |m: &Meeting| {
            let turned = m.turned && !m.turned_only();
            turned || m.permuted || m.drops_identity() || m.reads_out_define()
        };
        if !whole || meeting.is_some_and(apart) {
            return None;
        }
        let count = self.written_sentences(&at.line);
        let lines = self.trees.get(&at.line)?;
        if count < 2 {
            return None;
        }
        let parts = joined_from_left(wanted, count)?;
        // Those of the line's turns that stand in sentence `k` of the "and".
        let met = |k: usize| -> Option<Meeting> {
            let mut prefix = vec![0; count - 1 - k];
            if k > 0 {
                prefix.push(1);
            }
            let turns: Vec<Vec<usize>> = meeting?
                .turns
                .iter()
                .filter_map(|turn| turn.strip_prefix(prefix.as_slice()))
                .map(<[usize]>::to_vec)
                .collect();
            (!turns.is_empty()).then(|| Meeting {
                turned: true,
                turns,
                ..Meeting::default()
            })
        };
        Some(
            parts
                .into_iter()
                .enumerate()
                .map(|(k, asked)| SentenceAsked {
                    asked,
                    said: lines.iter().find(|s| s.at == k).map(LineSentence::cited),
                    met: met(k),
                })
                .collect(),
        )
    }

    /// The proof of the "and" of what is asked of each sentence of a line,
    /// nested from the left as the page joins them, each from its sentence.
    fn sentences_supplied(&self, each: Vec<SentenceAsked>) -> Route<Printed> {
        let mut proof: Option<Printed> = None;
        for SentenceAsked { asked, said, met } in each {
            let part = match (lean_truth(&asked), said) {
                (Some(p), _) => p,
                (None, Some(said)) => {
                    let says = match self.line_statement(&said) {
                        Route::Built(s) => s,
                        Route::Declined(d) => return Route::Declined(d),
                    };
                    match self.said_proof(said.proof, says, &asked, met.as_ref()) {
                        Route::Built(p) => p,
                        Route::Declined(d) => return Route::Declined(d),
                    }
                }
                (None, None) => {
                    return Route::no("a sentence Lean's types say, asked as a fact")
                }
            };
            proof = Some(match proof {
                Some(left) => super::super::expr::anonymous(vec![left, part]),
                None => part,
            });
        }
        match proof {
            Some(p) => Route::Built(p),
            None => Route::no("a line of no sentences"),
        }
    }

    /// `⟨left, right⟩`, each side of `wanted`, an "and", from that side of
    /// `says` (`said_proof`), where some part of the two stands in another
    /// type. None where either is no "and", their parts differ in number,
    /// or every part is in one type with its own.
    pub(super) fn parts_apart(
        &self,
        proof: &Printed,
        says: &Printed,
        wanted: &Printed,
    ) -> Option<Printed> {
        let (said, asked) = (conjoined_parts(says), conjoined_parts(wanted));
        if said.len() < 2
            || said.len() != asked.len()
            || !said
                .iter()
                .zip(&asked)
                .any(|(s, a)| forms::relation_types_apart(s, a))
        {
            return None;
        }
        let AndSides {
            left: sl,
            right: sr,
        } = and_sides(says)?;
        let AndSides {
            left: wl,
            right: wr,
        } = and_sides(wanted)?;
        // A proof listed part by part, `⟨h1, h2, h3⟩`, gives its first and
        // the rest; any other, its projections.
        let (pl, pr) = match &unparenthesized(proof).kind {
            TermKind::Listed { items, .. } if items.len() == said.len() => {
                let rest = match &items[1..] {
                    [one] => one.clone(),
                    more => super::super::expr::anonymous(more.to_vec()),
                };
                (items[0].clone(), rest)
            }
            _ => (fields(proof.clone(), &["1"]), fields(proof.clone(), &["2"])),
        };
        let left = self.said_proof(pl, sl, &wl, None).built()?;
        let right = self.said_proof(pr, sr, &wr, None).built()?;
        Some(super::super::expr::anonymous(vec![left, right]))
    }

    /// The proof of `wanted` from `proof` of `says`, the line that supplies
    /// it, met as the checker met them (`meeting`). Every record of a line
    /// meeting what is asked of it holds the line as the second tree
    /// (`Supplied::meeting`, `First::meeting`, `Condition::meeting`,
    /// `CheckedTheorem::link_meetings`), and so does `meeting`. An "and"
    /// whose parts stand in different types, `1 + 1/(N : ℚ) ≠ 1 ∧ |1 + 1/(N
    /// : ℝ) − 1| < p` for the same in ℝ, is met part by part.
    pub(super) fn said_proof(
        &self,
        proof: Printed,
        says: Printed,
        wanted: &Printed,
        meeting: Option<&Meeting>,
    ) -> Route<Printed> {
        // What an item asks with a letter the citation gives no value, which
        // Lean takes from the line: `Set.MapsTo F A {_}` from `Set.MapsTo F
        // A {B}`.
        if forms::fills(&says, wanted) {
            return Route::Built(proof);
        }
        if let Some(p) = self.parts_apart(&proof, &says, wanted) {
            return Route::Built(p);
        }
        // One of the permutations of X, for a function held to X that is one.
        if forms::permutation_held(&says, wanted) {
            return Route::Built(applied_to(
                t::bridge_lemma(
                    "LeanBridges.Groups.permutation_held",
                    doc::bridges::BridgeModule::Groups,
                ),
                proof,
            ));
        }
        // A function said held to its domain by the one and not the other,
        // whose values Lean types on the one side alone.
        if forms::alike_once_held(&says, wanted) {
            return Route::Built(t::by_term(doc::Proof::By(t::reads_held(proof))));
        }
        // A line of numerals and functions of them alone for a statement of
        // the same in another type or turned, `(0 ^ 2 : ℤ) = 0` for `0 ^ 2
        // = 0` in ℝ, `abs (0 − 1) < 1/2`: the line put in the goal and the
        // whole worked out, which holds whether the line is true or, in a
        // contradiction, false. Only where Lean meets the two no other way
        // (`forms::meets`): a line it reads as the statement, turned, or
        // across a cast is cited so.
        let met = super::super::doc::forms::meets(&says, wanted, &self.set_values())
            .is_some();
        if no_letter(&says) && no_letter(wanted) && !met {
            return Route::Built(t::by_term(super::super::doc::Proof::By(t::on_h(
                &proof,
                vec![
                    t::call("revert", vec![TacticArg::Term(t::hyp(HELD))]),
                    t::call("norm_num", vec![]),
                ],
            ))));
        }
        // How the line met the hypothesis, where the checker met them
        // otherwise than as written (`Supplied::meeting`): a listed set's
        // members in another order (`reordered`); the sides turned, the
        // identity elements dropped (`met_proof`).
        if let Some(met) =
            meeting.filter(|m| m.permuted || m.turned || m.drops_identity())
        {
            // Turned and nothing else, and asked of a number a line names, or
            // of two pairs in another type: the line turned, and then read at
            // that number, or taken apart, as any line is. A respelling, `n²`
            // for `n^2`, and a define read out, `f(j)` for the pair its rule
            // gives, are the page's alone, which a line met as written is
            // read through as well (`maps_opened`).
            let pairs = pair_equation(wanted)
                && forms::relation_types_apart(&forms::turned_statement(&says), wanted);
            let turned_alone = met.clone().without_read_outs().turned_only();
            if turned_alone && (pairs || !chosen_witnesses(wanted).is_empty()) {
                return match super::terms::turned_at(proof, &says, &met.turns) {
                    Some(turned) => {
                        let says = forms::turned_statement_at(&says, &met.turns);
                        self.said_proof(turned, says, wanted, None)
                    }
                    None => Route::no("a line turned where no lemma turns it"),
                };
            }
            if met.permuted_only()
                && super::terms::permuted_only_listed(&self.writer, met)
            {
                let equation = relation_symbol(wanted) == Some("=");
                return Route::Built(super::super::tactics::by_term(
                    super::super::doc::Proof::By(reordered(&proof, equation)),
                ));
            }
            return match self.met_proof(proof, &says, wanted, met, Tree::Second) {
                Some(p) => Route::Built(p.term()),
                None => Route::no("a line met otherwise than one tactic takes"),
            };
        }
        // A membership Lean writes as the number it is with what the
        // number system asks of it, `∃ m : ℤ, 0 ≤ m ∧ (m : ℤ) = N` of N ∈
        // ℕ₀, from a line saying what is asked, `0 ≤ N`: `⟨N, h, rfl⟩`.
        if let (Some(member), None) = (number_member(wanted), number_member(&says)) {
            return match self.proof_meeting(proof, &says, &member.asked) {
                Some(p) => Route::Built(super::super::expr::anonymous(vec![
                    member.witness,
                    p.term(),
                    Printed::constant(
                        "rfl",
                        super::super::doc::Source::Core,
                        super::super::doc::LeanType::Prop,
                    ),
                ])),
                None => Route::no("a line that does not say what a membership asks"),
            };
        }
        if let Some(route) = self.named_numbers_proof(&proof, &says, wanted, meeting) {
            return route;
        }
        // A number a line names, `Classical.choose r29_1` of `∃ m : ℤ, 0 ≤ m
        // ∧ (m : ℝ) = k^(n − 1) mod n`, asked of that line itself: what it
        // says of the number besides its equation, `0 ≤ m` or `m ∈
        // Finset.Icc a b`, its spec's other part.
        let chosen = chosen_witnesses(wanted);
        if let Some(h) = chosen.iter().find(|h| h.untyped() == proof.untyped()) {
            return match self.said_line_of(h).and_then(|l| l.besides()) {
                Some(p) => Route::Built(p),
                None => Route::no("a number's own line asked for more than it says"),
            };
        }
        // A line in another type than Lean asks, `(10^(k + 1) : ℤ) > 0` for
        // `0 < (10^(k + 1) : ℚ)`, is taken across by `exact_mod_cast`, where
        // the cast table says `norm_cast` moves a cast of the two types
        // through the relation, every cast of what Lean asks moves, and the
        // two are alike but for their casts. `exact_mod_cast` compares the
        // relations as written, so a line saying `>` where Lean asks `<` is
        // turned first (`gt_iff_lt`). A fact of ℚ is taken to ℝ by ℚ's cast
        // lemmas (`rat_to_real`), whatever its relation: `exact_mod_cast`
        // writes a power of a numeral as a cast of ℕ, `3 ^ k.toNat`, and
        // then leaves the fact in ℚ and the goal in ℝ, and does not take a
        // fact of numerals across, `(0 : ℚ) ≤ 3^m` for `(0 : ℝ) ≤ 3^m`. A
        // fact of numerals alone never gets here (`lean_truth`).
        if forms::relation_types_apart(&says, wanted) {
            let by_norm_cast = forms::relation_type(wanted).is_some_and(|to| {
                super::super::casts::norm_cast_lifts_relation(&says, &to)
            }) && super::super::casts::norm_cast_moves_all(wanted);
            let rational_to_real = forms::relation_type(&says)
                == Some(LeanType::Num(Num::Rat))
                && forms::relation_type(wanted) == Some(LeanType::Num(Num::Real));
            let lifts = rational_to_real || by_norm_cast;
            // A cited line the step's proof puts in terms of the numbers
            // lines name before the citation (`proof_of`), 5.5.2's
            // `mod(a^(p − 2), p) < p` in ℝ as `c < p`, says what is asked
            // of that number once its casts are moved.
            if !lifts && self.line_put_in_numbers(&proof, wanted) {
                return Route::Built(super::super::tactics::by_term(
                    super::super::doc::Proof::By(
                        super::super::tactics::exact_mod_cast(proof),
                    ),
                ));
            }
            // A line in a wider type, `e = 2 * (b : ℝ)` with e a `set` of
            // `(a : ℝ) + 1`, for `a + 1 = 2 * b` in ℤ: alike but for casts
            // once each `set` letter is its value (`Meets::Casts`), taken
            // down by `exact_mod_cast` after those values are put in.
            let narrower = matches!(
                (forms::relation_type(&says), forms::relation_type(wanted)),
                (Some(LeanType::Num(from)), Some(LeanType::Num(to))) if to < from
            );
            if !lifts && narrower {
                if let Some(forms::Meets::Casts { through, .. }) =
                    forms::meets(&says, wanted, &self.set_values())
                {
                    let mut steps = Vec::new();
                    if !through.is_empty() {
                        steps.push(t::simp_only(
                            false,
                            None,
                            through.iter().map(|e| t::forwards(t::hyp(e))).collect(),
                            Some(t::at_h(false)),
                        ));
                    }
                    steps.push(t::exact_mod_cast(t::hyp(HELD)));
                    return Route::Built(t::by_term(super::super::doc::Proof::By(
                        t::on_h(&proof, steps),
                    )));
                }
            }
            // A membership of a listed set, `(1 : ℤ) ∈ {1, 2}` for `(1 : ℝ) ∈
            // {1, 2}`: both read as the members' equations they say, which
            // `exact_mod_cast` takes across.
            if !lifts && listed_membership(&says) && listed_membership(wanted) {
                let lemmas = || {
                    vec![
                        t::forwards(t::lemma("Set.mem_insert_iff")),
                        t::forwards(t::lemma("Set.mem_singleton_iff")),
                    ]
                };
                return Route::Built(t::by_term(super::super::doc::Proof::By(
                    t::on_h(
                        &proof,
                        vec![
                            t::simp_only(false, None, lemmas(), Some(t::at_h(true))),
                            t::exact_mod_cast(t::hyp(HELD)),
                        ],
                    ),
                )));
            }
            // Two pairs equal in other types, `((a, b) : ℝ × ℝ) = (c, d)` for
            // the pairs in ℂ × ℂ: each taken apart into its coordinates'
            // equations, which `exact_mod_cast` takes across; `norm_cast`
            // moves no cast through a pair. A line of a `set` map whose
            // values are pairs, `f i = f j` of f's rule `fun i => (L i, M
            // i)`, is that map's equation put in first (`maps_opened`).
            let opened = forms::maps_opened(&says, &self.set_values())
                .filter(|o| pair_equation(&o.says));
            if (pair_equation(&says) || opened.is_some()) && pair_equation(wanted) {
                let mut rules: Vec<_> = opened
                    .iter()
                    .flat_map(|o| o.equations.iter().map(|e| t::forwards(t::hyp(e))))
                    .collect();
                rules.push(t::forwards(t::lemma("Prod.mk.injEq")));
                let apart =
                    || t::simp_only(false, None, rules.clone(), Some(t::at_h(true)));
                return Route::Built(t::by_term(super::super::doc::Proof::By(
                    t::on_h(&proof, vec![apart(), t::exact_mod_cast(t::hyp(HELD))]),
                )));
            }
            if let (false, Some(by)) =
                (lifts, self.roots_crossed(&proof, &says, wanted))
            {
                return Route::Built(t::by_term(doc::Proof::By(by)));
            }
            if !lifts {
                return Route::no("a line in another type no cast takes across");
            }
            let turn = order_turn(&says, wanted);
            let faced = turn.as_ref().map_or(says.clone(), |t| t.faced.clone());
            if forms::meets(&faced, wanted, &self.set_values()).is_none() {
                return Route::no("a line in another type that does not meet it");
            }
            let proof = match turn {
                Some(t) => turned_order(t.lemma, proof),
                None => proof,
            };
            // ℚ's order is taken to ℝ's by ℚ's own cast lemmas
            // (`rat_to_real`), which `norm_cast` does not do.
            if rational_to_real {
                return match rat_to_real(proof, &faced, wanted.clone()) {
                    Some(p) => Route::Built(p),
                    None => Route::no("a relation of ℚ with no cast lemma to ℝ"),
                };
            }
            return Route::Built(super::super::tactics::by_term(
                super::super::doc::Proof::By(super::super::tactics::exact_mod_cast(
                    proof,
                )),
            ));
        }
        // One whose type is known on one side alone is not known to meet it.
        if !forms::relation_types_agree(&says, wanted) {
            return Route::no("a line whose type is known on one side alone");
        }
        if let Some(p) = self.proof_meeting(proof.clone(), &says, wanted) {
            return Route::Built(p.term());
        }
        // A line whose statement and the one wanted are alike as `norm_cast`
        // leaves them, every cast of both one it moves
        // (`casts::norm_cast_form`): the line `|x − a| > 0` beside a
        // complex item's `‖(x : ℂ) - (a : ℂ)‖ > 0`, `exact_mod_cast`.
        // An order written facing the other way is the line turned first.
        let by_norm_cast = super::super::casts::norm_cast_moves_all(&says)
            && super::super::casts::norm_cast_moves_all(wanted);
        let turn = order_turn(&says, wanted);
        let faced = turn.as_ref().map_or(says.clone(), |t| t.faced.clone());
        let formed = super::super::doc::forms::alike_once_set(
            &super::super::casts::norm_cast_form(&faced),
            &super::super::casts::norm_cast_form(wanted),
            &self.set_values(),
        );
        // One set Lean writes two ways in the line and what is asked, the
        // domain of functions combined at each point as the common part of
        // theirs, `D ∩ D`, beside the set an item's letter is typed on, `D`:
        // the lemmas of `forms::one_once_intersected` take both to the one
        // form.
        let once = forms::one_once_intersected(&says, wanted);
        if let Some(rules) = once.filter(|_| !(by_norm_cast && formed)) {
            return Route::Built(t::by_term(doc::Proof::By(t::simpa_only(
                rules, proof,
            ))));
        }
        if !(by_norm_cast && formed) {
            return Route::no("a line that does not meet it");
        }
        // A relation under a "for all" in another type is taken across there
        // (`casts_under`).
        if forms::relations_inside_apart(&faced, wanted) {
            return match self.casts_under(proof, &says, wanted) {
                Some(p) => Route::Built(p),
                None => Route::no("a line in another type under its \"for all\""),
            };
        }
        let proof = match turn {
            Some(t) => turned_order(t.lemma, proof),
            None => proof,
        };
        Route::Built(t::by_term(super::super::doc::Proof::By(t::exact_mod_cast(
            proof,
        ))))
    }

    /// `wanted` with each number the step names as an integer's `toNat`,
    /// cast back, written as the integer, and the rewrites by the names'
    /// own equations that turn the one into the other (`SaidInteger::back`).
    /// None where `wanted` holds no such number, or one the step does not
    /// name so.
    pub(super) fn put_back(&self, wanted: &Printed) -> Option<PutBack> {
        let mut integers = Vec::new();
        let left = to_nat_casts_removed(wanted, &mut integers);
        if integers.is_empty() {
            return None;
        }
        let mut rules = Vec::new();
        for u in &integers {
            let back = self.writer.integers.iter().find_map(|s| {
                let value = s.value.as_ref()?;
                let super::super::doc::TermKind::ToNat(inner) =
                    &unparenthesized(value).kind
                else {
                    return None;
                };
                (bare_term(inner).untyped() == bare_term(u).untyped())
                    .then(|| s.back.clone())
                    .flatten()
            })?;
            rules.push(super::super::tactics::forwards(back));
        }
        Some(PutBack {
            left,
            integers,
            rules,
        })
    }

    /// Whether the line `proof` proves is one the step's proof rewrites in
    /// terms of the numbers lines name before it writes the citation
    /// (`proof_of`): the claim being written has a term such a line names
    /// (`specs_in`), `wanted` asks of that number, and the line is not
    /// one that gives a number, which is left as it is.
    pub(super) fn line_put_in_numbers(
        &self,
        proof: &Printed,
        wanted: &Printed,
    ) -> bool {
        let claim = self.claim_now.borrow();
        let Some(claim) = claim.as_ref() else {
            return false;
        };
        let used = self.said_used.borrow();
        if self.specs_in(claim, &used).is_empty() {
            return false;
        }
        let chosen = chosen_witnesses(wanted);
        // A number written out (`SaidLine::value`) is asked where `wanted`
        // writes it.
        let parts: Vec<Printed> = wanted
            .walk()
            .into_iter()
            .map(forms::ascriptions_dropped)
            .collect();
        let asks_named = used.iter().any(|u| match &u.line.value {
            Some(v) => parts.contains(&forms::ascriptions_dropped(v)),
            None => chosen.iter().any(|h| h.untyped() == u.line.proof.untyped()),
        });
        let gives = used
            .iter()
            .any(|u| u.line.proof.untyped() == proof.untyped());
        asks_named && !gives
    }

    /// The proof of `wanted` from `proof` of `says` where the two open with
    /// the same "for all"s and "if"s, the conditions alike, and the last
    /// statements differ only by casts (`forms::opened_alike`,
    /// `Meets::Casts`): `intro k h_1; exact_mod_cast hyp k h_1`. None for any
    /// other two.
    pub(super) fn casts_under(
        &self,
        proof: Printed,
        says: &Printed,
        wanted: &Printed,
    ) -> Option<Printed> {
        let values = self.set_values();
        let opened = forms::opened_alike(says, wanted, &values);
        let cast = matches!(
            forms::meets(&opened.given, &opened.line, &values),
            Some(forms::Meets::Casts { .. })
        );
        if opened.openings.is_empty() || !cast {
            return None;
        }
        let mut intros: Vec<String> = Vec::new();
        let mut applied = proof;
        for opening in &opened.openings {
            let hypothesis = match opening {
                forms::Opening::Letter {
                    letter,
                    ty,
                    guarded,
                } => {
                    intros.push(letter.clone());
                    applied = applied_to(applied, Printed::letter(letter, ty.clone()));
                    guarded.then(|| format!("h_{letter}"))
                }
                forms::Opening::Condition => Some(format!("h_{}", intros.len() + 1)),
            };
            if let Some(h) = hypothesis {
                intros.push(h.clone());
                applied = applied_to(applied, t::hyp(&h));
            }
        }
        let (s, w) = (opened.given, opened.line);
        // A relation of ℚ for the same of ℝ, which `norm_cast` does not take
        // up, the line holding no cast to ℝ: by the relation's lemma at ℝ,
        // ℚ's casts pushed down to the letters and numerals, and the two
        // then met by pushing the casts left in both alike.
        if rat_crossing(&s, &w) {
            let lifted = rat_lifted(applied, &s)?;
            return Some(t::by_term(super::super::doc::Proof::By(Tactic::Seq(vec![
                Tactic::Intro(intros),
                Tactic::Exact(lifted),
            ]))));
        }
        Some(t::by_term(super::super::doc::Proof::By(Tactic::Seq(vec![
            Tactic::Intro(intros),
            t::exact_mod_cast(applied),
        ]))))
    }

    /// The proof that the value an instantiation gives `letter` is in its
    /// domain, from where the checker found that supplied
    /// (`Instantiated::guards`), the membership as Lean writes it; None
    /// where no line supplies it, or the line says it otherwise than Lean
    /// asks.
    pub(super) fn value_guard(
        &self,
        recorded: &Instantiated,
        letter: &str,
    ) -> Option<Printed> {
        let g = recorded.guards.iter().find(|g| g.letter == letter)?;
        // The claim's own membership, whatever Lean writes it as.
        if let SuppliedBy::Bound { letter } = &g.by {
            return Some(bound_proof(letter));
        }
        let wanted = self.writer.formula(&g.written).built()?;
        self.supplied_proof(&g.by, &wanted, None).built()
    }

    /// Puts what ends a block, a part or a theorem at `depth`: its last
    /// step's proof in place of the step's `have`, where the step says what
    /// is owed as written and its `have` is the last line there; else the
    /// closing tactic, `exact` of that step's name among them.
    pub(super) fn close(
        &mut self,
        depth: usize,
        closing: Closing,
        page_line: usize,
        spot: Spot,
    ) {
        match closing {
            Closing::Closed => {}
            Closing::Last(name) => {
                if !self.last_proves_goal(depth, &name) {
                    self.push_at(
                        depth,
                        Tactic::Exact(super::super::tactics::hyp(&name)),
                        page_line,
                        spot,
                    );
                }
            }
            Closing::Tactic(t) => self.push_at(depth, *t, page_line, spot),
        }
    }

    /// Where the last line at `depth` is the `have` naming `name`, its proof
    /// put in its place as what proves the goal: a term by `exact`, a
    /// tactic as it is, and the lines of a block one level out. False where
    /// that line is anything else.
    pub(super) fn last_proves_goal(&mut self, depth: usize, name: &str) -> bool {
        let Some(k) = self.lines.iter().rposition(|l| l.depth <= depth) else {
            return false;
        };
        if self.lines[k].depth != depth {
            return false;
        }
        let Tactic::Have {
            name: had, proof, ..
        } = &self.lines[k].tactic
        else {
            return false;
        };
        if had != name {
            return false;
        }
        let origin = self.lines[k].origin.clone();
        let proof = (**proof).clone();
        match proof {
            super::super::doc::Proof::Term(t) => {
                self.lines[k].tactic = Tactic::Exact(t)
            }
            super::super::doc::Proof::By(t) => self.lines[k].tactic = t,
            super::super::doc::Proof::Block(ts) => {
                for l in &mut self.lines[k + 1..] {
                    l.depth -= 1;
                }
                let inline = ts.into_iter().map(|tactic| ProofLine {
                    depth,
                    tactic,
                    origin: origin.clone(),
                });
                self.lines.splice(k..=k, inline);
            }
        }
        true
    }

    /// A define's name given its value, `set! b : G := a⁻¹ with hD1`: the
    /// letter of its type, and the line's equation, b = a⁻¹, by its label.
    pub(super) fn name_value(
        &mut self,
        d: usize,
        name: &str,
        ty: LetterType,
        value: Printed,
        body: Node,
        depth: usize,
    ) {
        let line = &self.thm.defines[d];
        let label = line_name(&line.label);
        let (at, page_label) = (line.line, line.label.clone());
        let letter_name = super::super::names::letter(name);
        let is_set = matches!(ty.lean_type(), super::super::doc::LeanType::Set(_));
        self.push_at(
            depth,
            Tactic::Set {
                name: letter_name.clone(),
                ty: ty.lean_type(),
                value,
                with: label.clone(),
                folds: false,
            },
            at,
            Spot::Statement,
        );
        // A set the define names that is finite, U of a set-builder within
        // 𝒫{1, …, n}, is said finite at once, with the proof why it is gives
        // (`finite_proof`): Lean's tactics see the letter and not its value.
        let made_finite = match is_set {
            true => self.finite_proof(&body),
            false => None,
        };
        if let Some(made_finite) = made_finite {
            let says = Printed {
                kind: super::super::doc::TermKind::Field {
                    inner: Box::new(t::hyp(&letter_name)),
                    field: "Finite".to_string(),
                },
                ty: Some(super::super::doc::LeanType::Prop),
            };
            let proof = super::super::doc::Proof::By(Tactic::Seq(vec![
                t::call("rw", vec![t::rules(vec![t::hyp(&label)])]),
                Tactic::Exact(made_finite),
            ]));
            let finite = format!("{label}_finite");
            self.finite_defined.insert(name.to_string(), finite.clone());
            self.push_at(
                depth,
                Tactic::Have {
                    name: finite,
                    says,
                    proof: Box::new(proof),
                },
                at,
                Spot::Statement,
            );
        }
        self.writer.letters.insert(name.to_string(), ty);
        let letter = Node::name(body.sort().clone(), name);
        let equation = Node::of(EQUALS, Sort::of("formula"), vec![letter, body]);
        self.named.insert(page_label.clone(), vec![label.clone()]);
        self.trees
            .insert(page_label, vec![LineSentence::only(equation, label)]);
    }

    /// The fact a define of a kind says of its value, `gcd(t, w) ∈ ℕ` of
    /// `let n = gcd(t, w), a positive integer`, as Lean writes it, and its
    /// proof by the define's reason; `trivial` where Lean's types give it,
    /// `True` of `let x = a(j + 1), a real number`.
    pub(super) fn kind_shown(&self, d: usize) -> Route<KindShown> {
        let (fact, says) = match self.kind_fact(d) {
            Route::Built(f) => f,
            Route::Declined(why) => return Route::Declined(why),
        };
        let proof = match says.is_truth() {
            true => super::super::doc::Proof::Term(Printed::constant(
                "trivial",
                super::super::doc::Source::Core,
                super::super::doc::LeanType::Prop,
            )),
            false => match self.kind_proof(d, &fact) {
                Route::Built(p) => p,
                Route::Declined(why) => return Route::Declined(why),
            },
        };
        Route::Built(KindShown { fact, says, proof })
    }

    /// The fact a define of a kind says of its value, as the page and as
    /// Lean write it.
    pub(super) fn kind_fact(&self, d: usize) -> Route<(Node, Printed)> {
        let line = &self.thm.defines[d];
        let members = &self.sources.grammar.members;
        let kinded = match line.kinded(&self.thm.path, members) {
            Ok(Some(k)) => k,
            Ok(None) => return Route::no("a define of a kind with no reason"),
            Err(p) => return Route::no(p.to_string()),
        };
        let fact = match self.tree(&kinded.shown.fact) {
            Route::Built(n) => n,
            Route::Declined(why) => return Route::Declined(why),
        };
        self.writer.formula(&fact).map(|says| (fact, says))
    }
}

/// The `count` parts of `term`, an "and" the page joins from the left,
/// `(A ∧ B) ∧ C` of three, each whole, whatever "and"s it holds itself. None
/// where the left side runs out of "and"s first.
fn joined_from_left(term: &Printed, count: usize) -> Option<Vec<Printed>> {
    let mut parts = Vec::new();
    let mut rest = term.clone();
    for _ in 1..count {
        let AndSides { left, right } = and_sides(&rest)?;
        parts.push(right);
        rest = left;
    }
    parts.push(rest);
    parts.reverse();
    Some(parts)
}

/// Of a set of the parts of Y with j elements counted as some natural
/// number, `{S ∈ 𝒫 Y | ∃ m : ℕ, S.encard = m ∧ (m : ℤ) = j}`: Y, and j.
/// None for any other term.
fn parts_counted(p: &Printed) -> Option<PartsCounted<'_>> {
    let TermKind::Bound {
        form: BoundForm::SetOfMember { set },
        letter,
        body,
        ..
    } = &p.kind
    else {
        return None;
    };
    let TermKind::Prefix {
        mark: PrefixMark::Powerset,
        inner: y,
    } = &set.kind
    else {
        return None;
    };
    let TermKind::Quantified {
        quant: Quant::Exists,
        letter: m,
        guard: Some(guard),
        body: said,
        ..
    } = &body.kind
    else {
        return None;
    };
    let super::orders::EquationSides {
        lhs: g_left,
        rhs: g_right,
    } = super::orders::equation_sides(guard)?;
    let super::orders::EquationSides {
        lhs: b_left,
        rhs: j,
    } = super::orders::equation_sides(said)?;
    let counts_letter = matches!(&g_left.kind, TermKind::Count { set, form: CountForm::Extended }
        if matches!(&set.kind, TermKind::Letter(l) if l == letter));
    let is_m = |t: &Printed| {
        let mut at = t;
        while let TermKind::Cast { inner, .. } = &at.kind {
            at = inner;
        }
        matches!(&at.kind, TermKind::Letter(l) if l == m)
    };
    (counts_letter && is_m(g_right) && is_m(b_left))
        .then_some(PartsCounted { set: y, count: j })
}

/// A set of the parts of Y with j elements counted as some natural number
/// (`parts_counted`), by Y and j.
struct PartsCounted<'p> {
    /// Y, whose parts it holds.
    set: &'p Printed,
    /// j, how many elements each part has.
    count: &'p Printed,
}

/// Each Y of a set of the parts of Y with j elements a term counts as some
/// natural number (`parts_counted`), into `out`.
fn parts_counted_extended(p: &Printed, out: &mut Vec<Printed>) {
    if let Some(PartsCounted { set: y, .. }) = parts_counted(p) {
        if !out.iter().any(|o| o.untyped() == y.untyped()) {
            out.push(y.clone());
        }
    }
    for child in p.children() {
        parts_counted_extended(child, out);
    }
}

/// The term with each set of parts counted as some natural number
/// (`parts_counted`) counted in ℕ instead, `{S ∈ 𝒫 Y | (S.ncard : ℤ) = j}`:
/// what `builder_count_spelt` rewrites it to.
fn parts_counted_natural(p: &mut Printed) {
    let natural = parts_counted(p).map(|counted| counted.count.clone());
    if let (Some(j), TermKind::Bound { letter, body, .. }) = (natural, &mut p.kind) {
        let count = Printed::of(
            TermKind::Count {
                set: Box::new(Printed::letter(letter.clone(), LeanType::Num(Num::Int))),
                form: CountForm::Natural,
            },
            LeanType::Num(Num::Nat),
        );
        if let Route::Built(eq) = super::super::expr::relation_of(
            "=",
            Printed::cast(count, LeanType::Num(Num::Int)),
            j,
        ) {
            **body = eq;
        }
        return;
    }
    for child in p.children_mut() {
        parts_counted_natural(child);
    }
}
