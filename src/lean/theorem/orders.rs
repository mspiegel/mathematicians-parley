//! Proof methods: chains, orders and instantiation.

use crate::lean::names::HELD;
use std::{cmp, iter, ptr};

use super::super::doc::{
    forms, Arg, CountForm, LeanType, Op, Source, TacticArg, TermKind,
};
use super::super::sets::{is_same_function, SAME_FUNCTION_TRANS};
use super::super::templates::Num;
use super::super::{doc, tactics as t};
use super::*;
use crate::checker::record::{
    AppliedDomain, ChainLink, DefineAt, DomainSaid, DroppedIn, Facing, FirstAt,
    IdentityDropped, JoinedPart, JoinedWhole, OrderFact, OrderPart, ReadWithout,
    Weakened,
};
use crate::citing::finite::FiniteSets;
use crate::citing::{finite, forward_side, Implication};
use crate::corpus::DefineParts;
use crate::formula::node::ByShape;
use crate::formula::symbol::Symbol;
use crate::formula::{page, Sort};
use crate::matching::{Binding, Meeting};
use crate::notations::{
    APPLICATION, APPLICATION_TO_SEVERAL, CARDINALITY, EQUALS, FOR_ALL, FOR_ALL_GROUPS,
    FOR_ALL_SETS, FUNCTIONS_FROM, INTEGER_RANGE, SET_BUILDER,
};
use crate::{corpus, matching};

impl<'a> Proof<'a> {
    /// The sentence of a line in scope that is `line`, by its tree.
    pub(super) fn line_node(&self, line: &ByShape) -> Option<&Node> {
        self.line_sentence(line).map(|s| &s.node)
    }

    /// Of a claim whose sets' properties count a set of a letter they bind
    /// (`closing`),
    /// {a ∈ E : x is incident with a} inside {x ∈ V : …}, each a part of a
    /// set finite here: `simp (disch := exact hE.subset (Set.sep_subset _
    /// _)) only [LeanBridges.Counting.some_count_iff]`, which writes the
    /// statement's `∃ m : ℕ, S.encard = m ∧ P m` as `P S.ncard`. None where
    /// there is no such count, or they are parts of more than one set.
    pub(super) fn some_counts_opened(&self, node: &Node) -> Option<Tactic> {
        let mut wholes: Vec<Printed> = Vec::new();
        for set in self.counted_sets(&[node]) {
            if self.writer.set_term(&set).built().is_some() {
                continue;
            }
            let [_, over, _] = set.children() else {
                return None;
            };
            if set.notation() != SET_BUILDER {
                return None;
            }
            let whole = self.finite_proof(over)?;
            if !wholes.iter().any(|w| w.untyped() == whole.untyped()) {
                wholes.push(whole);
            }
        }
        let [whole] = wholes.as_slice() else {
            return None;
        };
        let part = Printed::applied(
            "Set.sep_subset",
            super::super::doc::Source::Mathlib,
            vec![super::terms::elided_term(), super::terms::elided_term()],
            super::super::doc::LeanType::Prop,
        );
        let finite = Printed::applied(
            "Set.Finite.subset",
            super::super::doc::Source::Mathlib,
            vec![whole.clone(), part],
            super::super::doc::LeanType::Prop,
        );
        Some(t::simp_only(
            false,
            Some(Tactic::Exact(finite)),
            vec![t::forwards(t::bridge_lemma(
                "LeanBridges.Counting.some_count_iff",
                super::super::doc::bridges::BridgeModule::Counting,
            ))],
            None,
        ))
    }

    /// A link of counts in ℕ∞ stated again of their counts in ℕ, each set
    /// finite here (`chain_composed`); None where one is not, or the link
    /// so stated is of no number type.
    fn counts_taken_down(
        &self,
        f: &OrderFactTerm,
        w: &Writer,
    ) -> Option<OrderFactTerm> {
        let says = w.formula(&f.node).built()?;
        number_type(&says)?;
        let mut finite = Vec::new();
        for set in self.counted_sets(&[&f.node]) {
            // A set counted inside another's condition, of a letter that
            // set binds, has no term of its own here (`counts_converted`).
            if self.writer.set_term(&set).built().is_none() {
                continue;
            }
            finite.push(self.shown_finite(&set)?);
        }
        let proof = Printed::of(
            super::super::doc::TermKind::Show {
                says: Box::new(says.clone()),
                proof: Box::new(super::super::tactics::by_term(forms_converted(
                    &f.proof,
                    &Conversion {
                        finite: &finite,
                        whole: &[],
                        bound: &[],
                        cast_powers: false,
                        identities: &[],
                        numeral_to_nat: false,
                    },
                    false,
                ))),
            },
            super::super::doc::LeanType::Prop,
        );
        Some(OrderFactTerm {
            proof,
            says,
            node: f.node.clone(),
            widens: f.widens,
            define: f.define,
        })
    }

    /// The proof of the sentence of a line in scope that is `line`, by its
    /// tree: its name, or the projection that takes it.
    pub(super) fn line_saying(&self, line: &ByShape) -> Option<Printed> {
        self.line_sentence(line).map(|s| s.proof.clone())
    }

    /// The sentence of a line in scope that is `line`, by its tree; or the
    /// one that writes it in its other form where Lean takes the two as one,
    /// `Y ⊆ A` of the `Y ∈ 𝒫A` a `let` asserts (`rules::OTHER_FORMS`).
    pub(super) fn line_sentence(&self, line: &ByShape) -> Option<&LineSentence> {
        let ctx = self.sources.ctx;
        let standard = |node: &Node| match matching::in_standard_form(node, ctx) {
            Some((made, form)) => form.lean.is_none().then_some(made),
            None => Some(node.clone()),
        };
        let lines = || self.trees.values().flatten();
        lines().find(|s| s.node.spelt_alike(&line.0)).or_else(|| {
            let asked = standard(&line.0)?;
            lines().find(|s| standard(&s.node).is_some_and(|n| n.spelt_alike(&asked)))
        })
    }

    /// A `transitivity` step's chain composed link by link
    /// (`CheckedTheorem::links`): each link the line the checker placed it
    /// in, a define's as the link writes it, the define's equation turned
    /// where it faces against it and without the identity elements the
    /// record says its meeting drops (`define_link_as_said`); read the way
    /// the chain goes, an equation read from its right side by `.symm` and an order by its converse, which Lean takes as the same
    /// statement; a chain going down taken as its links going up from the
    /// last; and the links joined by the lemma for each pair of relations,
    /// `lt_of_le_of_lt` of `≤` then `<`. Closed by `exact`, or by
    /// `exact_mod_cast` where the claim is in another type than the links.
    /// None where a link stands in no line, or the links are not all in one
    /// type, or the chain is of equations alone, which the claim may write
    /// either way round.
    pub(super) fn chain_composed(
        &self,
        just: &Justification,
        node: &Node,
        w: &Writer,
    ) -> Route<super::super::doc::Proof> {
        let converse = |s: &str| -> Option<&'static str> {
            match s {
                "=" => Some("="),
                "<" => Some(">"),
                ">" => Some("<"),
                "≤" => Some("≥"),
                "≥" => Some("≤"),
                _ => None,
            }
        };
        let Some(chain) = self.rec.links.get(&just.line) else {
            return Route::no("a chain the checker placed no links of");
        };
        let links = &chain.links;
        let mut facts = Vec::new();
        for (index, link) in links.iter().enumerate() {
            let Some(at) = &link.at else {
                return Route::no("a chain's link the checker found in no line");
            };
            let fact = match self.order_fact(at, w) {
                Route::Built(f) => {
                    self.define_link_as_said(just.line, index, link, f, w)
                }
                declined => declined,
            };
            match fact {
                Route::Built(f) => facts.push(f),
                Route::Declined(d) => return Route::Declined(d),
            }
        }
        // The links are joined in the widest type any of them is in, each
        // in a narrower one taken up to it (`fact_in_type`); links of no
        // number type, sets `A = B = C`, as they stand.
        let mut widest = None;
        let numbers = facts
            .iter()
            .filter(|f| number_type(&f.says).is_some())
            .count();
        // A link Lean states of counts in ℕ∞, `A.encard ≤ B.encard` of
        // card-subset, beside links of numbers: where each set it counts is
        // finite here, it is the same relation of their counts in ℕ, as the
        // step's writer states it, met by `Set.Finite.cast_ncard_eq`.
        let taken_down = numbers != 0 && numbers != facts.len();
        if taken_down {
            for f in facts.iter_mut().filter(|f| number_type(&f.says).is_none()) {
                match self.counts_taken_down(f, w) {
                    Some(down) => *f = down,
                    None => {
                        return Route::no(
                            "a chain's links of numbers and of other things",
                        )
                    }
                }
            }
        }
        for f in &facts {
            if let (Some(t), w) = (number_type(&f.says), widest) {
                widest = Some(w.map_or(t, |w| cmp::max(t, w)));
            }
        }
        // A chain the checker met only with identity elements dropped, `n·1`
        // beside `n`, is no composition Lean takes as written: linear
        // arithmetic over its links, which reads `n * 1` as `n`.
        if !chain.as_written {
            let mut added = Vec::new();
            for f in facts {
                match self.fact_in_type(f, widest, w) {
                    Route::Built(p) => added.push(p),
                    Route::Declined(d) => return Route::Declined(d),
                }
            }
            let claim_in = self
                .claim_as_stated(just.line, node)
                .and_then(|c| number_type(&c));
            if claim_in != widest {
                return Route::no(
                    "a chain met with identities dropped, its claim in another type",
                );
            }
            return Route::Built(match split_linarith(&[], added).kind {
                super::super::doc::TermKind::By(proof) => *proof,
                other => super::super::doc::Proof::Term(Printed {
                    kind: other,
                    ty: None,
                }),
            });
        }
        // A chain of equations of functions on sets is one of `SameFunction`
        // throughout, its claim included, which Lean joins by a lemma of
        // its own.
        let of_functions = facts.iter().any(|f| is_same_function(&f.says));
        let claim_stated = self.claim_as_stated(just.line, node);
        let throughout = facts.iter().all(|f| is_same_function(&f.says))
            && claim_stated.as_ref().is_some_and(is_same_function);
        if of_functions && !throughout {
            return Route::no(
                "a chain of functions equal on a set and of ones equal everywhere",
            );
        }
        let mut read: Vec<(Printed, &'static str)> = Vec::new();
        for (link, f) in links.iter().zip(facts) {
            let symbol = match of_functions {
                true => Some("="),
                false => relation_symbol(&f.says),
            };
            let Some(symbol) = symbol else {
                return Route::no("a chain's link that is no relation");
            };
            // Only a relation of the five makes a link.
            let Some(turned) = converse(symbol) else {
                return Route::no(
                    "a chain's link that is not one of the five relations",
                );
            };
            // The record reads the link from the side the page writes it;
            // Lean may state the line the other way round, `3 * M < N` of
            // the page's `N > 3M`, and the link is then read from the other.
            let page = self
                .writer
                .formula(&link.said)
                .built()
                .and_then(|p| relation_symbol(&p).map(str::to_string));
            let restated =
                page.is_some_and(|p| converse(&p) == Some(symbol) && p != symbol);
            let turned_here = link.turned != restated;
            let proof = match self.fact_in_type(f, widest, w) {
                Route::Built(p) => p,
                Route::Declined(d) => return Route::Declined(d),
            };
            read.push(match (turned_here, symbol) {
                (true, "=") => (super::super::tactics::symm(proof), "="),
                (true, _) => (proof, turned),
                (false, s) => (proof, s),
            });
        }
        // A chain going down as the checker read it (`Chain::falls`) is
        // built from its last link up.
        if chain.falls {
            let mut up = Vec::new();
            for (p, s) in read.into_iter().rev() {
                match s {
                    "=" => up.push((super::super::tactics::symm(p), "=")),
                    s => match converse(s) {
                        Some(c) => up.push((p, c)),
                        None => return Route::no("a chain's link with no converse"),
                    },
                }
            }
            read = up;
        }
        let mut links = read.into_iter();
        let Some((mut proof, mut rel)) = links.next() else {
            return Route::no("a chain of no links");
        };
        for (next, s) in links {
            let (Some(lemma), Some(joined)) =
                (transitivity(rel, s), link_composed(rel, s))
            else {
                return Route::no("a chain whose links run both ways");
            };
            let (lemma, source) = match of_functions {
                true => (SAME_FUNCTION_TRANS, Source::Bridge(BridgeModule::Functions)),
                false => (lemma, Source::Mathlib),
            };
            proof = Printed::applied(
                lemma,
                source,
                vec![proof, next],
                super::super::doc::LeanType::Prop,
            );
            rel = joined;
        }
        // A chain of equations the claim writes the other way round, `c =
        // a` of `a = b = c`, is the chain turned; an order Lean reads either
        // way round, `c > a` being `a < c`.
        if rel == "=" && chain.claim_turned {
            proof = super::super::tactics::symm(super::super::tactics::bracket(proof));
        }
        let Some(claim) = claim_stated else {
            return Route::no("a chain's claim Lean does not state");
        };
        // A claim of ℚ is taken back from the chain in ℝ by ℚ's cast lemmas
        // (`real_to_rat`).
        if let Some(to) = widest.filter(|t| number_type(&claim) != Some(*t)) {
            let wide = match w.closed_formula(node, to) {
                Route::Built(s) => s,
                Route::Declined(d) => return Route::Declined(d),
            };
            if rat_crossing(&claim, &wide) {
                let chained = super::super::doc::Proof::Term(proof);
                return match real_to_rat(chained, &claim, wide) {
                    Some(p) => Route::Built(p),
                    None => Route::no(
                        "a chain's claim of ℚ taken from ℝ by no relation lemma",
                    ),
                };
            }
        }
        // A claim the statement counts in ℕ∞, its sets' properties counting
        // sets the statement does not know finite as some natural number,
        // `{x ∈ V | ∃ m : ℕ, S x.encard = m ∧ Odd m}.encard ≤ 2`, of a chain
        // the step writes of their counts in ℕ, each finite here: the
        // claim's properties opened (`some_counts_opened`), then its counts
        // taken across by `Set.Finite.cast_ncard_eq`.
        // A link taken down from ℕ∞ (`counts_taken_down`) holds its counts'
        // casts where the step writer puts them, which may not be where the
        // claim does: `exact_mod_cast` meets the two.
        let tactic = match number_type(&claim) == widest && !taken_down {
            true => Tactic::Exact(proof),
            false => super::super::tactics::exact_mod_cast(proof),
        };
        Route::Built(super::super::doc::Proof::By(tactic))
    }

    /// The link at `index` of the chain of the step whose reason is on
    /// `line`, `link`, proved by `fact`, as the link writes it: where it
    /// cites a define the other way round from the define's equation, as
    /// the checker found (`ChainLink::define_facing`), the equation turned,
    /// `(hD1 _ r).symm` of `2·x = h(x)` beside `h(y) = 2·y`; and where the
    /// record says the meeting of its sides drops identity elements
    /// (`DroppedIn::DefineEquation`), the equation the link makes,
    /// `h x = 2 * x` of the define's `h x = 2 * x + 0`, by each drop's
    /// identity law, `(show h x = 2 * x by simpa only [add_zero] using hD1 _
    /// r)`. `fact` as it is where the link faces the equation and the
    /// record drops nothing.
    fn define_link_as_said(
        &self,
        line: usize,
        index: usize,
        link: &ChainLink,
        fact: OrderFactTerm,
        w: &Writer,
    ) -> Route<OrderFactTerm> {
        let at = DefineAt {
            line,
            in_chain: Some(index),
        };
        let mut lemmas = Vec::new();
        let reads = self
            .rec
            .identities_dropped
            .get(&line)
            .into_iter()
            .flatten()
            .filter(|r| matches!(r.read, DroppedIn::DefineEquation { at: a, .. } if a == at));
        for read in reads {
            let dropped = match dropped_read(read) {
                Route::Built(d) => d,
                Route::Declined(d) => return Route::Declined(d),
            };
            for lemma in dropped.lemmas {
                if !lemmas.contains(&lemma) {
                    lemmas.push(lemma);
                }
            }
        }
        let turned = link.define_facing == Some(Facing::Turned);
        if lemmas.is_empty() && !turned {
            return Route::Built(fact);
        }
        let says = match w.formula(&link.said) {
            Route::Built(s) => s,
            Route::Declined(d) => return Route::Declined(d),
        };
        let faced = match turned {
            true => t::symm(fact.proof),
            false => fact.proof,
        };
        let proof = match lemmas.is_empty() {
            true => faced,
            false => t::bracket(shown(
                says.clone(),
                doc::Proof::By(t::simpa_only(lemmas, faced)),
            )),
        };
        Route::Built(OrderFactTerm {
            proof,
            says,
            node: link.said.clone(),
            ..fact
        })
    }

    /// A fact an order step or a chain adds, in the number type `to`: as
    /// it stands where Lean states it there, or where `to` is none; else
    /// stated in `to` and taken up within a `show T by …`, which `linarith`
    /// reads before it runs, where an ascription's proof is left to after.
    /// From ℚ to ℝ by ℚ's cast lemmas (`rat_to_real`); between other types
    /// by `exact_mod_cast`, where `norm_cast` moves every cast
    /// (`lifts_whole`). Never a define's kind, which the page writes of the
    /// define's value and Lean proves of its letter.
    pub(super) fn fact_in_type(
        &self,
        f: OrderFactTerm,
        to: Option<super::super::templates::Num>,
        w: &Writer,
    ) -> Route<Printed> {
        let Some(to) = to.filter(|t| number_type(&f.says) != Some(*t)) else {
            return Route::Built(f.proof);
        };
        if !f.widens {
            return Route::no("a define's kind taken up to a wider type");
        }
        let says = match w.closed_formula(&f.node, to) {
            Route::Built(s) => s,
            Route::Declined(d) => return Route::Declined(d),
        };
        // From ℚ to ℝ by ℚ's cast lemmas (`rat_to_real`), not `norm_cast`.
        if rat_crossing(&f.says, &says) {
            return match rat_to_real(f.proof, &f.says, says) {
                Some(p) => Route::Built(p),
                None => Route::no("a fact of ℚ taken to ℝ by no relation lemma"),
            };
        }
        if !lifts_whole(&f.says, to) {
            return Route::no(format!(
                "a fact {} in a narrower type than norm_cast takes up to {}",
                f.says.text(),
                says.text()
            ));
        }
        Route::Built(super::super::tactics::bracket(shown(
            says,
            doc::Proof::By(super::super::tactics::exact_mod_cast(f.proof)),
        )))
    }

    /// A sentence of an order step's claim from what the checker recorded
    /// it rests on (`CheckedTheorem::orders`): each part joined by "and" by
    /// `order_part`, the parts in `⟨…⟩` as the sentence joins them. `line`
    /// is the justification's, `k` the sentence's place, `node` the
    /// sentence as Lean states it.
    pub(super) fn order_proof(
        &self,
        line: usize,
        k: usize,
        node: &Node,
        w: &Writer,
    ) -> Route<super::super::doc::Proof> {
        let Some(parts) = self.rec.orders.get(&line).and_then(|o| o.sentences.get(k))
        else {
            return Route::no("an order step the checker recorded no facts for");
        };
        let mut left = parts.iter();
        let proof = match self.order_joined(line, node, &mut left, w) {
            Route::Built(p) => p,
            Route::Declined(d) => return Route::Declined(d),
        };
        match left.next() {
            None => Route::Built(proof),
            Some(_) => {
                Route::no("an order step recorded with more parts than its claim")
            }
        }
    }

    /// The proof of `node`, a sentence or a part of one, taking its parts
    /// joined by "and" from `parts` left to right, as the checker counts
    /// them. `line` is the justification's.
    pub(super) fn order_joined<'p>(
        &self,
        line: usize,
        node: &Node,
        parts: &mut impl Iterator<Item = &'p OrderPart>,
        w: &Writer,
    ) -> Route<super::super::doc::Proof> {
        let Some(AndSides { left, right }) = w.and_sides(node) else {
            let Some(part) = parts.next() else {
                return Route::no(
                    "an order step recorded with fewer parts than its claim",
                );
            };
            return self.order_part(line, part, node, w);
        };
        let mut items = Vec::new();
        for child in [left, right] {
            match self.order_joined(line, child, parts, w) {
                Route::Built(doc::Proof::Term(t)) => items.push(t),
                Route::Built(p) => items.push(super::super::tactics::by_term(p)),
                Route::Declined(d) => return Route::Declined(d),
            }
        }
        Route::Built(doc::Proof::Term(super::super::expr::anonymous(items)))
    }

    /// One part of an order step's claim, `node`, from what it rests on:
    /// the fact that says a disequality, `Ne.symm` of it where it says it
    /// turned; `ne_of_lt` or `ne_of_gt` of the order a `weakening` makes
    /// one of; otherwise `linarith only` over the facts it adds, each
    /// disequality it takes both ways split first by `Ne.lt_or_gt`.
    ///
    /// Linear arithmetic adds facts of one type. Where Lean states the
    /// claim and the facts in different number types, it works in the
    /// widest of them: a fact in a narrower one is taken up to it by
    /// `exact_mod_cast`, and a claim in a narrower one is proved there and
    /// taken down by `exact_mod_cast`.
    ///
    /// A fact the reason on `line` reads with identity elements dropped
    /// (`CheckedTheorem::identities_dropped`) is added as it reads it
    /// (`read_without`).
    pub(super) fn order_part(
        &self,
        line: usize,
        part: &OrderPart,
        node: &Node,
        w: &Writer,
    ) -> Route<super::super::doc::Proof> {
        let wanted = match w.formula(node) {
            Route::Built(s) => s,
            Route::Declined(d) => return Route::Declined(d),
        };
        if let Some(r) = &part.restates {
            let fact = match self.order_fact(&r.by, w) {
                Route::Built(f) => f,
                Route::Declined(d) => return Route::Declined(d),
            };
            if super::super::doc::forms::relation_types_apart(&fact.says, &wanted) {
                return Route::no(
                    "a disequality an order step restates, in another type",
                );
            }
            // The checker found the two the same up to moving terms across,
            // `a − b ≠ 0` of `a ≠ b`: where Lean writes them alike the fact
            // is the claim; otherwise an equation denying the claim gives
            // one denying the fact by linear arithmetic.
            if fact.says.text() == wanted.text() {
                return Route::Built(doc::Proof::Term(fact.proof));
            }
            if r.turned {
                let turned = Printed::applied(
                    "Ne.symm",
                    Source::Mathlib,
                    vec![fact.proof.clone()],
                    LeanType::Prop,
                );
                if turned_relation_text(&fact.says).as_deref() == Some(&wanted.text()) {
                    return Route::Built(doc::Proof::Term(turned));
                }
            }
            let mut with = vec![super::super::tactics::hyp(HELD)];
            for f in &part.uses {
                match self.order_fact(f, w) {
                    Route::Built(t)
                        if !super::super::doc::forms::relation_types_apart(
                            &t.says, &wanted,
                        ) =>
                    {
                        with.push(t.proof)
                    }
                    Route::Built(_) => {
                        return Route::no(
                            "a define an order step adds, in another type",
                        );
                    }
                    Route::Declined(d) => return Route::Declined(d),
                }
            }
            let equal = split_linarith(&[], with);
            let body = Printed::of(
                TermKind::App {
                    head: Box::new(fact.proof),
                    args: vec![super::super::doc::Arg::Explicit(equal)],
                    explicit: false,
                },
                LeanType::Prop,
            );
            return Route::Built(doc::Proof::Term(Printed::of(
                TermKind::Lambda {
                    letters: vec![HELD.to_string()],
                    body: Box::new(body),
                },
                LeanType::Prop,
            )));
        }
        let mut facts = Vec::new();
        let mut split = Vec::new();
        let read = part
            .uses
            .iter()
            .map(|f| (f, false))
            .chain(part.split.iter().map(|f| (f, true)));
        for (f, apart) in read {
            let fact = match (self.order_fact(f, w), f) {
                (Route::Built(t), OrderFact::Line(at)) => {
                    self.read_without(line, at, t, w)
                }
                (fact, _) => fact,
            };
            match fact {
                Route::Built(t) if apart => split.push(t),
                Route::Built(t) => facts.push(t),
                Route::Declined(d) => return Route::Declined(d),
            }
        }
        // A define's equation the step reads written out, in a wider type
        // than the claim and every other fact, `(e : ℚ) = p / d` beside `0
        // < e` and `e ≠ 1` in ℤ, ties its letter to a value none of them
        // holds, and would take them to that type, where the letter is no
        // longer whole: it is left out.
        let claim_in = number_type(&wanted);
        let others = facts
            .iter()
            .chain(&split)
            .filter(|f| !f.define)
            .map(|f| number_type(&f.says))
            .fold(claim_in, |a, b| a.max(b));
        facts.retain(|f| !f.define || number_type(&f.says) <= others);
        // The widest type among the claim and the facts.
        let mut widest = claim_in;
        for f in facts.iter().chain(&split) {
            match (number_type(&f.says), widest) {
                (Some(t), Some(u)) => widest = Some(t.max(u)),
                (None, None) => {}
                _ => {
                    return Route::no(
                        "an order step's facts in types other than numbers",
                    )
                }
            }
        }
        let widened = |f: OrderFactTerm| self.fact_in_type(f, widest, w);
        let stated: Vec<&Printed> = iter::once(&wanted)
            .chain(facts.iter().chain(&split).map(|f| &f.says))
            .collect();
        let ties = reciprocals(&stated);
        let mut added = Vec::new();
        for f in facts {
            match widened(f) {
                Route::Built(t) => added.push(t),
                Route::Declined(d) => return Route::Declined(d),
            }
        }
        added.extend(ties);
        let mut apart = Vec::new();
        for f in split {
            match widened(f) {
                Route::Built(t) => apart.push(t),
                Route::Declined(d) => return Route::Declined(d),
            }
        }
        // An equation in ℂ, which has no order for `linarith`: a plain step
        // adds its facts as they stand, so the claim is their sum,
        // `linear_combination h₁ + h₂`.
        let complex = widest == Some(super::super::templates::Num::Complex);
        let equation = matches!(&bare_term(&wanted).kind,
            TermKind::Infix { op, .. } if op.symbol == "=");
        if complex && equation && apart.is_empty() && part.weakened.is_none() {
            // A fact taken up to ℂ, `show T by p`, is given as `(by p : T)`,
            // which `linear_combination` reads as a proof and not a term.
            let as_proof = |f: Printed| match &bare_term(&f).kind {
                TermKind::Show { says, proof } => {
                    super::conversions::ascribed((**proof).clone(), (**says).clone())
                }
                _ => f,
            };
            let Some(sum) = added.into_iter().map(as_proof).reduce(|a, b| {
                Printed::infix(super::super::doc::Op::PLUS, a, b, LeanType::Prop)
            }) else {
                return Route::no("an equation in ℂ an order step adds no facts to");
            };
            return Route::Built(doc::Proof::By(
                super::super::tactics::linear_combination(sum),
            ));
        }
        let linear = split_linarith(&apart, added);
        let narrower = match (claim_in, widest) {
            (Some(c), Some(u)) if c != u => Some(u),
            _ => None,
        };
        if let Some(to) = narrower {
            if part.weakened.is_some() {
                return Route::no(
                    "a disequality weakened from an order in a wider type",
                );
            }
            let says = match w.closed_formula(node, to) {
                Route::Built(s) => s,
                Route::Declined(d) => return Route::Declined(d),
            };
            let proof = match linear.kind {
                TermKind::By(proof) => *proof,
                _ => doc::Proof::By(Tactic::Exact(linear)),
            };
            // A claim of ℚ is taken back from ℝ by ℚ's cast lemmas
            // (`real_to_rat`).
            if rat_crossing(&wanted, &says) {
                return match real_to_rat(proof, &wanted, says) {
                    Some(p) => Route::Built(p),
                    None => Route::no("a claim of ℚ taken from ℝ by no relation lemma"),
                };
            }
            // `exact_mod_cast` takes the claim back where `norm_cast` moves
            // every cast of both statements (the cast table).
            if !(super::super::casts::norm_cast_moves_all(&says)
                && super::super::casts::norm_cast_moves_all(&wanted))
            {
                return Route::no("an order step's claim in a narrower type than norm_cast takes it to");
            }
            return Route::Built(doc::Proof::By(
                super::super::tactics::exact_mod_cast(super::super::tactics::bracket(
                    shown(says, proof),
                )),
            ));
        }
        let weak = |lemma: &str| {
            Printed::applied(
                lemma,
                Source::Mathlib,
                vec![linear.clone()],
                LeanType::Prop,
            )
        };
        Route::Built(match part.weakened {
            Some(Weakened::Below) => doc::Proof::Term(weak("ne_of_lt")),
            Some(Weakened::Above) => doc::Proof::Term(weak("ne_of_gt")),
            None => match linear.kind {
                TermKind::By(proof) => *proof,
                _ => doc::Proof::Term(linear),
            },
        })
    }

    /// A fact an order step adds, from where the checker found it
    /// (`OrderFact`): the term that proves it, and what Lean states it as.
    pub(super) fn order_fact(
        &self,
        fact: &OrderFact,
        w: &Writer,
    ) -> Route<OrderFactTerm> {
        let (proof, says, node) = match fact {
            OrderFact::Line(at) => match self.line_says(at) {
                Route::Built(ProofSays { proof, says }) => {
                    (proof, says, at.written.clone())
                }
                Route::Declined(d) => return Route::Declined(d),
            },
            // A function the header lets on a domain: its equation at the
            // argument the step applies it to, `hD1 _ ha : q a = a + 1`, the
            // membership from where the record found it (`domains_read`).
            OrderFact::Define(label) if self.header_function_named(label).is_some() => {
                return self.header_equation_at(label, w)
            }
            OrderFact::Define(label) => {
                let lines =
                    self.trees.get(label).map(Vec::as_slice).unwrap_or_default();
                let [line] = lines else {
                    return Route::no("a define an order step adds, not one equation");
                };
                let Some(name) = &line.name else {
                    return Route::no(
                        "a define an order step adds, with no name in Lean",
                    );
                };
                let says = match self.line_statement(&line.cited()) {
                    Route::Built(s) => s,
                    Route::Declined(d) => return Route::Declined(d),
                };
                (super::super::tactics::hyp(name), says, line.node.clone())
            }
            // A define's kind is a line of its letter, `n ∈ ℕ`, proved by
            // the order Lean names beside it (`kinded_witness`).
            OrderFact::Kind {
                define,
                implied,
                written,
            } => {
                let Some([kind]) = self
                    .trees
                    .get(&super::kinds::kind_key(define))
                    .map(Vec::as_slice)
                else {
                    return Route::no("a define's kind Lean names no line of");
                };
                let implies = match w.formula(written) {
                    Route::Built(s) => s,
                    Route::Declined(d) => return Route::Declined(d),
                };
                let proof = match self.implied_proof(&kind.cited(), *implied, &implies)
                {
                    Route::Built(proof) => proof,
                    Route::Declined(d) => return Route::Declined(d),
                };
                // Lean states the kind of the letter, as its line does, `0 <
                // n`, where the page's fact is of the define's value.
                match self.line_statement(&kind.cited()) {
                    Route::Built(says) => (proof, says, kind.node.clone()),
                    Route::Declined(d) => return Route::Declined(d),
                }
            }
            // The member's fact is its guard, `h_i : 0 < i` of `intro i
            // h_i` over ℕ, which is what the membership says of i.
            OrderFact::Member { implied, written } => {
                let guards: Vec<String> = self
                    .intros_now
                    .borrow()
                    .iter()
                    .filter(|n| n.starts_with("h_"))
                    .cloned()
                    .collect();
                let [guard] = guards.as_slice() else {
                    return Route::no(
                        "a member's fact where the claim opens no one member",
                    );
                };
                let Implication::SystemFact { lemma } = implied else {
                    return Route::no("a member's fact other than its system's bound");
                };
                let proof = match system_fact_field(lemma) {
                    Some(None) => super::super::tactics::hyp(guard),
                    Some(Some(field)) => {
                        fields(super::super::tactics::hyp(guard), &[field])
                    }
                    None => {
                        return Route::no("a member's fact its guard does not give")
                    }
                };
                match w.formula(written) {
                    Route::Built(says) => (proof, says, written.clone()),
                    Route::Declined(d) => return Route::Declined(d),
                }
            }
        };
        // A line Lean states under the binders the claim is opened under,
        // a requires line said "for all x ∈ [0, 1]" as its claim is, is
        // read at them, `r1 x h_x`; linear arithmetic adds relations, not a
        // "for all" of them.
        let read_at = read_at_intros(&proof, &says, &self.intros_now.borrow());
        let (ProofSays { proof, says }, at_intros) = match read_at {
            Some(read) => (read, true),
            None if matches!(
                says.kind,
                super::super::doc::TermKind::Quantified { .. }
            ) =>
            {
                return Route::no("a \"for all\" an order step adds as a whole");
            }
            None => (ProofSays { proof, says }, false),
        };
        Route::Built(OrderFactTerm {
            proof,
            says,
            node,
            widens: !at_intros && !matches!(fact, OrderFact::Kind { .. }),
            define: matches!(fact, OrderFact::Define(_)),
        })
    }

    /// A fact the reason on `line` adds from the line `at`, as the reason
    /// reads it (`cited_without`): linear arithmetic takes `f (j + 0)` and
    /// `f j` for two atoms.
    fn read_without(
        &self,
        line: usize,
        at: &FirstAt,
        fact: OrderFactTerm,
        w: &Writer,
    ) -> Route<OrderFactTerm> {
        match self.cited_without(line, &at.line, &at.written, &fact.proof, w) {
            Route::Built(Some(read)) => Route::Built(OrderFactTerm {
                proof: read.proof,
                says: read.says,
                node: read.node,
                ..fact
            }),
            Route::Built(None) => Route::Built(fact),
            Route::Declined(d) => Route::Declined(d),
        }
    }

    /// A part of the line `reference`, `written` as the page writes it and
    /// proved by `proof`, as the reason on `line` reads it, where the record
    /// says it reads it with identity elements dropped
    /// (`CheckedTheorem::identities_dropped`, `DroppedIn::Cited`): the part
    /// without them, `f j ≤ c` of `f (j + 0) ≤ c`, by each drop's identity
    /// law, `(show f j ≤ c by simpa only [add_zero] using hH4)`. An identity
    /// law holds of every term of Lean's type, so what a drop leaves needs
    /// no membership here. None where the record has no such reading.
    pub(super) fn cited_without(
        &self,
        line: usize,
        reference: &str,
        written: &Node,
        proof: &Printed,
        w: &Writer,
    ) -> Route<Option<ReadAs>> {
        let cited = DroppedIn::Cited {
            line: reference.to_string(),
        };
        // The reason may read the line whole and each part it uses: the
        // reading of this part is the one whose formula is the part.
        let Some(read) = self.drops_read(line, &cited, written) else {
            return Route::Built(None);
        };
        let dropped = match dropped_read(read) {
            Route::Built(d) => d,
            Route::Declined(d) => return Route::Declined(d),
        };
        let says = match w.formula(&dropped.formula) {
            Route::Built(s) => s,
            Route::Declined(d) => return Route::Declined(d),
        };
        let proof = t::bracket(shown(
            says.clone(),
            doc::Proof::By(t::simpa_only(dropped.lemmas, proof.clone())),
        ));
        Route::Built(Some(ReadAs {
            node: dropped.formula,
            says,
            proof,
        }))
    }

    /// The line a reason's check holds a term by (`HeldByLines`,
    /// `Shown::Stated`), `read` as the check read it, where that is without
    /// identity elements the record says it drops
    /// (`CheckedTheorem::identities_dropped`): `x ∈ {1, …, n}` of the line
    /// `x ∈ {0 + 1, …, n}`, `here` its proof as the page writes it, as
    /// `(show x ∈ Finset.Icc 1 n by simpa only [zero_add] using hH3)`. None
    /// where the check read the line as written.
    pub(super) fn held_line_read(
        &self,
        read: &Node,
        here: &ProofSays,
    ) -> Option<ProofSays> {
        let dropped = self
            .rec
            .identities_dropped
            .values()
            .flatten()
            .filter(|r| !r.drops.is_empty() && !r.formula.spelt_alike(read))
            .find_map(|r| {
                dropped_read(r)
                    .built()
                    .filter(|d| d.formula.spelt_alike(read))
            })?;
        let says = self.writer.formula(read).built()?;
        let proof = t::bracket(shown(
            says.clone(),
            doc::Proof::By(t::simpa_only(dropped.lemmas, here.proof.clone())),
        ));
        Some(ProofSays { proof, says })
    }

    /// The claim of the reason on `line`, `node`, as the reason reads it
    /// (`DroppedIn::Claim`), `x = a ∨ x = b` of `x = a + 0 ∨ x = b`, and
    /// the tactic that takes the goal there by the identity laws,
    /// `refine (show x = a + 0 ∨ x = b ↔ x = a ∨ x = b by simp only
    /// [add_zero]).mpr ?_`. Through the equivalence, as `simp only` on the
    /// goal is not: that would close a claim the laws alone prove, `x · 1 =
    /// x`, before its reason is written. None where the record has no such
    /// reading.
    pub(super) fn claim_without(
        &self,
        line: usize,
        node: &Node,
    ) -> Route<Option<ClaimRead>> {
        let Some(read) = self.drops_read(line, &DroppedIn::Claim, node) else {
            return Route::Built(None);
        };
        let d = match dropped_read(read) {
            Route::Built(d) => d,
            Route::Declined(d) => return Route::Declined(d),
        };
        // Both sides as the goal is met: the page's claim as it is stated
        // there, and the reading in the same type.
        let (Some(page), Some(says)) = (
            self.claim_as_stated(line, node),
            self.claim_typed(&d.formula),
        ) else {
            return Route::no(
                "a claim read without identity elements that Lean cannot write",
            );
        };
        let Some(iff) = Op::of("↔") else {
            return Route::no("Lean's ↔");
        };
        let equivalent = t::bracket(shown(
            Printed::infix(iff, page, says, LeanType::Prop),
            doc::Proof::By(t::simp_only(false, None, lemma_rules(&d.lemmas), None)),
        ));
        let open = Printed {
            kind: TermKind::Open,
            ty: None,
        };
        let taken = Printed {
            kind: TermKind::App {
                head: Box::new(fields(equivalent, &["mpr"])),
                args: vec![Arg::Explicit(open)],
                explicit: false,
            },
            ty: None,
        };
        Route::Built(Some(ClaimRead {
            laws: t::call("refine", vec![TacticArg::Term(taken)]),
            read: d.formula,
        }))
    }

    /// `formula`, a part of a line the reason on `line` cites, as the
    /// reason reads it: without the identity elements the record says it
    /// drops (`CheckedTheorem::identities_dropped`), `F(1)` of `F(0 + 1)`.
    /// None where the record has no such reading of it. The claim is read
    /// so before its reason is written (`proof_of`).
    pub(super) fn recorded_without(
        &self,
        line: usize,
        formula: &Node,
    ) -> Route<Option<Node>> {
        let found = self
            .rec
            .identities_dropped
            .get(&line)
            .into_iter()
            .flatten()
            .find(|r| {
                matches!(r.read, DroppedIn::Cited { .. })
                    && !r.drops.is_empty()
                    && r.formula.spelt_alike(formula)
            });
        match found.map(dropped_read) {
            None => Route::Built(None),
            Some(Route::Built(d)) => Route::Built(Some(d.formula)),
            Some(Route::Declined(d)) => Route::Declined(d),
        }
    }

    /// `claim`, the claim of the reason on `line` with its defines written
    /// out, as the reason reads it, where an identity element it drops
    /// stands inside a term `ring` takes whole: under a binder, `0 + 0 − i`
    /// of a product over i, or in a function's argument, `u(0 + k)`. None
    /// where none does, or where the check normalises inside each term for
    /// an argument of numerals (`numerals_in_an_argument`).
    pub(super) fn dropped_inside_terms(
        &self,
        line: usize,
        claim: &Node,
    ) -> Route<Option<DroppedRead>> {
        let read = self.drops_read(line, &DroppedIn::Claim, claim).filter(|r| {
            let in_argument = |d: &IdentityDropped| {
                (0..d.at.len()).any(|n| {
                    at_path(&r.formula, &d.at[..n])
                        .is_some_and(|p| p.notation() == APPLICATION)
                })
            };
            let normalised = numerals_in_an_argument(claim);
            r.drops
                .iter()
                .any(|d| !d.bound.is_empty() || !normalised && in_argument(d))
        });
        match read.map(dropped_read) {
            None => Route::Built(None),
            Some(Route::Built(d)) => Route::Built(Some(d)),
            Some(Route::Declined(d)) => Route::Declined(d),
        }
    }

    /// The record's reading of the formula `formula`, which is `read` of
    /// the reason on `line`, where it drops an identity element.
    fn drops_read(
        &self,
        line: usize,
        read: &DroppedIn,
        formula: &Node,
    ) -> Option<&ReadWithout> {
        // A reason reads a line it cites as an order in its standard
        // spelling, `f(j + 0) ≤ c` of the page's `c ≥ f(j + 0)`, and records
        // it so; the two are one fact spelt two ways.
        let ctx = self.sources.ctx;
        let cited = matches!(read, DroppedIn::Cited { .. });
        let spelt = matching::standard(formula, ctx);
        self.rec
            .identities_dropped
            .get(&line)
            .into_iter()
            .flatten()
            .find(|r| {
                &r.read == read
                    && !r.drops.is_empty()
                    && (r.formula.spelt_alike(formula)
                        || cited
                            && matching::standard(&r.formula, ctx).spelt_alike(&spelt))
            })
    }

    /// The equation of a function the header lets, `label`, at the one
    /// application the step makes of it (`domains_read`): `hD1 _ ha`,
    /// saying `q a = a + 1`, ha the membership from where the record found
    /// it. Declined where the step applies it at no application or at
    /// several.
    fn header_equation_at(&self, label: &str, w: &Writer) -> Route<OrderFactTerm> {
        let Some(step) = self.step_now.get().map(|i| &self.thm.steps[i]) else {
            return Route::no("a define an order step adds outside a step");
        };
        let Some(hyp) = self.header_function_named(label) else {
            return Route::no(
                "a define an order step adds, no function the header lets",
            );
        };
        let applications = self.header_applications(&hyp, step.just.line);
        let [applied] = applications.as_slice() else {
            return Route::no(
                "a function the header lets, applied at other than one place",
            );
        };
        let Some(equation) =
            self.header_equations.get(&hyp).and_then(HeaderEquation::of)
        else {
            return Route::no("a function the header lets, with no equation in Lean");
        };
        // `∀ j : ℤ, 0 < j → q j = j + 1` at the arguments.
        let mut values = Vec::new();
        for (a, entry) in equation.arguments.iter().zip(applied) {
            match &a.letter_ty {
                super::super::doc::LeanType::Num(n) => {
                    match w.number_fixed(&entry.arg, *n) {
                        Route::Built(v) => values.push(v),
                        Route::Declined(d) => return Route::Declined(d),
                    }
                }
                _ => {
                    return Route::no(
                        "a function the header lets on other than numbers",
                    )
                }
            }
        }
        // The equation past the guards, `q a = a + 1`.
        let Some(statement) = equation.at(values) else {
            return Route::no(
                "a function the header lets, applied at too few arguments",
            );
        };
        let proof = match self.header_applied(&hyp, applied, None) {
            Route::Built(p) => p,
            Route::Declined(d) => return Route::Declined(d),
        };
        // The equation as the page writes it: the application the step
        // reads, and the define's rule at its arguments.
        let args: Vec<&Node> = applied.iter().map(|a| &a.arg).collect();
        let node = match self.header_equation_node(label, &args) {
            Some(n) => n,
            None => {
                return Route::no("a function the header lets, read on no page line")
            }
        };
        Route::Built(OrderFactTerm {
            proof,
            says: statement,
            node,
            widens: true,
            define: true,
        })
    }

    /// Each function the header lets that a step citing an item applies, at
    /// each argument the record found its domain said for
    /// (`domains_read`): the define as `put_define` writes it out, and its
    /// equation there, `hD1 _ hH2 : V N = {S ∈ 𝒫 (Set.Icc 1 N) | N ∈ S}`.
    /// Not of one of `by_name`, which the item cited speaks of by its name
    /// (`Instance::headers`). Declined where the record found no domain for
    /// a header function the step cites.
    pub(super) fn header_functions_applied(
        &self,
        just: &Justification,
        by_name: &[String],
    ) -> Route<Vec<HeaderApplied>> {
        let mut out = Vec::new();
        for label in just
            .refs
            .iter()
            .filter(|r| self.header_function_named(r).is_some())
            .filter(|r| !by_name.contains(r))
        {
            let Some(hyp) = self.header_function_named(label) else {
                continue;
            };
            let applications = self.header_applications(&hyp, just.line);
            if applications.is_empty() {
                return Route::no(
                    "a function the header lets, applied where no domain is recorded",
                );
            }
            let Some(define) = self.header_define(label, &hyp) else {
                return Route::no("a function the header lets, read on no page line");
            };
            for applied in applications {
                // Applied by the item alone, at a letter a product or a sum
                // of its own binds: written out there, and the claim has
                // none (`item_through_headers`).
                if self.item_range(&hyp, &applied, just.line).is_some() {
                    continue;
                }
                // At a sum's index, under the sum: each term the sum adds by
                // the equation at its index, whose range the record found
                // inside the domain, `Finset.sum_congr rfl (by intro k hyp;
                // exact hD1 k (…))`, k's fact from its place in the range.
                if let [AppliedDomain {
                    said: DomainSaid::SumRange { range },
                    arg,
                    ..
                }] = applied.as_slice()
                {
                    out.push(HeaderApplied {
                        define: define.clone(),
                        equation: sum_term_by_term(
                            &hyp,
                            &define.name.text(),
                            &arg.text(),
                        ),
                        place: HeaderPlace::Summed(range.clone()),
                    });
                    continue;
                }
                // An argument the claim says of every member, with that
                // member's fact.
                let member = match applied
                    .iter()
                    .any(|a| matches!(a.said, DomainSaid::Member { .. }))
                {
                    true => self.claim_member_fact(&hyp, just.line).map(|m| m.fact),
                    false => None,
                };
                let equation = match self.header_applied(&hyp, &applied, member) {
                    Route::Built(e) => e,
                    Route::Declined(d) => return Route::Declined(d),
                };
                out.push(HeaderApplied {
                    define: define.clone(),
                    equation,
                    place: HeaderPlace::Arguments(
                        applied.iter().map(|a| a.arg.clone()).collect(),
                    ),
                });
            }
        }
        Route::Built(out)
    }

    /// The range of integers a cited item's product or sum runs over where
    /// it applies a function the header lets at its letter, `{0, …, n − 1}`
    /// of `∏(y ∈ Y) t(g(y))` at g := r, and the claim of the step on `line`
    /// names no r. None of any other application.
    fn item_range<'d>(
        &self,
        hyp: &str,
        applied: &[&'d AppliedDomain],
        line: usize,
    ) -> Option<&'d Node> {
        let [AppliedDomain {
            said: DomainSaid::Member { set },
            ..
        }] = applied
        else {
            return None;
        };
        let equation = self
            .header_equations
            .get(hyp)
            .and_then(HeaderEquation::of)?;
        let step = self.thm.steps.iter().find(|s| s.just.line == line)?;
        let claim = self.tree(&step.claim).built()?;
        let named = claim
            .names()
            .iter()
            .any(|n| super::super::names::letter(n) == equation.name);
        (set.notation() == INTEGER_RANGE && !named).then_some(set)
    }

    /// The proof of a claim from the item `term`, which says `says`, where
    /// the item applies a function the header lets at the letter its own
    /// product or sum binds (`item_range`): the function's equation at each
    /// member of the range, `e1 : ∀ k ∈ Finset.Icc 0 (n - 1), r k = n - k`,
    /// put in under the product. None where the step cites no such function.
    pub(super) fn item_through_headers(
        &self,
        just: &Justification,
        term: &Printed,
        says: &Printed,
    ) -> Option<doc::Proof> {
        let mut haves = Vec::new();
        let mut rules = Vec::new();
        for hyp in just
            .refs
            .iter()
            .filter_map(|r| self.header_function_named(r))
        {
            let equation = self
                .header_equations
                .get(&hyp)
                .and_then(HeaderEquation::of)?;
            for applied in self.header_applications(&hyp, just.line) {
                let Some(range) = self.item_range(&hyp, &applied, just.line) else {
                    continue;
                };
                let [from, to] = range.children() else {
                    return None;
                };
                let end = |n: &Node| self.writer.number_fixed(n, Num::Int).built();
                let over = super::super::expr::icc(end(from)?, end(to)?);
                let [argument] = equation.arguments.as_slice() else {
                    return None;
                };
                let k = argument.letter.clone();
                let letter = Printed::letter(k.clone(), argument.letter_ty.clone());
                let name = format!("e{}", haves.len() + 1);
                let in_domain = t::by_term(doc::Proof::By(Tactic::Seq(vec![
                    t::simp_only(
                        false,
                        None,
                        vec![t::forwards(t::lemma("Finset.mem_Icc"))],
                        Some(t::at_h(true)),
                    ),
                    t::call("omega", vec![]),
                ])));
                let mut given = vec![letter.clone()];
                given.extend(argument.guard.is_some().then_some(in_domain));
                haves.push(Tactic::Have {
                    name: name.clone(),
                    says: Printed::of(
                        TermKind::Quantified {
                            quant: super::super::doc::Quant::ForAll,
                            letter: k.clone(),
                            letter_ty: argument.letter_ty.clone(),
                            guard: Some(Box::new(Printed::infix(
                                super::super::doc::Op::of("∈")?,
                                letter.clone(),
                                over,
                                LeanType::Prop,
                            ))),
                            body: Box::new(equation.at(vec![letter])?),
                            bounded: true,
                        },
                        LeanType::Prop,
                    ),
                    proof: Box::new(doc::Proof::Term(untyped_lambda(
                        &[k.as_str(), HELD],
                        super::terms::hyp_applied(&hyp, given),
                    ))),
                });
                rules.push(t::forwards(t::hyp(&name)));
            }
        }
        if haves.is_empty() {
            return None;
        }
        // The item's product over the range as a set, read over it as a
        // finite set, as the claim and the equations are.
        let over_sets = says.walk().iter().any(|n| {
            matches!(
                &n.kind,
                TermKind::Bound {
                    form: super::super::doc::BoundForm::BigOp { finite: true, .. },
                    ..
                }
            )
        });
        let read = over_sets.then(|| {
            t::simp_only(
                false,
                None,
                vec![
                    t::forwards(t::lemma("LeanBridges.Sums.finprod_Icc")),
                    t::forwards(t::lemma("LeanBridges.Sums.finsum_Icc")),
                ],
                Some(t::at_h(false)),
            )
        });
        let put = t::simp_only(true, None, rules, Some(t::at_h(false)));
        let steps = read
            .into_iter()
            .chain([put, t::exact_mod_cast(t::hyp(HELD))])
            .collect();
        haves.push(t::on_h(term, steps));
        Some(doc::Proof::Block(haves))
    }

    /// The define of a function the header lets, `label`, as a citation
    /// writes it out (`CitedDefine`): its name, letter and rule as the page
    /// reads them, its equation the binder `hyp`.
    pub(super) fn header_define(&self, label: &str, hyp: &str) -> Option<CitedDefine> {
        let d = self.thm.defines.iter().find(|d| d.label == label)?;
        let Route::Built(DefineParts::One(def)) = corpus::define_parts(&d.text) else {
            return None;
        };
        if def.params.is_empty() {
            return None;
        }
        let body = rule_tree(&def.body, d, self.rec)?;
        Some(CitedDefine {
            name: Node::name(Sort::none(), &def.name),
            value: body,
            proof: hyp.to_string(),
            params: def.params.iter().map(|p| p.name.clone()).collect(),
            on_pairs: def.pairs.is_some(),
        })
    }

    /// The equation of the function the header define `label` lets, at
    /// `arg`, as the page writes it: the application the page reads, q(a),
    /// equal to the define's rule with its letter given `arg`, a + 1. None
    /// where the define or the application reads on no line of the page.
    fn header_equation_node(&self, label: &str, args: &[&Node]) -> Option<Node> {
        let d = self.thm.defines.iter().find(|d| d.label == label)?;
        let Route::Built(DefineParts::One(def)) = corpus::define_parts(&d.text) else {
            return None;
        };
        if def.params.len() != args.len() {
            return None;
        }
        let body = rule_tree(&def.body, d, self.rec)?;
        let application = self.rec.page.entries().find_map(|(_, node)| {
            node.walk().into_iter().find(|n| {
                matches!(n.notation(), APPLICATION | APPLICATION_TO_SEVERAL)
                    && n.children().split_first().is_some_and(|(f, given)| {
                        f.is_name()
                            && *f.text() == def.name
                            && matching::values_given(def.pairs.is_some(), given)
                                .is_some_and(|given| {
                                    given.len() == args.len()
                                        && given
                                            .iter()
                                            .zip(args)
                                            .all(|(g, a)| g.spelt_alike(a))
                                })
                    })
            })
        })?;
        let put: Binding = def
            .params
            .iter()
            .zip(args)
            .map(|(p, a)| (Symbol::of(&p.name), (*a).clone()))
            .collect();
        let rule =
            matching::substitute_apart_by(&body, &put, &self.sources.grammar.binders());
        Some(page::made(
            self.writer.grammar,
            EQUALS,
            vec![application.clone(), rule],
        ))
    }

    /// `join`: sentence `k` of the claim, `node`, from the parts the
    /// checker took it apart into (`CheckedTheorem::joined_claim`) and
    /// where it found each (`CheckedTheorem::joined`): each part the line
    /// that says it, a run one line states whole that line as it stands
    /// (`CheckedTheorem::joined_wholes`), in `⟨…⟩` as the sentence joins
    /// them.
    pub(super) fn join_proof(
        &self,
        line: usize,
        k: usize,
        node: &Node,
        w: &Writer,
    ) -> Route<super::super::doc::Proof> {
        let (Some(joined), Some(claim), Some(finite)) = (
            self.rec.joined.get(&line),
            self.rec.joined_claim.get(&line),
            self.rec.joined_finite.get(&line),
        ) else {
            return Route::no("a join the checker placed no parts of");
        };
        let Some(places) = joined.get(k) else {
            return Route::no("a join the checker placed no parts of");
        };
        let first: usize = joined[..k].iter().map(Vec::len).sum();
        let span = first..first + places.len();
        let (Some(written), Some(finite)) = (claim.get(span.clone()), finite.get(span))
        else {
            return Route::no("a join recorded with more places than parts");
        };
        // A step no run of whose parts one line states whole has no entry.
        let wholes = self
            .rec
            .joined_wholes
            .get(&line)
            .map_or(&[][..], Vec::as_slice);
        let mut parts = JoinParts {
            written,
            places,
            finite,
            wholes,
            first,
            next: 0,
        };
        let term = match self.joined_term(node, &mut parts, w) {
            Route::Built(t) => t,
            Route::Declined(d) => return Route::Declined(d),
        };
        match parts.next == written.len() {
            true => Route::Built(super::super::doc::Proof::Term(term)),
            false => Route::no("a join recorded with more parts than its claim"),
        }
    }

    /// The proof of `node`, a sentence of a join or a part of one, whose
    /// parts are the next of `parts` left to right: where `node` is a run
    /// one line states whole, that line; where it is the next part, the
    /// line that says it; else its "and", or its chain's links, each joined
    /// in `⟨…⟩` as Lean writes them.
    pub(super) fn joined_term(
        &self,
        node: &Node,
        parts: &mut JoinParts<'_>,
        w: &Writer,
    ) -> Route<Printed> {
        let start = parts.next;
        if let Some(whole) = parts.whole_at(node, w) {
            parts.next += whole.count;
            let vouched = &parts.finite[start..parts.next];
            let met = whole.meeting.as_ref();
            return self.joined_leaf(node, &whole.at, met, vouched, w);
        }
        if parts
            .written
            .get(start)
            .is_some_and(|p| node.spelt_alike(p))
        {
            parts.next += 1;
            let vouched = &parts.finite[start..parts.next];
            let place = &parts.places[start];
            let met = place.meeting.as_ref();
            return self.joined_leaf(node, &place.at, met, vouched, w);
        }
        let Some(children) = join_children(node, w) else {
            return Route::no("a join's sentence holding no part the checker took");
        };
        let mut items = Vec::new();
        for child in &children {
            match self.joined_term(child, parts, w) {
                Route::Built(t) => items.push(t),
                Route::Declined(d) => return Route::Declined(d),
            }
        }
        Route::Built(super::super::expr::anonymous(items))
    }

    /// The proof of `node`, a part of a join or a run of its parts, by the
    /// line that says it (`at`), read at the names the claim is opened
    /// under where Lean states it under them, and turned where the record
    /// met the line and the part turned (`met`), with what each part it
    /// holds says of its own sets (`vouched`).
    fn joined_leaf(
        &self,
        node: &Node,
        at: &FirstAt,
        met: Option<&matching::Meeting>,
        vouched: &[FiniteSets],
        w: &Writer,
    ) -> Route<Printed> {
        // The part as the step's line states it, a count it gives as a
        // number at least 1 vouching for its own set, as the checker
        // recorded it (`CheckedTheorem::joined_finite`).
        let mut w = w.with_letters(w.letters.clone());
        for (set, why) in vouched.iter().flatten() {
            w.finite.entry(set.clone()).or_insert(why.clone());
        }
        let wanted = match w.formula(node) {
            Route::Built(s) => s,
            Route::Declined(d) => return Route::Declined(d),
        };
        // A part Lean's types make true, `A ∈ ℂ` of a letter in ℂ, is
        // `True`, and its line is written nowhere.
        if wanted.is_truth() {
            return Route::Built(Printed::constant(
                "trivial",
                super::super::doc::Source::Core,
                super::super::doc::LeanType::Prop,
            ));
        }
        let ProofSays { proof, says } = match self.said_here(at) {
            Route::Built(found) => found,
            Route::Declined(d) => return Route::Declined(d),
        };
        let proof = match met.filter(|m| !m.turns.is_empty()) {
            Some(met) => {
                match super::reasons::turned_as_met(proof, &says, node, &met.turns) {
                    Some(turned) => turned,
                    None => {
                        return Route::no(
                            "a part of a join turned where no lemma turns it",
                        )
                    }
                }
            }
            None => proof,
        };
        if super::super::doc::forms::relation_types_apart(&says, &wanted) {
            // A line that counts a set in ℕ∞, of a part this step counts in
            // ℕ, each set finite here: bridged by `Set.Finite.cast_ncard_eq`.
            let counted: Option<Vec<ShownFinite>> = node
                .walk()
                .iter()
                .filter(|n| n.notation() == CARDINALITY)
                .filter_map(|n| n.children().first())
                .filter(|set| self.writer.set_term(set).built().is_some())
                .map(|set| {
                    let why = finite::finite_by(&w.finite, set)?;
                    Some(ShownFinite {
                        set: self.writer.set_term(set).built()?,
                        proof: self.proof_of_finite(&why, set)?,
                    })
                })
                .collect();
            let across = counted.filter(|c| {
                !c.is_empty()
                    && says.has_count(super::super::doc::CountForm::Extended)
                    && wanted.has_count(super::super::doc::CountForm::Natural)
            });
            return match across {
                Some(finite) => {
                    Route::Built(super::super::tactics::by_term(forms_converted(
                        &proof,
                        &Conversion {
                            finite: &finite,
                            whole: &[],
                            bound: &[],
                            cast_powers: false,
                            identities: &[],
                            numeral_to_nat: false,
                        },
                        false,
                    )))
                }
                None => Route::no(
                    "a part of a join Lean states in another type than its line",
                ),
            };
        }
        Route::Built(proof)
    }

    /// `antisymmetry`: `le_antisymm` of the line that says the claim's left
    /// side is at most its right and the line that says the converse, as
    /// the checker paired them (`CheckedTheorem::antisymmetric`).
    pub(super) fn antisymmetry_proof(
        &self,
        line: usize,
        node: &Node,
        w: &Writer,
    ) -> Route<super::super::doc::Proof> {
        let Some(rec) = self.rec.antisymmetric.get(&line) else {
            return Route::no("an antisymmetry step the checker paired no lines for");
        };
        let wanted = match w.formula(node) {
            Route::Built(s) => s,
            Route::Declined(d) => return Route::Declined(d),
        };
        let mut proofs = Vec::new();
        for at in [&rec.below, &rec.above] {
            let ProofSays { proof, says } = match self.line_says(at) {
                Route::Built(found) => found,
                Route::Declined(d) => return Route::Declined(d),
            };
            if super::super::doc::forms::relation_types_apart(&says, &wanted) {
                return Route::no(
                    "an antisymmetry step's line in another type than its claim",
                );
            }
            proofs.push(proof);
        }
        Route::Built(doc::Proof::Term(Printed::applied(
            "le_antisymm",
            Source::Mathlib,
            proofs,
            LeanType::Prop,
        )))
    }

    /// `instantiate`, with the functions the header lets that the step cites
    /// (`header_functions_applied`): the instance proved as the checker read
    /// it (`Instantiated::met_trees`), each function rewritten by its equation
    /// where the instance names it, and in the goal where the claim does.
    pub(super) fn instance_with_headers(
        &self,
        just: &Justification,
        k: usize,
        node: &Node,
        writer: &Writer,
    ) -> Route<doc::Proof> {
        let headers = match self.header_functions_applied(just, &[]) {
            Route::Built(h) => h,
            Route::Declined(d) => return Route::Declined(d),
        };
        if headers.is_empty() {
            return self.instantiate(just, k, node, writer);
        }
        let Some(recorded) = self.rec.instantiated.get(&just.line) else {
            return Route::no("an instantiate the checker read no instance of");
        };
        let item = recorded.met_trees.item.clone();
        let says = match writer.formula(&item) {
            Route::Built(says) => says,
            Route::Declined(d) => return Route::Declined(d),
        };
        let proof = match self.instantiate(just, k, &item, writer) {
            Route::Built(p) => p,
            Route::Declined(d) => return Route::Declined(d),
        };
        let rewrites = |within: &Node, at: Option<doc::Location>| {
            let rules = header_rules(&headers, within);
            let mut args = vec![TacticArg::Rules(rules.clone())];
            args.extend(at.map(|at| TacticArg::At(vec![at])));
            (!rules.is_empty()).then(|| t::call("rw", args))
        };
        let mut steps = vec![Tactic::Have {
            name: HELD.to_string(),
            says,
            proof: Box::new(proof),
        }];
        let at_h = doc::Location::Hypothesis(HELD.to_string());
        steps.extend(rewrites(&item, Some(at_h)));
        steps.extend(rewrites(node, None));
        steps.push(Tactic::Exact(t::hyp(HELD)));
        Route::Built(doc::Proof::Block(steps))
    }

    /// `instantiate`: the "for all" line at the values given, each guard
    /// proved from where the checker found it supplied (`value_guard`), and
    /// an "if" in it applied where the claim is what it gives.
    pub(super) fn instantiate(
        &self,
        just: &Justification,
        k: usize,
        node: &Node,
        writer: &Writer,
    ) -> Route<super::super::doc::Proof> {
        let Some(target) = just
            .target
            .as_deref()
            .or(just.refs.first().map(String::as_str))
        else {
            return Route::no("an instantiate of no line");
        };
        // What the check found the step's lines hold, by which a value a
        // line says is an integer is that line's number (`integer_line`).
        *self.held_now.borrow_mut() = self.held_at(just.line);
        let stated = self.stated_claim(just.line, node);
        let claim = match stated {
            Some(printed) => Route::Built(printed),
            None => writer.formula(node),
        };
        // The sentence, or the part of one, of the line the checker found
        // the instance in (`CheckedTheorem::instantiated`).
        let Some(recorded) = self.rec.instantiated.get(&just.line) else {
            return Route::no(format!(
                "an instantiate of {target} the checker read no instance of"
            ));
        };
        let part = match self.line_part(&recorded.at) {
            Route::Built(p) => p,
            Route::Declined(d) => return Route::Declined(d),
        };
        // A "for all" read at the block's letter, with no values given, is
        // the instance itself; with values, they are given to the reading.
        let at_letter = recorded
            .at
            .sentence
            .is_some_and(|k| k >= self.written_sentences(&recorded.at.line));
        if at_letter && just.values.is_empty() {
            let instance = self.line_statement(&part);
            let page = part.node.clone();
            return self.instance_closed(
                node,
                claim,
                part.proof,
                instance,
                None,
                Some(&page),
                &recorded.meeting,
            );
        }
        let part = &part;
        let (line, name) = (&part.node, &part.proof);
        // The values as Lean gives them to the line's letters, each with
        // whether a guard's proof follows it.
        let mut given: Vec<(Printed, bool)> = Vec::new();
        let mut args: Vec<Printed> = Vec::new();
        // The values as the page gives them, each to its letter.
        let mut binding = Binding::new();
        let mut body = line;
        while matches!(body.notation(), FOR_ALL | FOR_ALL_SETS | FOR_ALL_GROUPS) {
            // For all groups K with identity i: the group's type and the
            // group on it, which Lean has of each letter that is a group.
            // Its identity is what Lean's 1 is there.
            if let (FOR_ALL_GROUPS, [group, identity, inner]) =
                (body.notation(), body.children())
            {
                for letter in [group, identity] {
                    let Some((_, value)) =
                        just.values.pairs().find(|(n, _)| *n == &*letter.text())
                    else {
                        return Route::no(format!("no value for {}", letter.text()));
                    };
                    let value = match self.tree(value) {
                        Route::Built(v) => v,
                        Route::Declined(d) => return Route::Declined(d),
                    };
                    binding.insert(Symbol::of(&letter.text()), value);
                }
                let given_group = &binding[&Symbol::of(&group.text())];
                match writer.group_given(given_group) {
                    Route::Built(parts) => {
                        given.extend(parts.iter().map(|p| (p.clone(), false)));
                        args.extend(parts);
                    }
                    Route::Declined(d) => return Route::Declined(d),
                }
                body = inner;
                continue;
            }
            // For all sets X: the set given it, `∀ X : Set α` taking no
            // guard after it.
            if let [letter, inner] = body.children() {
                let Some((_, given_set)) =
                    just.values.pairs().find(|(n, _)| *n == &*letter.text())
                else {
                    return Route::no(format!("no set given {}", letter.text()));
                };
                let value = match self.tree(given_set) {
                    Route::Built(v) => v,
                    Route::Declined(d) => return Route::Declined(d),
                };
                match writer.set_term(&value) {
                    Route::Built(p) => {
                        given.push((p.clone(), false));
                        args.push(p);
                    }
                    Route::Declined(d) => return Route::Declined(d),
                }
                binding.insert(Symbol::of(&letter.text()), value);
                body = inner;
                continue;
            }
            let [letter, set, inner] = body.children() else {
                break;
            };
            // A letter given no value is read at the claim's own letter where
            // the checker read it there (`Instantiated::at_claim`); otherwise
            // the claim is itself a "for all" the line says at the values
            // given, and keeps the letters given none.
            let value = match just.values.pairs().find(|(n, _)| *n == &*letter.text()) {
                Some((_, given)) => match self.tree(given) {
                    Route::Built(v) => v,
                    Route::Declined(d) => return Route::Declined(d),
                },
                None => match &recorded.at_claim {
                    Some(open) if open.letter == *letter.text() => open.claim.clone(),
                    _ if node.notation() == FOR_ALL => break,
                    _ => return Route::no(format!("no value for {}", letter.text())),
                },
            };
            // The set the letter is in, at the values given before it: for
            // all E ⊆ ℝ and g : E → ℝ, read at a set for E, g's own domain.
            let set = &matching::substitute_apart(set, &binding, writer.ctx);
            binding.insert(Symbol::of(&letter.text()), value.clone());
            // A function or map between sets: it, and that it maps the one
            // into the other. Asked before whether the set has members, as
            // where the quantifier is written (`Writer::quantified`).
            if let (FUNCTIONS_FROM, [from, to]) = (set.notation(), set.children()) {
                match self.function_given(writer, &value, from, to) {
                    Route::Built(p) => {
                        given.push((p.clone(), true));
                        args.push(p);
                    }
                    Route::Declined(d) => return Route::Declined(d),
                }
                let Some(guard) = self.value_guard(recorded, &letter.text()) else {
                    return Route::no(UNSUPPLIED_GUARD);
                };
                args.push(guard);
                body = inner;
                continue;
            }
            // A member of a set: the value, and that it is in the set.
            if let Some(members) = writer.members_of(set) {
                match writer.element_term(&value, &members) {
                    Route::Built(p) => {
                        given.push((p.clone(), true));
                        args.push(p);
                    }
                    Route::Declined(d) => return Route::Declined(d),
                }
                let Some(guard) = self.value_guard(recorded, &letter.text()) else {
                    return Route::no(UNSUPPLIED_GUARD);
                };
                args.push(guard);
                body = inner;
                continue;
            }
            let ty = if set.notation() == INTEGER_RANGE {
                super::super::templates::Num::Int
            } else {
                match super::super::expr::system_of(set) {
                    Some(s) => super::super::expr::letter_type(s),
                    None => {
                        return Route::no("a value of a letter of no number system")
                    }
                }
            };
            let guarded = !super::super::expr::whole_type(set);
            // A value of a wider type that a line says is in the letter's,
            // d·s(r) ∈ ℤ of rationals: the number that line gives, as a
            // citation's value is (`letter_given`).
            let fixed = match writer.number_fixed(&value, ty) {
                Route::Declined(d) => match self.integer_line(&value, ty) {
                    Some(line) => {
                        let printed = super::super::tactics::bracket(line.chosen(ty));
                        self.note_said_used(SaidUsed {
                            line,
                            value: value.clone(),
                        });
                        Route::Built(printed)
                    }
                    None => Route::Declined(d),
                },
                built => built,
            };
            match fixed {
                Route::Built(p) => {
                    given.push((p.clone(), guarded));
                    args.push(p);
                    if guarded {
                        match self.value_guard(recorded, &letter.text()) {
                            Some(g) => args.push(g),
                            None => return Route::no(UNSUPPLIED_GUARD),
                        }
                    }
                }
                Route::Declined(d) => return Route::Declined(d),
            }
            body = inner;
        }
        let taken_off = recorded.conditions.len();
        let instance = match self.writer.formula(line) {
            Route::Built(l) => lean_instance(&l, &given, taken_off),
            Route::Declined(d) => Route::Declined(d),
        };
        // Each condition the checker took off on the way to the claim, from
        // where it found it supplied, as Lean states it at the values.
        for (k, condition) in recorded.conditions.iter().enumerate() {
            let proof = match &instance {
                Route::Built(i) => {
                    let met = condition.meeting.as_ref();
                    let turned = met.filter(|m| m.turned_only());
                    match self.counts_apart(&condition.by, &i.conditions[k], met) {
                        Some(met) => met.built(),
                        None => self
                            .supplied_proof(&condition.by, &i.conditions[k], turned)
                            .built(),
                    }
                }
                Route::Declined(_) => None,
            };
            match proof {
                Some(p) => args.push(p),
                None => {
                    return Route::no("a condition of an instance no line supplies")
                }
            }
        }
        let instance = instance.map(|i| i.left);
        // What is left of the line once its letters are given and its
        // conditions taken off, at the values, as the step's lines write it.
        let ctx = self.writer.ctx;
        let left = (0..taken_off).try_fold(body, |at, _| {
            forward_side(at, ctx)
                .filter(|_| !ctx.biconditionals.contains(&at.notation()))
        });
        // Written as the checker read it at the values, what is left of the
        // instance (`Instantiated::met_trees`), where the line's body leaves
        // something once its conditions are taken off.
        let page = left.map(|_| recorded.met_trees.item.clone());
        let written = page.as_ref().and_then(|at| self.written_tree(at));
        let applied = Printed {
            kind: super::super::doc::TermKind::App {
                head: Box::new(name.clone()),
                args: args
                    .into_iter()
                    .map(super::super::doc::Arg::Explicit)
                    .collect(),
                explicit: false,
            },
            ty: Some(super::super::doc::LeanType::Prop),
        };
        let mut proof = super::super::tactics::bracket(applied);
        let (mut instance, mut written, mut page) = (instance, written, page);
        // A claim of several sentences the instance says together, "h(s) ∈ B
        // ∖ R. g(h(s)) = s." of "… and …": the checker met the claim whole
        // with it, and sentence k is its part k, `.1` or `.2`.
        let sentences = self
            .step_now
            .get()
            .map_or(1, |i| self.thm.steps[i].claim.sentences().len());
        let joined = page
            .as_ref()
            .filter(|p| sentences > 1 && parts_joined(p) == sentences)
            .cloned();
        // How the part alone met: only what stands in it is turned.
        let mut meeting = recorded.meeting.clone();
        if let (Some(whole), Route::Built(says)) = (&joined, &instance) {
            if let Some(part) = part_said(whole, says, k) {
                proof = fields(proof, &part.path);
                instance = Route::Built(part.says);
                written = written
                    .and_then(|w| part_said(whole, &w, k))
                    .map(|p| p.says);
                page = None;
                if let Some(at) = recorded.meeting.at_part(&part.at) {
                    meeting = at;
                }
            }
        }
        self.instance_closed(
            node,
            claim,
            proof,
            instance,
            written,
            page.as_ref(),
            &meeting,
        )
    }

    /// The proof of the claim `node`, which Lean states as `claim`, from
    /// `proof`, an instance of a line that
    /// Lean states as `instance`, by how the checker met the instance with
    /// the claim (`Instantiated::meeting`). Where Lean's statements of the
    /// two differ otherwise, the instance, turned where the checker turned
    /// it, is taken down to the claim's field where it is in ℂ, each
    /// complex operation read as the real one cast
    /// (`spelling::read_from_complex`); and otherwise reaches the claim by
    /// the closer whose Lean fact holds of the two, and is declined where
    /// none does. Before those rows, the instance as the step's lines
    /// write it at the values, `written`, read from the line and met with
    /// the claim, as a citation's is (`read_in_spelling`). Before that, a
    /// power the one writes as an integer power and the other to its
    /// exponent's `toNat` is converted as a citation's is (`forms_converted`),
    /// each exponent's fact from the record, `page` being the instance as a
    /// page formula at its values.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn instance_closed(
        &self,
        node: &Node,
        claim: Route<Printed>,
        proof: Printed,
        instance: Route<Printed>,
        written: Option<Printed>,
        page: Option<&Node>,
        meeting: &Meeting,
    ) -> Route<super::super::doc::Proof> {
        let lean = match (&instance, claim.clone()) {
            (Route::Built(says), Route::Built(wanted)) => Some((says.clone(), wanted)),
            _ => None,
        };
        // An instance Lean takes as the claim, once turned where the checker
        // turned it: a function applied worked out, a bound letter renamed, a
        // `set` letter read as its value, the types the same
        // (`forms::one_term_once_set`). `exact` checks just that.
        if let Some((says, wanted)) = &lean {
            let turned = meeting.turned;
            let facing = match turned {
                true => forms::turned_statement(says),
                false => says.clone(),
            };
            if forms::one_term_once_set(&facing, wanted, &self.set_values()) {
                let proof = match turned {
                    true => turned_proof(proof, says),
                    false => proof,
                };
                return Route::Built(super::super::doc::Proof::By(Tactic::Exact(
                    proof,
                )));
            }
        }
        // A value given as the number a line names, p := d·s(r) of `d·s(r) ∈
        // ℤ`, met as written: the step's proof first puts the claim in terms
        // of that number (`specs_in`, `proof_of`), and what is left is the
        // instance with its casts, as a citation so given is closed.
        // A root the instance writes as a complex power and the claim as a
        // real one, Heron's √(s·(s − a)·…) of a radicand a line shows at
        // least 0: crossed by the root's two forms (`roots_crossed`), and
        // no cast alone takes the one to the other.
        if let Some((says, wanted)) = &lean {
            if !self.roots_apart(says, wanted).is_empty() {
                return match self.roots_crossed(&proof, says, wanted) {
                    Some(by) => Route::Built(super::super::doc::Proof::By(by)),
                    None => {
                        Route::no("a root in two forms whose casts no tactic moves")
                    }
                };
            }
        }
        let met = meeting;
        let through_named = !self.specs_in(node, &self.said_used.borrow()).is_empty();
        if through_named && met.renamed_only() {
            return Route::Built(super::super::doc::Proof::By(
                super::super::tactics::exact_mod_cast(proof),
            ));
        }
        let met = match (instance, claim) {
            // Lean's statement of the instance is the claim's as Lean
            // writes both, once turned where the checker turned it, or
            // apart only in casts the writer placed; or the checker dropped
            // identity elements, which `simpa only` takes. Any other
            // difference is in the types Lean gives the line's letters, ℝ
            // for a claim in ℚ, which the writer does not name.
            (Route::Built(says), Route::Built(wanted)) => {
                let met = meeting;
                let lean_says = match met.turned {
                    true => forms::turned_statement(&says),
                    false => says.clone(),
                };
                let values = self.set_values();
                // Alike as written is alike in one type: `1 ≤ 1/2` in ℝ and
                // in ℚ are written alike and are two statements.
                let two_types = forms::relation_types_apart(&lean_says, &wanted);
                let lean_alike = (forms::written_alike(&lean_says, &wanted)
                    && !two_types)
                    || forms::casts_differ(&lean_says, &wanted, &values).is_some();
                match lean_alike || met.drops_identity() {
                    // The instance is the first tree (`Instantiated::met_trees`).
                    true => self.met_proof(
                        proof.clone(),
                        &says,
                        &wanted,
                        met,
                        matching::Tree::First,
                    ),
                    false => None,
                }
            }
            _ => None,
        };
        if let Some(proved) = met {
            return Route::Built(super::super::doc::Proof::By(proved.closer()));
        }
        if let (Some((says, wanted)), Some(page)) = (&lean, page) {
            if let Some(converted) = self.powers_converted_at(
                &[node, page],
                says,
                wanted,
                &proof,
                meeting.turned,
            ) {
                return Route::Built(converted);
            }
        }
        let read = match (&written, &lean) {
            (Some(written), Some((says, wanted))) => {
                let said = match one_statement(written, says) {
                    true => written,
                    false => says,
                };
                let claim = StepClaim {
                    printed: wanted,
                    stated: false,
                };
                // The instance is the first tree of its meeting, as an item is.
                let met = Some(meeting).filter(|m| m.turned_only());
                self.read_in_spelling(None, met, &proof, said, written, claim)
            }
            _ => None,
        };
        if let Some(read) = read {
            return Route::Built(read);
        }
        // The instance turned round where the checker turned it.
        let proof = faced(proof, facing_of_turned(meeting.turned));
        // An instance in a wider field than the claim's, ℝ for a claim in ℚ,
        // taken down to it by the writer's own conversion (`read_down`).
        let down = lean
            .as_ref()
            .and_then(|(says, wanted)| read_down(&proof, says, wanted));
        if let Some(down) = down {
            return Route::Built(super::super::doc::Proof::By(down));
        }
        // The two in one type, met by the checker: each closer where its
        // Lean fact holds of Lean's statements of them. An equation of
        // numbers whose casts `push_cast` all moves (the cast table) is the
        // instance once pushed in and put by the ring's laws,
        // `linear_combination`. Any other is declined.
        let Some((says, wanted)) = lean else {
            return several_ways(ListReason::CitedUnstated);
        };
        let says = match meeting.turned {
            true => super::super::doc::forms::turned_statement(&says),
            false => says,
        };
        // An instance that counts a set as some natural number, for a claim
        // that counts it finite (`count_witness_met`).
        if let Some(met) = self.count_witness_met(&proof, &says, &wanted) {
            return Route::Built(met);
        }
        let of_numbers = node.children().iter().all(|c| c.sort().is("number"));
        let pushed = super::super::casts::push_cast_moves_all_in_sides(&says)
            && super::super::casts::push_cast_moves_all_in_sides(&wanted);
        let atoms = same_ring_atoms(&says, &wanted, &self.set_values());
        Route::Built(super::super::doc::Proof::By(match node.notation() {
            EQUALITY if of_numbers && pushed && atoms => {
                ring_combination(&proof, &says, &wanted)
            }
            _ => {
                return several_ways(apart(
                    node,
                    &says,
                    &wanted,
                    &self.set_values(),
                    Some(Facing::Straight),
                ))
            }
        }))
    }

    /// The proof of `wanted`, a finite set's count in ℤ, `(U.ncard : ℤ) =
    /// j`, from `proof` of a statement that counts it as some natural
    /// number, `∃ m : ℕ, S.encard = m ∧ (m : ℤ) = j`
    /// (`Writer::count_equals_number`), S the set the claim counts or the
    /// value of the `set` letter it counts: the number taken out, the
    /// claim's set read as its value, its count in ℕ as the one in ℕ∞ in ℕ
    /// (`Set.ncard_def`), and the number's equation is the claim. None for
    /// any other two statements.
    pub(super) fn count_witness_met(
        &self,
        proof: &Printed,
        says: &Printed,
        wanted: &Printed,
    ) -> Option<super::super::doc::Proof> {
        let TermKind::Quantified {
            quant: super::super::doc::Quant::Exists,
            letter,
            guard: Some(guard),
            body,
            ..
        } = &says.kind
        else {
            return None;
        };
        let counted = |p: &Printed, form: CountForm| match &uncast(p).kind {
            TermKind::Count { set, form: f } if *f == form => Some((**set).clone()),
            _ => None,
        };
        let EquationSides { lhs: g_left, .. } = equation_sides(guard)?;
        let EquationSides {
            lhs: b_left,
            rhs: number,
        } = equation_sides(body)?;
        let EquationSides {
            lhs: w_left,
            rhs: w_right,
        } = equation_sides(wanted)?;
        let said_set = counted(g_left, CountForm::Extended)?;
        let claim_set = counted(w_left, CountForm::Natural)?;
        let named = matches!(&uncast(b_left).kind, TermKind::Letter(l) if l == letter);
        if !named || uncast(number).untyped() != uncast(w_right).untyped() {
            return None;
        }
        // The claim's set as the statement writes it, or the `set` letter
        // whose value it is, read as that value by the letter's equation.
        let mut rules = Vec::new();
        if claim_set.untyped() != said_set.untyped() {
            let TermKind::Letter(name) = &claim_set.kind else {
                return None;
            };
            let value = self.set_values().get(name)?.clone();
            if value.value.untyped() != said_set.untyped() {
                return None;
            }
            rules.push(t::hyp(&value.equation));
        }
        let (hm, he) = ("hm", "he");
        rules.extend([
            t::lemma("Set.ncard_def"),
            t::hyp(hm),
            t::lemma("ENat.toNat_coe"),
        ]);
        Some(super::super::doc::Proof::By(Tactic::Seq(vec![
            Tactic::Obtain {
                names: vec![letter.clone(), hm.to_string(), he.to_string()],
                says: None,
                from: proof.clone(),
            },
            t::call("rw", vec![t::rules(rules)]),
            Tactic::Exact(t::hyp(he)),
        ])))
    }

    /// The proof of `wanted`, a set's count as some natural number, `∃ m :
    /// ℕ, S.encard = m ∧ (m : ℤ) = j` (`Writer::count_equals_number`), from
    /// `proof` of a line that counts it in ℤ, `(S.ncard : ℤ) = j`, of a set
    /// shown finite: the number is the count in ℕ, which is the one in ℕ∞
    /// (`Set.Finite.cast_ncard_eq`), and the line says it is j. None for any
    /// other two statements, or where `set`, S as the page writes it, is
    /// not shown finite.
    pub(super) fn count_witness_made(
        &self,
        set: &Node,
        proof: &Printed,
        says: &Printed,
        wanted: &Printed,
    ) -> Option<Printed> {
        let TermKind::Quantified {
            quant: super::super::doc::Quant::Exists,
            guard: Some(guard),
            body,
            ..
        } = &wanted.kind
        else {
            return None;
        };
        let EquationSides { lhs: g_left, .. } = equation_sides(guard)?;
        // The number related to j by one relation in both, `(m : ℤ) = j` or
        // `(m : ℤ) ∣ |G|`.
        let sides = |p: &Printed| match &bare_term(p).kind {
            TermKind::Infix { op, lhs, rhs } => {
                Some((op.symbol, (**lhs).clone(), (**rhs).clone()))
            }
            _ => None,
        };
        let (owed_op, _, number) = sides(body)?;
        let (said_op, s_left, s_right) = sides(says)?;
        if owed_op != said_op {
            return None;
        }
        let (number, s_left, s_right) = (&number, &s_left, &s_right);
        let (
            TermKind::Count {
                set: owed,
                form: CountForm::Extended,
            },
            TermKind::Count {
                set: said,
                form: CountForm::Natural,
            },
        ) = (&uncast(g_left).kind, &uncast(s_left).kind)
        else {
            return None;
        };
        // The number alike, or alike once a numeral's `toNat` the one side
        // writes is worked out, `2 ^ (0 : ℤ).toNat` beside 2 ^ 0, as
        // `met_proof` works it out.
        let written = uncast(number).untyped() == uncast(s_right).untyped();
        let worked = numerals_worked(uncast(number)).untyped()
            == numerals_worked(uncast(s_right)).untyped();
        if owed.untyped() != said.untyped() || !worked {
            return None;
        }
        let proof = match written {
            true => proof.clone(),
            false => {
                let mut rules: Vec<&'static str> =
                    super::super::doc::forms::to_nat_rules(body)
                        .into_iter()
                        .collect();
                rules.extend(
                    super::super::casts::NUMERAL_CASTS
                        .iter()
                        .filter(|(from, _, _)| matches!(from, Num::Nat | Num::Int))
                        .map(|(_, _, lemma)| *lemma),
                );
                super::super::tactics::by_term(super::super::doc::Proof::By(
                    super::super::tactics::simpa_only(rules, proof.clone()),
                ))
            }
        };
        let finite = self.shown_finite(set)?;
        let counted = Printed::of(
            TermKind::Count {
                set: said.clone(),
                form: CountForm::Natural,
            },
            super::super::doc::LeanType::Num(super::super::templates::Num::Nat),
        );
        let equal = Printed::applied(
            "Eq.symm",
            super::super::doc::Source::Core,
            vec![cast_ncard_eq(&finite)],
            super::super::doc::LeanType::Prop,
        );
        Some(super::super::expr::anonymous(vec![counted, equal, proof]))
    }

    /// The proof of `claim`, a set's count in ℤ, `(T.ncard : ℤ) = j`, from
    /// `proof` of a statement that counts it in ℕ∞ at a value in ℕ₀,
    /// `T.encard = ((j.toNat : ℕ) : ℕ∞)`, as an item states `|Y| = m` of m
    /// ∈ ℕ₀: its count in ℕ is the one in ℕ∞ in ℕ (`Set.ncard_def`), of
    /// any set, and j its own `toNat` (`count_value_nonneg`). None for any
    /// other two statements.
    pub(super) fn count_value_met(
        &self,
        value: &Node,
        proof: &Printed,
        says: &Printed,
        claim: &Printed,
    ) -> Option<super::super::doc::Proof> {
        let nonneg = self.count_value_nonneg(value, says, claim)?;
        Some(super::super::doc::Proof::By(t::call(
            "rw",
            vec![t::rules(vec![
                t::lemma("Set.ncard_def"),
                proof.clone(),
                t::lemma("ENat.toNat_coe"),
                Printed::applied(
                    "Int.toNat_of_nonneg",
                    super::super::doc::Source::Mathlib,
                    vec![nonneg],
                    super::super::doc::LeanType::Prop,
                ),
            ])],
        )))
    }

    /// Of a statement `says` that counts a set in ℕ∞ at a value in ℕ₀,
    /// `T.encard = ((j.toNat : ℕ) : ℕ∞)`, and a claim that counts it in ℤ,
    /// `(T.ncard : ℤ) = j`, the proof that j is at 0 or above, as the page
    /// says (`nonneg_proof` of `value`, j as the page writes it): what
    /// `count_value_met` takes j's `toNat` off by. None for any other two
    /// statements.
    pub(super) fn count_value_nonneg(
        &self,
        value: &Node,
        says: &Printed,
        claim: &Printed,
    ) -> Option<Printed> {
        count_value_shape(says, claim)?;
        if raised_count(equation_sides(says)?.lhs).is_some() {
            return None;
        }
        self.nonneg_proof(value, &[])
    }

    /// The proof of `wanted`, a set's count in ℕ∞ at a value in ℕ₀,
    /// `S.encard = ((j.toNat : ℕ) : ℕ∞)`, from `proof` of a line that counts
    /// it in ℤ, `(S.ncard : ℤ) = j`: the count in ℕ∞ as the one in ℕ of a set
    /// shown finite (`Set.Finite.cast_ncard_eq`), j as that count by the
    /// line, and its `toNat` taken off (`Int.toNat_natCast`). None for any
    /// other two statements, or where `set`, S as the page writes it, is not
    /// shown finite.
    pub(super) fn count_value_made(
        &self,
        set: &Node,
        proof: &Printed,
        says: &Printed,
        wanted: &Printed,
    ) -> Option<super::super::doc::Proof> {
        count_value_shape(wanted, says)?;
        // A count the goal has in ℕ already needs no taking there.
        let mut rules = match raised_count(equation_sides(wanted)?.lhs) {
            Some(_) => Vec::new(),
            None => vec![t::backwards(cast_ncard_eq(&self.shown_finite(set)?))],
        };
        rules.push(t::forwards(t::hyp(HELD)));
        // The line's count taken to ℕ, `S.ncard = j.toNat`, and the goal's
        // count rewritten by it alone: j may stand inside S as well,
        // `{1, …, m}` counted as m, which rewriting j would change.
        let to_nat = Printed::applied(
            "congrArg",
            super::super::doc::Source::Core,
            vec![t::lemma("Int.toNat"), t::bracket(proof.clone())],
            super::super::doc::LeanType::Prop,
        );
        let at = TacticArg::At(vec![super::super::doc::Location::Hypothesis(
            HELD.to_string(),
        )]);
        Some(super::super::doc::Proof::By(t::on_h(
            &to_nat,
            vec![
                t::call(
                    "rw",
                    vec![t::rules(vec![t::lemma("Int.toNat_natCast")]), at],
                ),
                t::call("rw", vec![TacticArg::Rules(rules)]),
            ],
        )))
    }

    /// The defines among the lines a step cites, each as its equation says
    /// it: the checker reads such a step with them written out.
    pub(super) fn cited_defines(&self, refs: &[String]) -> Vec<CitedDefine> {
        let mut out: Vec<CitedDefine> = refs
            .iter()
            .filter(|r| self.thm.defines.iter().any(|d| d.label == **r))
            .flat_map(|r| self.trees.get(r).into_iter().flatten())
            .filter_map(|line| match line.node.children() {
                [name, value] if line.node.notation() == EQUALITY && name.is_name() => {
                    Some(CitedDefine {
                        name: name.clone(),
                        value: value.clone(),
                        proof: line.name.clone()?,
                        params: Vec::new(),
                        on_pairs: false,
                    })
                }
                _ => None,
            })
            .collect();
        out.extend(refs.iter().filter_map(|r| self.cited_function_define(r)));
        out
    }

    /// The defines among the lines a reason on `line` cites that the checker
    /// read it with written out (`CheckedTheorem::defines_read`), in the
    /// order they are written; declined where Lean has no equation of one.
    /// A function the header lets is written out by its equation at each
    /// argument the step applies it to (`header_functions_applied`), and is
    /// not among them.
    pub(super) fn defines_read(
        &self,
        line: usize,
        refs: &[String],
    ) -> Route<Vec<CitedDefine>> {
        let cited = self.cited_defines(refs);
        let headers: Vec<String> = refs
            .iter()
            .filter(|r| self.header_function_named(r).is_some())
            .filter_map(|r| self.thm.defines.iter().find(|d| d.label == *r))
            .filter_map(|d| corpus::define_parts(&d.text).built())
            .flat_map(|parts| parts.names())
            .collect();
        let mut out = Vec::new();
        for name in self.rec.defines_read.get(&line).into_iter().flatten() {
            match cited.iter().find(|d| *d.name.text() == **name) {
                Some(d) => out.push(d.clone()),
                None if headers.contains(name) => {}
                // One of the file's, which Lean writes out where it stands.
                None if self.rec.outside.iter().any(|(n, _)| **n == **name) => {}
                None => {
                    return Route::no(format!(
                        "{name}, a define the checker read written out, which Lean has no equation of"
                    ))
                }
            }
        }
        Route::Built(out)
    }

    /// A define of a function of one argument `param` on page line `line`,
    /// as the checker reads it apart: the set the argument runs over and
    /// the value. The set is a number system or a range, or else a set of
    /// numbers, X of X ⊆ ℤ; the value is what the line reads besides the set
    /// and the argument, a value that is itself a set of numbers, {|x| : x ∈
    /// 𝒫{1, …, k}}, not taken for the set.
    pub(super) fn function_read(
        &self,
        line: usize,
        param: &str,
    ) -> Route<FunctionRead> {
        let read: Vec<&Node> = self
            .rec
            .page
            .entries()
            .filter(|(key, _)| key.line == line)
            .map(|(_, node)| node)
            .collect();
        let argument = |n: &Node| n.is_name() && *n.text() == *param;
        let Some(domain) = read
            .iter()
            .copied()
            .find(|n| system_or_range(n))
            .or_else(|| {
                read.iter()
                    .copied()
                    .find(|n| !argument(n) && self.numbers_set(n))
            })
            // A set of other members, H of `for c ∈ H` a subgroup's
            // elements: the define is a map on their type. The domain
            // names no argument, which the rule, a set itself perhaps,
            // g[B ∖ f[X]] of `for X ⊆ A`, does.
            .or_else(|| {
                read.iter().copied().find(|n| {
                    !argument(n)
                        && !n.names().iter().any(|m| *m == *param)
                        && self.writer.set_members(n).is_some()
                })
            })
        else {
            return Route::no("a define of a function on other than a number system");
        };
        let bodies: Vec<&Node> = read
            .iter()
            .copied()
            .filter(|n| !ptr::eq(*n, domain) && !argument(n))
            .collect();
        // A value that is the argument itself, f(n) = n, is read once with it.
        let identity = read.iter().copied().find(|n| argument(n));
        let body = match (bodies.as_slice(), identity) {
            ([body], _) => *body,
            ([], Some(arg)) => arg,
            _ => {
                return Route::no(
                    "a define whose value the checker did not read as one term",
                )
            }
        };
        Route::Built(FunctionRead {
            domain: domain.clone(),
            body: body.clone(),
        })
    }

    /// Whether a term is a set of numbers as the writer writes it, X of X ⊆
    /// ℤ.
    pub(super) fn numbers_set(&self, n: &Node) -> bool {
        matches!(
            self.writer.set_members(n),
            Some(super::super::expr::Members::Numbers(_))
        )
    }

    /// A define of a function a step cites by its label, q(j) = F(j)²: its
    /// name, its body as the checker read it, its arguments and the name of
    /// the line Lean's `set` gives it; None for any other reference.
    pub(super) fn cited_function_define(&self, label: &str) -> Option<CitedDefine> {
        let line = self
            .thm
            .defines
            .iter()
            .find(|d| d.label == label && self.rec.opened_in_proof(self.thm, d))?;
        let Route::Built(DefineParts::One(def)) = corpus::define_parts(&line.text)
        else {
            return None;
        };
        if def.params.is_empty() {
            return None;
        }
        let body = rule_tree(&def.body, line, self.rec)?;
        let proof = self.named.get(label)?.first()?.clone();
        Some(CitedDefine {
            name: Node::name(Sort::none(), &def.name),
            value: body,
            proof,
            params: def.params.iter().map(|p| p.name.clone()).collect(),
            on_pairs: def.pairs.is_some(),
        })
    }

    /// A line with a cited define put in: its name for its value, or each
    /// application q(a) or c(a, b) of a function's for its body there.
    pub(super) fn put_define(&self, node: &Node, d: &CitedDefine) -> Node {
        if d.params.is_empty() {
            return put_for(node, &d.name, &d.value);
        }
        if matches!(node.notation(), APPLICATION | APPLICATION_TO_SEVERAL) {
            if let Some((f, args)) = node.children().split_first() {
                let args = matching::values_given(d.on_pairs, args)
                    .filter(|args| args.len() == d.params.len());
                if let (true, Some(args)) =
                    (f.is_name() && f.text() == d.name.text(), args)
                {
                    let put: Binding = d
                        .params
                        .iter()
                        .zip(args)
                        .map(|(p, a)| (Symbol::of(p), self.put_define(a, d)))
                        .collect();
                    return matching::substitute_apart_by(
                        &d.value,
                        &put,
                        &self.sources.grammar.binders(),
                    );
                }
            }
        }
        if node.children().is_empty() {
            return node.clone();
        }
        node.with_children(
            node.children()
                .iter()
                .map(|c| self.put_define(c, d))
                .collect(),
        )
    }
}

/// Each relation a chain going up is built from, as Lean writes it, with
/// set.mm's label for it, which the rules read relations by.
const CHAIN_RELATIONS: [(&str, &str); 3] = [("=", "wceq"), ("≤", "cle"), ("<", "clt")];

/// The relation a run of a chain going up and its next link make together,
/// as Lean writes it (`rules::link_composed`). None for any other pair.
fn link_composed(above: &str, link: &str) -> Option<&'static str> {
    let label = |symbol: &str| {
        CHAIN_RELATIONS
            .iter()
            .find(|(s, _)| *s == symbol)
            .map(|(_, l)| *l)
    };
    let joined = rules::link_composed(label(above)?, label(link)?)?;
    CHAIN_RELATIONS
        .iter()
        .find(|(_, l)| *l == joined)
        .map(|(s, _)| *s)
}

/// Mathlib's transitivity joining a proof of the run above, `above`, and one
/// of the next link, `link`, each `=`, `≤` or `<`. None for any other pair.
fn transitivity(above: &str, link: &str) -> Option<&'static str> {
    Some(match (above, link) {
        ("=", "=") => "Eq.trans",
        ("=", "≤") => "Eq.trans_le",
        ("=", "<") => "Eq.trans_lt",
        ("≤", "=") => "LE.le.trans_eq",
        ("≤", "≤") => "le_trans",
        ("≤", "<") => "lt_of_le_of_lt",
        ("<", "=") => "LT.lt.trans_eq",
        ("<", "≤") => "lt_of_lt_of_le",
        ("<", "<") => "lt_trans",
        _ => return None,
    })
}

/// A term with its casts and brackets taken off, `((S.ncard : ℕ) : ℤ)` as
/// `S.ncard`.
fn uncast(p: &Printed) -> &Printed {
    match &p.kind {
        TermKind::Cast { inner, .. } | TermKind::Paren(inner) => uncast(inner),
        _ => p,
    }
}

/// The set of a finite set's count in ℕ taken into ℕ∞, `((S.ncard : ℕ) :
/// ℕ∞)`, as a calculation in ℕ∞ writes it. None for any other term.
fn raised_count(p: &Printed) -> Option<&Printed> {
    let extended = matches!(p.ty, Some(super::super::doc::LeanType::ENat));
    match &uncast(p).kind {
        TermKind::Count {
            set,
            form: CountForm::Natural,
        } if extended => Some(set),
        _ => None,
    }
}

/// Whether `extended` counts a set in ℕ∞ at a value in ℕ₀, `S.encard =
/// ((j.toNat : ℕ) : ℕ∞)`, and `natural` the same set in ℤ at the same
/// value, `(S.ncard : ℤ) = j`: the two forms of one count the writer
/// meets (`count_value_met`, `count_value_made`). None otherwise.
pub(super) fn count_value_shape(extended: &Printed, natural: &Printed) -> Option<()> {
    let EquationSides {
        lhs: e_left,
        rhs: e_right,
    } = equation_sides(extended)?;
    let EquationSides {
        lhs: n_left,
        rhs: n_right,
    } = equation_sides(natural)?;
    let counted = |p: &Printed, form: CountForm| match &uncast(p).kind {
        TermKind::Count { set, form: f } if *f == form => Some((**set).clone()),
        _ => None,
    };
    let e_set = counted(e_left, CountForm::Extended)
        .or_else(|| raised_count(e_left).cloned())?;
    let n_set = counted(n_left, CountForm::Natural)?;
    let TermKind::ToNat(j) = &uncast(e_right).kind else {
        return None;
    };
    (e_set.untyped() == n_set.untyped()
        && uncast(j).untyped() == uncast(n_right).untyped())
    .then_some(())
}

/// The proof of `wanted`, a set's count in ℕ∞ at a value in ℕ₀, `S.encard
/// = ((j.toNat : ℕ) : ℕ∞)`, from `proof` of a statement that counts it as
/// some natural number, `∃ m : ℕ, S.encard = m ∧ (m : ℤ) = j`: the count is
/// that number, which is j, whose `toNat` is the number again
/// (`Int.toNat_natCast`). Of any set. None for any other two statements.
pub(super) fn witness_to_value(
    proof: &Printed,
    says: &Printed,
    wanted: &Printed,
) -> Option<super::super::doc::Proof> {
    let TermKind::Quantified {
        quant: super::super::doc::Quant::Exists,
        letter,
        guard: Some(guard),
        body,
        ..
    } = &says.kind
    else {
        return None;
    };
    let EquationSides { lhs: g_left, .. } = equation_sides(guard)?;
    let EquationSides {
        lhs: b_left,
        rhs: number,
    } = equation_sides(body)?;
    let EquationSides {
        lhs: w_left,
        rhs: w_right,
    } = equation_sides(wanted)?;
    let counted = |p: &Printed| match &uncast(p).kind {
        TermKind::Count {
            set,
            form: CountForm::Extended,
        } => Some((**set).clone()),
        _ => None,
    };
    let TermKind::ToNat(j) = &uncast(w_right).kind else {
        return None;
    };
    let named = matches!(&uncast(b_left).kind, TermKind::Letter(l) if l == letter);
    if !named
        || counted(g_left)?.untyped() != counted(w_left)?.untyped()
        || uncast(number).untyped() != uncast(j).untyped()
    {
        return None;
    }
    let (hm, he) = ("hm", "he");
    Some(super::super::doc::Proof::By(Tactic::Seq(vec![
        Tactic::Obtain {
            names: vec![letter.clone(), hm.to_string(), he.to_string()],
            says: None,
            from: proof.clone(),
        },
        t::call(
            "rw",
            vec![TacticArg::Rules(vec![
                t::forwards(t::hyp(hm)),
                t::backwards(t::hyp(he)),
                t::forwards(t::lemma("Int.toNat_natCast")),
            ])],
        ),
    ])))
}

/// The term with each `toNat` of a term with no letter, a numeral's, taken
/// off: what `Int.reduceToNat` works out, `(0 : ℤ).toNat` as 0.
fn numerals_worked(p: &Printed) -> Printed {
    if let TermKind::ToNat(inner) = &p.kind {
        if !inner.lettered() {
            return numerals_worked(inner);
        }
    }
    let mut out = p.clone();
    for child in out.children_mut() {
        *child = numerals_worked(child);
    }
    out
}

/// A sum of a function the header lets, `hyp` its equation, said term by
/// term by that equation at the sum's index `index`: `Finset.sum_congr (f :=
/// q) rfl (by intro k hyp; exact hD1 k (by simp only [Finset.mem_Icc] at hyp ⊢;
/// omega))`, the index's fact read off its place in the range. It names the
/// function, so that of several sums a rewrite finds one still of it.
fn sum_term_by_term(hyp: &str, function: &str, index: &str) -> Printed {
    let k = super::super::names::letter(index);
    let in_domain = t::by_term(doc::Proof::By(Tactic::Seq(vec![
        t::simp_only(
            false,
            None,
            vec![t::forwards(t::lemma("Finset.mem_Icc"))],
            Some(t::at_h(true)),
        ),
        t::call("omega", vec![]),
    ])));
    let term = t::by_term(doc::Proof::By(Tactic::Seq(vec![
        Tactic::Intro(vec![k.clone(), HELD.to_string()]),
        Tactic::Exact(super::terms::hyp_applied(hyp, vec![t::hyp(&k), in_domain])),
    ])));
    let rfl = Printed::constant(
        "rfl",
        super::super::doc::Source::Core,
        super::super::doc::LeanType::Prop,
    );
    Printed::of(
        TermKind::App {
            head: Box::new(Printed::head("Finset.sum_congr", Source::Mathlib)),
            args: vec![
                doc::Arg::Named {
                    name: "f".to_string(),
                    value: t::hyp(&super::super::names::letter(function)),
                },
                doc::Arg::Explicit(rfl),
                doc::Arg::Explicit(term),
            ],
            explicit: false,
        },
        LeanType::Prop,
    )
}

/// The two sides of an equation as Lean writes it; None for any other
/// statement.
pub(super) fn equation_sides(p: &Printed) -> Option<EquationSides<'_>> {
    match &p.kind {
        TermKind::Infix { op, lhs, rhs } if op.symbol == "=" => {
            Some(EquationSides { lhs, rhs })
        }
        TermKind::Paren(inner) => equation_sides(inner),
        _ => None,
    }
}

/// The two sides of an equation as Lean writes it, `a` and `b` of `a = b`.
pub(super) struct EquationSides<'p> {
    pub(super) lhs: &'p Printed,
    pub(super) rhs: &'p Printed,
}

/// One sentence of a `join` step's claim as the checker took it apart: its
/// parts as the page writes them (`CheckedTheorem::joined_claim`), where
/// each stands (`CheckedTheorem::joined`), and the runs one line states
/// whole (`CheckedTheorem::joined_wholes`), with how many of its parts the
/// proof has taken so far.
pub(super) struct JoinParts<'r> {
    pub(super) written: &'r [Node],
    pub(super) places: &'r [JoinedPart],
    /// What each part says of its own sets
    /// (`CheckedTheorem::joined_finite`).
    pub(super) finite: &'r [FiniteSets],
    /// The step's runs, each placed among the whole claim's parts.
    pub(super) wholes: &'r [JoinedWhole],
    /// Where the sentence's first part stands among the whole claim's.
    pub(super) first: usize,
    pub(super) next: usize,
}

impl<'r> JoinParts<'r> {
    /// The run one line states whole that `node` is, beginning at the next
    /// part: one the record begins there, of as many parts as `node` holds.
    fn whole_at(&self, node: &Node, w: &Writer) -> Option<&'r JoinedWhole> {
        let here = self.first + self.next;
        let whole = self.wholes.iter().find(|h| h.first == here)?;
        (self.span(node, self.next, w) == Some(whole.count)).then_some(whole)
    }

    /// How many of the sentence's parts `node` holds, the first of them
    /// the one at `from`; None where its parts are not the next ones.
    fn span(&self, node: &Node, from: usize, w: &Writer) -> Option<usize> {
        if self.written.get(from).is_some_and(|p| node.spelt_alike(p)) {
            return Some(1);
        }
        let mut held = 0;
        for child in &join_children(node, w)? {
            held += self.span(child, from + held, w)?;
        }
        Some(held)
    }
}

/// What a sentence of a join joins: the two sides of its "and", or the
/// links of its chain, `a = b` and `b = c` of `a = b = c`, as the checker
/// reads a chain (`page::chain_links`) and the writer joins them. None of
/// anything else.
fn join_children(node: &Node, w: &Writer) -> Option<Vec<Node>> {
    match w.and_sides(node) {
        Some(AndSides { left, right }) => Some(vec![left.clone(), right.clone()]),
        None => page::chain_links(w.grammar, node),
    }
}
