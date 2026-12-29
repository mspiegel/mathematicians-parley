//! Citing items and substituting.

use std::iter::Peekable;
use std::vec;

use super::unfolds::{PutFor, RecordedSupply};
use super::*;
use crate::checker::record::{
    Condition, Exhibit, Facing, Instantiated, SubstitutedInto, Supplied, SuppliedBy,
};
use crate::citing::Implication;
use crate::corpus::Source;
use crate::matching::Meeting;
use crate::matching::Tree;
use crate::metamath::matcher::{reorders, Reads};
use crate::metamath::tables::{Leaf, Row};

/// A proof of one tree to be carried to another as the checker met them.
#[derive(Clone, Copy)]
pub(in crate::metamath) struct Carry<'c> {
    /// What the proof in hand proves.
    pub(in crate::metamath) said: &'c Rpn,
    /// What is wanted of it.
    pub(in crate::metamath) wanted: &'c Rpn,
    /// How the checker met the two.
    pub(in crate::metamath) met: &'c Meeting,
    /// Which of the meeting's trees `said` is.
    pub(in crate::metamath) said_in: Tree,
}

/// A way of carrying a proof across the rest of a meeting, `met_as` or
/// `met_carried`, with `met_as`'s arguments.
pub(in crate::metamath) type CarryBy<'a> = fn(
    &mut Elaborator<'a>,
    &Rpn,
    Proof,
    &Rpn,
    &Meeting,
    Tree,
    &Rpn,
    &Facts,
) -> Checked<Option<Proof>>;

/// One fact an exhibit asks of its values, at those values, with its proof
/// (`shown_body`).
pub(in crate::metamath) struct ShownPart {
    pub(in crate::metamath) want: Rpn,
    pub(in crate::metamath) proof: Proof,
}

impl<'a> Elaborator<'a> {
    /// What an item states, however the database says it is supplied.
    ///
    /// An item with no target is assumed: nothing in the library has its
    /// shape, and the file says so at its head. An item that has one and
    /// whose every clause misses is an error: the field says where the claim
    /// lands, and it does not land there.
    pub fn cite_item(
        &mut self,
        step: &Step,
        goal: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        item: Item<'a>,
    ) -> Checked<Route<Proof>> {
        // An item this corpus proves is applied the way a cited one is,
        // however the step reaches it.
        if let Item::Theorem(t) = item {
            return self.cite_corpus(step, goal, scope, facts, t).map(Built);
        }
        let Item::Record(record) = item else {
            unreachable!()
        };
        let labels = self.cited_labels(step, record)?;
        let seed = self.filling(step, record)?;
        let facts = &self.with_reflexive(step, record, scope, facts)?;
        let facts = &self.with_defined_types(step, record, scope, facts)?;
        // The facts the checker recorded as supplying the item's hypotheses,
        // which discharge the lemma's antecedents that are those hypotheses.
        let recorded = self.recorded_hypotheses(step, scope, facts)?;
        let items =
            self.item_hypotheses(step, record, &labels, recorded.items, scope, facts)?;
        let given = recorded.facts;
        let facts = &facts.with(&given);
        let kept = self.hypotheses_given.replace(given);
        let kept_items = self.item_facts.replace(items);
        // The sentence obtained from, by the lemma the record pairs it with;
        // where the record names a witness the lemmas build together, as
        // they build it.
        let found = match self.obtained_library(step, goal, scope, facts, record, &seed)
        {
            Ok(Some(p)) => Ok(Built(p)),
            Ok(None) => self.by_lemmas(&labels, goal, scope, facts, step, Some(&seed)),
            Err(e) => Err(e),
        };
        self.hypotheses_given = kept;
        self.item_facts = kept_items;
        let assembled = found?;
        if !assembled.is_declined() {
            return Ok(assembled);
        }
        if !labels.is_empty() {
            // The item names itself, and what its labels did not reach is
            // said as it stands.
            let wanted = if step.just.head.to_string() == "obtain" {
                format!("what {} obtains", step.called())
            } else {
                self.render(&self.rpn(&self.to_term(goal)))
            };
            return Err(self.defect(
                step.line,
                format!(
                    "{}:{}'s metamath-proof names {}, and none of them reaches {wanted}",
                    item_kind(item),
                    record.qualified(),
                    labels.join(", ")
                ),
            ));
        }
        Err(self.untargeted(step, record))
    }

    /// An item the database gives no target for: nothing builds what it
    /// says, and the build takes nothing as stated, so citing it stops here.
    /// The lemmas an item's target names, each one the library this build
    /// read holds. A building of one theorem reads `proved.mm` as it was
    /// last written, so a lemma added to `corpus/metamath-bridges/` since is not there
    /// until a whole build writes it.
    pub(super) fn target_labels(
        &self,
        step: &Step,
        item: &Record,
    ) -> Checked<Vec<String>> {
        let labels = targets::clauses(item);
        if let Some(missing) = labels.iter().find(|l| !self.b.sigs.contains_key(l)) {
            return Err(self.defect(
                step.line,
                format!(
                    "{}:{}'s metamath-proof names {missing}, which neither set.mm nor proved.mm as built holds: a lemma of corpus/metamath-bridges/ reaches proved.mm when everything is built with `parley build metamath`",
                    item_kind(Item::Record(item)),
                    item.qualified()
                ),
            ));
        }
        Ok(labels)
    }

    /// The lemmas that prove what the step's citation of `item` takes: the
    /// lemma of each sentence the checker read the claim as taking
    /// (`Cited::concluded`), or of each sentence of the group an obtain
    /// takes whole, as the record pairs its sentences with its lemmas
    /// (`targets::sentence_lemmas`): gcd's four sentences from three
    /// lemmas, its second and third two parts of gcddvds. Each lemma once,
    /// in order.
    pub(super) fn cited_labels(
        &self,
        step: &Step,
        item: &Record,
    ) -> Checked<Vec<String>> {
        let labels = self.target_labels(step, item)?;
        let paired = targets::sentence_lemmas(item).map_err(|why| {
            self.defect(step.line, format!("{}: {why}", item.qualified()))
        })?;
        let library = self.item_library();
        let Some(groups) = library.groups(&item.qualified()) else {
            return Ok(labels);
        };
        let sentences: usize = groups.iter().map(|g| g.gives.len()).sum();
        if paired.len() != sentences {
            return Err(self.unreached(
                step.line,
                format!(
                    "{} says {} sentences to the checker, and its record pairs {} with lemmas",
                    item.qualified(),
                    sentences,
                    paired.len()
                ),
            ));
        }
        let cited = self.cited_here(step, &item.qualified())?;
        let taken: Vec<usize> = if cited.concluded.is_empty() {
            let before: usize =
                groups[..cited.group].iter().map(|g| g.gives.len()).sum();
            (before..before + groups[cited.group].gives.len()).collect()
        } else {
            cited.concluded.iter().map(|c| c.sentence).collect()
        };
        let mut out: Vec<String> = Vec::new();
        for label in taken.into_iter().flat_map(|s| paired[s].labels.clone()) {
            if !out.contains(&label) {
                out.push(label);
            }
        }
        Ok(out)
    }

    /// Whether the step's citation of `item`, a record that is no
    /// definition, reads a biconditional backwards to a "there is" the
    /// checker shows at a witness (`Unfolding::Witnessed`): `n is even ↔
    /// there is k ∈ ℤ with n = 2k` cited from 0 = 2·0. The step is then
    /// built as a definition's is, the "there is" shown at the witness and
    /// folded into the claim (`conclude`), whatever the record's kind.
    pub(super) fn shown_at_witness(
        &mut self,
        step: &Step,
        item: &'a Record,
    ) -> Checked<bool> {
        let Some(lemma) = self.cited_labels(step, item)?.into_iter().next() else {
            return Ok(false);
        };
        let mut whole = self.statement(&lemma);
        while whole.label() == Some("wi") {
            whole = whole.children()[1].clone();
        }
        let existence = whole.label() == Some("wb")
            && whole
                .children()
                .iter()
                .any(|side| side.label() == Some("wrex"));
        Ok(existence && self.reading(item, step)? == Way::Conclude)
    }

    pub(super) fn untargeted(&self, step: &Step, item: &Record) -> Problem {
        self.defect(
            step.line,
            format!(
                "{} cites {}:{}, which the database gives no metamath-proof for, and nothing is taken as stated",
                step.called(),
                item_kind(Item::Record(item)),
                item.qualified()
            ),
        )
    }

    /// A sentence of an item, read in the item's own names and then said at
    /// this step: each name the step's citation fixes (`citing::obtained`) is
    /// what it stands for, and a function letter standing for a rule is that
    /// rule where the sentence applies it. `x(n) ≤ B` of
    /// `convergent-bounded`, with x the partial sums of 1/k, is
    /// Σ(k = 1 to n) 1/k ≤ B.
    ///
    /// The citation is read as the checker reads it: the lines the step
    /// names, its requires lines, and the values its justification gives.
    /// An item that gives no "there is" from them is a defect, which the
    /// checker reports of the same step.
    pub(crate) fn item_sentence_here(
        &mut self,
        step: &Step,
        item: &'a Record,
        said: &Written,
    ) -> Checked<Node> {
        let binding = self.matched_here(step, item)?;
        let library = self.item_library();
        let node = self.in_its_names(Item::Record(item), |me| me.read_one(said))?;
        Ok(filled(&node, &binding, &library.ctx))
    }

    /// What each letter of a record a step cites stands for at that step,
    /// as the checker reads the citation (`citing`): the values its
    /// justification gives, and what the step's lines, its requires lines and,
    /// where it does not obtain, its claim fix. A letter is the record's own
    /// whatever the proof calls its letters, so a record's `k` is what the
    /// citation makes it and never the proof's `k`.
    ///
    /// A step that obtains takes the record's "there is" (`obtained`), and a
    /// record that gives none from what the step names is a defect, which the
    /// checker reports of the same step. Any other step concludes what it
    /// claims (`taken`); where no clause does, the binding is what the step
    /// writes, and the step fails further on, where it can say why.
    pub(crate) fn matched_here(
        &mut self,
        step: &Step,
        item: &'a Record,
    ) -> Checked<NodeBinding> {
        let cited = self.cited_here(step, &item.qualified())?;
        // The search's reading, which keeps the page's defined names, with
        // what the citation's own pairs give the letters it leaves out.
        Ok(cited.binding_with_written().into_iter().collect())
    }

    /// The checker's reading of the citation of `item`, by its full name,
    /// that `step` makes (`CheckedTheorem::cited`): a step's own, or a
    /// requires line's read as the step it would be. The build refuses what
    /// the checker refuses, so a citation it builds is one the checker read.
    /// The values the checker read an exhibit as showing, for the sentence
    /// the build proves, its last: what each letter of its "there is" is
    /// put to, by the variable the letter stands for
    /// (`CheckedTheorem::exhibited`).
    pub(in crate::metamath) fn exhibited_here(
        &mut self,
        step: &Step,
    ) -> Checked<IndexMap<Rpn, Rpn>> {
        let Exhibit { values, shown } = self.exhibit_read(step)?;
        // A group is given by its structure, which its identity comes with.
        let groups: Vec<&[Node]> = shown
            .iter()
            .filter(|s| s.want.notation() == IS_A_GROUP)
            .map(|s| s.want.children())
            .collect();
        let mut out = IndexMap::new();
        for (letter, value) in &values {
            if groups.iter().any(|g| g[1].text() == *letter) {
                continue;
            }
            let mark = t!(self.binder_var(letter)?, "cv");
            let value = if groups.iter().any(|g| g[0].text() == *letter) {
                self.structure_named(value)?
            } else {
                self.term(value)?
            };
            out.insert(mark, value);
        }
        Ok(out)
    }

    /// The checker's reading of the citation `step` makes, whatever it
    /// cites: a step's own, or a requires line's read as the step it would
    /// be. None where it cites no item.
    /// What the checker read an `exhibit` step as showing (`Exhibit`): of
    /// the first sentence of its claim it read a "there is" in, as the Lean
    /// writer reads it.
    pub(in crate::metamath) fn exhibit_read(&self, step: &Step) -> Checked<Exhibit> {
        self.checked
            .exhibited
            .get(&step.just.line)
            .and_then(|all| all.iter().flatten().next())
            .cloned()
            .ok_or_else(|| {
                self.unreached(
                    step.line,
                    "the checker reads no value this exhibit shows",
                )
            })
    }

    /// ( scope -> want ), one fact an exhibit asks of its values, from what
    /// the checker recorded as showing it (`Exhibit::shown`), carried as
    /// the record says the two meet (`supplied_proof`); `values` are the
    /// ones the checker read the fact at.
    pub(in crate::metamath) fn shown_proof(
        &mut self,
        step: &Step,
        shown: &Supplied,
        values: &NodeBinding,
        want: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Proof> {
        let recorded = RecordedSupply {
            supplied: shown,
            values,
        };
        match self.supplied_proof(
            step,
            &shown.by,
            Some(recorded),
            want,
            scope,
            facts,
        )? {
            Some(p) => Ok(p),
            None => Err(self.unreached(
                step.line,
                format!(
                    "what the checker recorded as showing {} does not give it",
                    self.render(want)
                ),
            )),
        }
    }

    /// ( scope -> body ), what an exhibit's "there is" says of its values,
    /// from the facts the checker recorded for the parts of its "and" in
    /// turn (`shown_proof`), each the recorded statement at the exhibited
    /// `values`, its equation turned where set.mm writes it the other way
    /// round (`turned`). The body is taken apart as far as the parts go and no
    /// further: "n is odd" is one part, though set.mm writes it as an "and".
    /// A body that says nothing, "there is s ∈ S", holds outright.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::metamath) fn shown_body(
        &mut self,
        step: &Step,
        body: &Term,
        shown: &[Supplied],
        values: &NodeBinding,
        turned: bool,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Proof> {
        if self.rpn(body).alone() == Some("wtru") && shown.is_empty() {
            return Ok(pf!(self.b; "wtru", scope, "tru", "a1i"));
        }
        let library = self.item_library();
        let mut parts = Vec::new();
        for s in shown {
            let at = filled(&s.want, values, &library.ctx);
            // Shown as the page writes it, as the checker met it, and then
            // turned as set.mm writes the lemma (`Row::Turned`).
            let mut want = self.term(&at)?;
            let mut proof = self.shown_proof(step, s, values, &want, scope, facts)?;
            if turned {
                let turned = Self::body_turned(&self.to_term(&want));
                let Built(across) = self.congruence(
                    &self.to_term(&want),
                    &turned,
                    scope,
                    facts,
                    Some(step),
                    &Leaf::Rows(vec![Row::Turned]),
                )?
                else {
                    return Err(self.unreached(
                        step.line,
                        "a part of the body is no equation to turn as the record says",
                    ));
                };
                let next = self.rpn(&turned);
                proof = pf!(self.b; scope, want, next, proof, across, "mpbid");
                want = next;
            }
            parts.push(ShownPart { want, proof });
        }
        // Each product's factors the other way where the item's record says
        // set.mm writes them so (`metamath-reads factors swapped`): each part
        // carried to the body's part at its place.
        let swapped = self
            .citation_read(step)
            .cloned()
            .is_some_and(|c| self.lemma_reading(&c).factors_swapped);
        if swapped {
            let places = and_leaves(body);
            for (part, place) in parts.iter_mut().zip(&places) {
                let at = self.rpn(place);
                if part.want == at {
                    continue;
                }
                let Built(across) = self.congruence(
                    &self.to_term(&part.want),
                    place,
                    scope,
                    facts,
                    Some(step),
                    &Leaf::Rows(vec![Row::Swapped]),
                )?
                else {
                    continue;
                };
                part.proof =
                    pf!(self.b; scope, part.want, at, part.proof, across, "mpbid");
                part.want = at;
            }
        }
        // A part that binds letters, a "there is" a line states whole, may
        // bind others than the body at its place: the claim is shown under
        // letters nothing holds (`witnessed_at`).
        let places = and_leaves(body);
        if places.len() == parts.len() {
            for (part, place) in parts.iter_mut().zip(&places) {
                let at = self.rpn(place);
                if part.want == at {
                    continue;
                }
                let proof = part.proof.clone();
                if let Some(p) = self.renamed_across(&part.want, proof, &at, scope)? {
                    *part = ShownPart { want: at, proof: p };
                }
            }
        }
        let mut parts = parts.into_iter().peekable();
        match self.joined_from(body, &mut parts, scope) {
            Some(p) if parts.peek().is_none() => Ok(p),
            _ => Err(self.unreached(
                step.line,
                format!(
                    "the body {} is not the parts the checker recorded for it",
                    self.render(&self.rpn(body))
                ),
            )),
        }
    }

    /// ( scope -> term ) from `parts` in order: `term` itself where it is
    /// the next part, and otherwise an "and" whose sides are made of the
    /// parts in turn, joined by `jca` or `3jca`. None where the parts do
    /// not make it.
    pub(in crate::metamath) fn joined_from(
        &mut self,
        term: &Term,
        parts: &mut Peekable<vec::IntoIter<ShownPart>>,
        scope: &Rpn,
    ) -> Option<Proof> {
        let rpn = self.rpn(term);
        if parts.peek().is_some_and(|p| p.want == rpn) {
            return parts.next().map(|p| p.proof);
        }
        let kids: Vec<Term> = term.children().to_vec();
        let joined = match (term.label(), kids.len()) {
            (Some("wa"), 2) => "jca",
            (Some("w3a"), 3) => "3jca",
            _ => return None,
        };
        let mut proofs = Vec::new();
        for kid in &kids {
            proofs.push(self.joined_from(kid, parts, scope)?);
        }
        let written: Vec<Rpn> = kids.iter().map(|k| self.rpn(k)).collect();
        let mut all: Vec<crate::metamath::spell::Part> =
            vec![super::super::part(scope)];
        all.extend(written.iter().map(|k| super::super::part(k)));
        all.extend(proofs.iter().map(|p| super::super::part(p)));
        all.push(super::super::part(joined));
        Some(self.b.proof(&all))
    }

    pub(in crate::metamath) fn citation_read(&self, step: &Step) -> Option<&Cited> {
        match self.thm.steps.iter().position(|s| s.line == step.line) {
            Some(i) => self.checked.cited[i].as_ref(),
            None => self.checked.cited_requires.get(&step.line),
        }
    }

    pub(super) fn cited_here(&self, step: &Step, item: &str) -> Checked<Cited> {
        match self.citation_read(step) {
            Some(cited) if cited.item == item => Ok(cited.clone()),
            _ => Err(self.defect(
                step.line,
                format!("the checker reads no citation of {item} on this line"),
            )),
        }
    }

    /// The values a citation gives its item's letters, `name := value`, as
    /// kernel terms, each read in the names as they stand before any is
    /// given (`instantiated_nodes`).
    pub(crate) fn instantiated(
        &mut self,
        just: &Justification,
    ) -> Checked<Vec<(String, Rpn)>> {
        let mut out = Vec::new();
        for v in self.instantiated_nodes(just)? {
            out.push((v.name, self.term(&v.value)?));
        }
        Ok(out)
    }

    /// The values a citation gives, as trees in the page's notation, read
    /// together where the elaborator has got to: values are simultaneous,
    /// so `a := b/k, b := a/k` swaps the two (`Values`). Each is read as
    /// its letter's place in the cited item wants it (`Values::read_wanted`).
    pub(crate) fn instantiated_nodes(
        &self,
        just: &Justification,
    ) -> Checked<Vec<Value>> {
        let library = self.item_library();
        let letters = just
            .cited_item()
            .and_then(|item| library.item_sorts(&just.item(&item)));
        let reader = |value: &Written| self.read_one(value);
        just.values
            .read_wanted_by(&reader, self.g, &self.sorts_now.rings, letters)
    }

    /// A universal used at one term: `instantiate s := a in line 10` takes a
    /// line claiming something of every s and claims it of one of them.
    pub(super) fn instantiate(
        &mut self,
        step: &Step,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        let where_ = step.just.target.clone().unwrap_or_default();
        if self.line_written(&where_, lines).is_none() {
            return Err(self.unreached(
                step.line,
                format!("instantiate names no line or label {}", repr(&where_)),
            ));
        }
        // A line may say several things at once, and the `for all` is
        // rarely the first of them. Taken apart on its own.
        let known = self.line_supplies(&where_, scope, facts, lines)?;
        // What the lines the step names say gives t ∈ X, a subset's members
        // at a block's letter among it; and what each of those says besides,
        // as the checker reads a cited line: n ∈ ℕ gives 1 ≤ n, the
        // condition of a "for all i ≥ 1" at n.
        let from_lines = self.with_cited(Some(step), scope, facts, None)?;
        for cite in &step.just.refs {
            let says = self.line_says(cite, scope, facts, lines)?;
            for (said, given) in says.entries() {
                if !self.holds(&from_lines, &said) {
                    self.know(&from_lines, said, given);
                }
            }
        }
        let universals: Vec<Rpn> = self
            .line_writes(&where_, lines)
            .into_iter()
            .filter(|p| matches!(self.to_term(p).label(), Some("wral") | Some("wal")))
            .collect();
        let pairs = self.instantiated_nodes(&step.just)?;
        // The sentence, or the part of one, the checker instantiated
        // (`CheckedTheorem::instantiated`), which the checker records of
        // every instantiate it accepts.
        let Some(inst) = self.checked.instantiated.get(&step.just.line).cloned() else {
            return Err(self.defect(
                step.line,
                format!("the checker recorded no instance of {where_} on this line"),
            ));
        };
        let at = inst.at.clone();
        // The line as elaborated may bind another letter than the sentence
        // read afresh: one claim with its bound variable renamed
        // (`renaming`), a set.mm question.
        let recorded = self.recorded_statement(&at)?;
        let mut found = None;
        for p in &universals {
            let same = *p == recorded
                || self
                    .renaming(&self.to_term(&recorded), &self.to_term(p))?
                    .is_some();
            if same {
                found = Some(p.clone());
                break;
            }
        }
        let Some(said) = found else {
            return Err(self.defect(
                step.line,
                format!(
                    "the checker instantiated {} of {where_}, which says no for all there",
                    at.line
                ),
            ));
        };
        let mut proof = self
            .held(&known, &said, scope)?
            .expect("a part of the line, taken apart above");
        let mut whole = self.to_term(&said);
        // Each value is the one written for the name the line quantifies at
        // that level, whatever its place in the list.
        let mut by_name: IndexMap<String, Node> = pairs
            .iter()
            .map(|v| (v.name.clone(), v.value.clone()))
            .collect();
        // A letter the values leave open is read at the claim's own, where
        // the step is proved at that member (`Instantiated::at_claim`,
        // `CheckedTheorem::at_member`).
        let at_member = self.member.is_some()
            && self.checked.at_member.contains_key(&step.just.line);
        if let (true, Some(open)) = (at_member, &inst.at_claim) {
            by_name.insert(open.letter.clone(), open.claim.clone());
        }
        let mut given = 0;
        while given < by_name.len() {
            let label = whole.label().map(str::to_string);
            let found = label
                .as_deref()
                .and_then(|label| rules::INSTANCES.iter().find(|(k, _)| *k == label));
            let (Some(label), Some(instance)) =
                (label, found.map(|(_, i)| (i.lemma, i.domain_var, i.domain)))
            else {
                return Err(self.unreached(
                    step.line,
                    "more names instantiated than are quantified",
                ));
            };
            let (lemma, slot, domain) = instance;
            let (body, variable) =
                (whole.children()[0].clone(), whole.children()[1].clone());
            let domain = match domain {
                Some(d) => t!(d),
                None => self.rpn(&whole.children()[2]),
            };
            let letter = self.rpn(&variable).to_string();
            let named = self
                .written_as
                .get(&letter)
                .cloned()
                .unwrap_or(letter.clone());
            let Some(value) = by_name.get(&named).cloned() else {
                return Err(self.unreached(
                    step.line,
                    format!("{where_} quantifies a name the step gives no value, before the ones it does"),
                ));
            };
            let mark = t!(letter, "cv");
            // A group's value is the structure, which its identity comes
            // with.
            let of_groups = domain == t!("cgrp");
            given += if of_groups { 2 } else { 1 };
            let at = if of_groups {
                self.structure_named(&value)?
            } else {
                self.term(&value)?
            };
            // A value that spells the bound letter inside it, ε/2 for "for
            // all ε" read in the block letting ε, is put in once the line is
            // read over a letter nothing holds: `rspcv` keeps the letter
            // apart from what is put in.
            let mut variable = variable;
            let mut letter = letter;
            let mut mark = mark;
            let mut body = body;
            let spelt_in = variable
                .variable()
                .is_some_and(|v| at != mark && self.to_term(&at).names().contains(v));
            if spelt_in {
                let Some(fresh) = self.unheld(&[&whole, &self.to_term(&at)]) else {
                    return Err(self.defect(
                        step.line,
                        format!("no letter is left to read {where_} over apart from the value"),
                    ));
                };
                let mut moved = Binding::new();
                moved.insert(variable.variable_symbol().unwrap(), fresh);
                let respelt = whole.substitute(&moved);
                let Some(renamed) = self.renaming(&whole, &respelt)? else {
                    return Err(self.defect(
                        step.line,
                        format!("{where_} cannot be read over a letter apart from the value"),
                    ));
                };
                let w = self.rpn(&whole);
                let r = self.rpn(&respelt);
                proof = pf!(self.b; scope, w, r, proof, renamed, "sylib");
                whole = respelt;
                (body, variable) =
                    (whole.children()[0].clone(), whole.children()[1].clone());
                letter = self.rpn(&variable).to_string();
                mark = t!(letter, "cv");
            }
            let w = self.rpn(&whole);
            if at == mark {
                // The value is the bound letter itself, as where a block
                // lets x and its line says "for all x" over the same kernel
                // letter: there is nothing to put in, and `rsp` or `sp` reads
                // the body as it stands, where `rspcv` would ask the letter
                // to be apart from itself.
                let ph = self.rpn(&body);
                proof = if label == "wral" {
                    let member = t!(at, domain, "wcel");
                    let read = self.b.ap(
                        "rsp",
                        &binds! {"ph" => &ph, "x" => &letter, "A" => &domain},
                        &[],
                    );
                    let turned = pf!(self.b; w, member, ph, read, "com12");
                    let required = self.guard_supplied(
                        step,
                        &inst,
                        &named,
                        &member,
                        scope,
                        &from_lines,
                        lines,
                    )?;
                    let carried = pf!(self.b; scope, member, t!(w, ph, "wi"), required, turned, "syl");
                    pf!(self.b; scope, w, ph, proof, carried, "mpd")
                } else {
                    let read =
                        self.b.ap("sp", &binds! {"ph" => &ph, "x" => &letter}, &[]);
                    pf!(self.b; scope, w, ph, proof, read, "syl")
                };
                whole = body;
                continue;
            }
            let instance = self.restated(&body, &mark, &at);
            let (ph, ps) = (self.rpn(&body), self.rpn(&instance));
            let member = t!(at, domain, "wcel");
            let tie = self.to_term(&t!(t!(mark, at, "wceq"), t!(ph, ps, "wb"), "wi"));
            let asked = match self.prove_essential(&tie, scope, facts)? {
                Built(p) => p,
                Declined(d) => {
                    return Err(self.defect(
                        step.line,
                        format!(
                            "{lemma} cannot tie the line to its instance: {}",
                            self.say(&d)
                        ),
                    ));
                }
            };
            let mut binds =
                binds! {"ph" => &ph, "ps" => &ps, "x" => &letter, "A" => &at};
            binds.insert(slot.to_string(), domain.clone());
            let applied = self.b.ap(lemma, &binds, &[&asked]);
            let required = self.guard_supplied(
                step,
                &inst,
                &named,
                &member,
                scope,
                &from_lines,
                lines,
            )?;
            let carried =
                pf!(self.b; scope, member, t!(w, ps, "wi"), required, applied, "syl");
            proof = pf!(self.b; scope, w, ps, proof, carried, "mpd");
            whole = instance;
        }
        // What a universal says of one name is often a conditional, and the
        // step claims what it concludes: each thing asked on the way is a
        // line the step cites.
        // The checker recorded each condition taken off on the way to the
        // claim (`Instantiated::conditions`), outermost first, and how what
        // is left meets the claim (`Instantiated::meeting`).
        let mut reached = self.rpn(&whole);
        for condition in &inst.conditions {
            let reads = self.to_term(&reached);
            if reads.label() != Some("wi") {
                return Err(self.defect(
                    step.line,
                    format!(
                        "{where_} at those terms says {}, which asks no condition",
                        self.render(&reached)
                    ),
                ));
            }
            let (asks, rest) = (
                self.rpn(&reads.children()[0]),
                self.rpn(&reads.children()[1]),
            );
            let supplied = self.condition_supplied(
                step,
                condition,
                &asks,
                scope,
                &from_lines,
                lines,
            )?;
            proof = pf!(self.b; scope, asks, rest, supplied, proof, "mpd");
            reached = rest;
        }
        if reached == *term {
            return Ok(Built(proof));
        }
        match self.met_as(
            &reached,
            proof,
            term,
            &inst.meeting,
            Tree::First,
            scope,
            facts,
        )? {
            Some(carried) => Ok(Built(carried)),
            None => Err(self.defect(
                step.line,
                format!(
                    "{where_} at those terms says {}, and the step claims {}",
                    self.render(&reached),
                    self.render(term)
                ),
            )),
        }
    }

    /// The form the record reads either tree in at its top (`noted_form`),
    /// the said one's first, so that `other_forms_crossed` carries the two.
    pub(in crate::metamath) fn noted_at_top(
        &self,
        carry: &Carry<'_>,
    ) -> Option<&'static rules::SaidOtherwise> {
        self.noted_form(carry.met, carry.said_in, carry.said)
            .or_else(|| self.noted_form(carry.met, carry.said_in.other(), carry.wanted))
    }

    /// ( scope -> wanted ) where the record reads a tree in its other form,
    /// `form` (`noted_at_top`): whichever of the two is written in the form
    /// that is not standard is put in the standard one by the row of the
    /// form's family that carries it (`crossing`), the said one carried
    /// there, `B ⊆ A` to `B ∈ 𝒫A`, the wanted one reached from it by the row
    /// back, and the rest of the meeting carried by `then`. Two written in
    /// one form meet as written, whichever tree the record read in which
    /// form.
    pub(in crate::metamath) fn other_forms_crossed(
        &mut self,
        form: &'static rules::SaidOtherwise,
        carry: &Carry<'_>,
        proof: Proof,
        scope: &Rpn,
        facts: &Facts,
        then: CarryBy<'a>,
    ) -> Checked<Option<Proof>> {
        let Carry {
            said,
            wanted,
            met,
            said_in,
        } = *carry;
        let to_standard = |this: &Self, term: &Rpn| {
            this.crossing(form, term).filter(|c| c.to_standard)
        };
        let rest = met.clone().without_other_forms();
        match (to_standard(self, said), to_standard(self, wanted)) {
            (Some(_), Some(_)) | (None, None) => {
                then(self, said, proof, wanted, &rest, said_in, scope, facts)
            }
            (Some(crossing), None) => {
                let Some((from, p)) =
                    self.crossed(&crossing, said, &proof, scope, facts)?
                else {
                    return Ok(None);
                };
                then(self, &from, p, wanted, &rest, said_in, scope, facts)
            }
            (None, Some(crossing)) => {
                let to = self.rpn(&crossing.link.reached);
                let Some(p) =
                    then(self, said, proof, &to, &rest, said_in, scope, facts)?
                else {
                    return Ok(None);
                };
                let Some(back) = self.crossing(form, &to) else {
                    return Ok(None);
                };
                Ok(self
                    .crossed(&back, &to, &p, scope, facts)?
                    .filter(|(reached, _)| reached == wanted)
                    .map(|(_, p)| p))
            }
        }
    }

    /// ( scope -> wanted ) from a proof of `said`, carried as the checker
    /// recorded the two meet (`Meeting`). Where no identity element was
    /// dropped, `wanted` is `said` in other words: turned, renamed,
    /// respelled, its parts in another order, a defined name read for what
    /// it names (`same`). Where identity elements were dropped, as at k :=
    /// 0 a line says F(0 + 2) and the step F(2), the record does not say
    /// where, and the claim may keep some (1 · C(m + 1, 1)). So both are
    /// taken bare (`without_identities`), `said` as it stands and `wanted`
    /// with its defined names read out (`read_out`), since a cited theorem
    /// writes its defines out; the two bare forms meet by `same`, and
    /// `tidied` puts back what `wanted` keeps. The cited 2 · (0 + 1) = 2 ·
    /// 0 + 2 is bare 2 = 2 · 0 + 2, which is the step's d(1) = d(0) + 2
    /// read out, 2 · 1 = 2 · 0 + 2, bare. None where the two do not meet
    /// that way. `said_in` is which of the two trees the checker compared
    /// `said` is, which the order of a flip is counted from.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::metamath) fn met_as(
        &mut self,
        said: &Rpn,
        proof: Proof,
        wanted: &Rpn,
        met: &Meeting,
        said_in: Tree,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let carry = Carry {
            said,
            wanted,
            met,
            said_in,
        };
        if let Some(form) = self.noted_at_top(&carry) {
            return self.other_forms_crossed(
                form,
                &carry,
                proof,
                scope,
                facts,
                Self::met_as,
            );
        }
        // Three points named in another order, "B, C, A are collinear" for
        // "A, B, C are collinear", are turned by the notation's own swap and
        // rotation, which `same` does not make, from the order the record
        // gives (`Flip::order`, `reordered_from`); each is an implication
        // once the points are numbers, which the facts say.
        if let ([flip], false) = (met.flips.as_slice(), met.drops_identity()) {
            if flip.at.is_empty() && reorders(&flip.notation) {
                let start = match said_in {
                    Tree::Second => flip.order.clone(),
                    Tree::First => inverse_order(&flip.order),
                };
                return self.reordered_from(
                    said,
                    proof,
                    &start,
                    wanted,
                    &flip.notation,
                    scope,
                    facts,
                );
            }
        }
        if !met.flips.is_empty() && !met.drops_identity() {
            let with = facts.copy();
            self.know(&with, said.clone(), proof);
            return self.held(&with, wanted, scope);
        }
        if !met.drops_identity() {
            if said == wanted {
                return Ok(Some(proof));
            }
            // Turned as the record says, and otherwise one claim but for the
            // build's writing of it: a letter renamed, a define's name where
            // the checker read its rule.
            return self
                .turned_written_out(said, proof, wanted, met, said_in, scope, facts);
        }
        let read_out = self.read_out(&self.to_term(wanted));
        let read = self.rpn(&read_out);
        let bare = self.rpn(&self.without_identities(&self.to_term(said)));
        let bare_read = self.rpn(&self.without_identities(&self.to_term(&read)));
        let Some(dropped) = self.tidied(&proof, said, &bare, scope, facts)? else {
            return Ok(None);
        };
        // Turned where the record met it turned: dropping an identity element
        // leaves each equation where it stood.
        let turns = Meeting {
            turned: met.turned,
            turns: met.turns.clone(),
            ..Meeting::default()
        };
        let Some(met) = self.turned_written_out(
            &bare, dropped, &bare_read, &turns, said_in, scope, facts,
        )?
        else {
            return Ok(None);
        };
        let Some(kept) = self.tidied(&met, &bare_read, &read, scope, facts)? else {
            return Ok(None);
        };
        self.written_out_carried(&read, kept, wanted, scope, facts)
    }

    /// What supplies a membership an instantiation's value is put in a
    /// domain by: the line the checker recorded for the value's letter
    /// (`Instantiated::guards`), carried to the membership the lemma asks
    /// by `same`; otherwise what the step's requires lines and the facts
    /// supply (`required`), for a membership said once or implied.
    #[allow(clippy::too_many_arguments)]
    fn guard_supplied(
        &mut self,
        step: &Step,
        inst: &Instantiated,
        letter: &str,
        member: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Proof> {
        if let Some(guard) = inst.guards.iter().find(|g| g.letter == letter) {
            // A function given for "for all u : A → A" is asked of set.mm's
            // set of maps, and the line writes its type.
            if let SuppliedBy::Line(at) = &guard.by {
                if let Some(proof) = self.member_of_maps(at, member, scope, facts)? {
                    return Ok(proof);
                }
            }
            if let Some(proof) = self.recorded_as(
                &guard.by,
                guard.meeting.as_ref(),
                member,
                scope,
                facts,
                lines,
            )? {
                return Ok(proof);
            }
        }
        self.required(step, member, scope, facts)
    }

    /// What supplies a condition an instantiation takes off, `asks`: the
    /// line the checker recorded (`Condition::by`), carried to `asks` as
    /// the record met the two (`Condition::meeting`) or by `same`; otherwise what the step writes (a requires line, as `0 <
    /// 1/2` for "for all ε > 0" at 1/2) or the lines it cites say.
    fn condition_supplied(
        &mut self,
        step: &Step,
        condition: &Condition,
        asks: &Rpn,
        scope: &Rpn,
        from_lines: &Facts,
        lines: &Lines,
    ) -> Checked<Proof> {
        let (by, meeting) = (&condition.by, condition.meeting.as_ref());
        if let Some(proof) =
            self.recorded_as(by, meeting, asks, scope, from_lines, lines)?
        {
            return Ok(proof);
        }
        let written = self
            .written
            .entries()
            .into_iter()
            .find(|(said, _)| said == asks)
            .and_then(|(said, w)| self.lifted_to(&said, &w.proof, &w.at, scope));
        if let Some(supplied) = written {
            return Ok(supplied);
        }
        // A line the step cites supplies each part of a conjunction it says,
        // as `from_lines` holds them, and a requires line may supply one of
        // its parts beside it.
        let given = from_lines.copy();
        for (said, w) in self.written.entries() {
            if let Some(proof) = self.lifted_to(&said, &w.proof, &w.at, scope) {
                self.know(&given, said, proof);
            }
        }
        match self.settle(&self.to_term(asks), scope, &given, 3)? {
            Built(p) => Ok(p),
            Declined(d) => Err(self.defect(
                step.line,
                format!(
                    "instantiating at that term wants {}, which {} does not supply: {}",
                    self.render(asks),
                    step.called(),
                    self.say(&d)
                ),
            )),
        }
    }

    /// The proof of `wanted` from the fact the checker recorded as supplying
    /// it (`recorded_fact`): crossed to its other form where the record met
    /// the two so (`other_forms_crossed`), and carried by `same` where the
    /// line spells it otherwise; None where the record names no line for it.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::metamath) fn recorded_as(
        &mut self,
        by: &SuppliedBy,
        meeting: Option<&Meeting>,
        wanted: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Option<Proof>> {
        let Some((said, proof)) = self.recorded_fact(by, scope, facts, lines)? else {
            return Ok(None);
        };
        if said == *wanted {
            return Ok(Some(proof));
        }
        if let Some(met) = meeting {
            let carry = Carry {
                said: &said,
                wanted,
                met,
                said_in: Tree::Second,
            };
            if let Some(form) = self.noted_at_top(&carry) {
                return self.other_forms_crossed(
                    form,
                    &carry,
                    proof,
                    scope,
                    facts,
                    Self::met_as,
                );
            }
            // An identity element dropped to meet the two, |x| < p of a line
            // for |x − 0| < p.
            if met.drops_identity() {
                return self.met_as(
                    &said,
                    proof,
                    wanted,
                    met,
                    Tree::Second,
                    scope,
                    facts,
                );
            }
        }
        match self.written_out_alike(
            &self.to_term(&said),
            &self.to_term(wanted),
            scope,
            facts,
        )? {
            Built(alike) => Ok(Some(
                pf!(self.b; scope, said, wanted, proof, alike, "mpbid"),
            )),
            Declined(_) => Ok(None),
        }
    }

    /// One equation put into one claim, at the place the tree names: the
    /// step's own claim, or a line `into` names.
    /// An equation as a substitution offers it: either side may be put for
    /// the other, `substitute K = a/2 (D3) into H6` putting K where H6
    /// writes a/2, so it is held both ways round and nothing else is.
    pub(super) fn equation_facts(
        &mut self,
        old: &Rpn,
        new: &Rpn,
        facing: Proof,
        scope: &Rpn,
    ) -> Facts {
        let equation = Facts::new();
        let back = pf!(self.b; scope, old, new, facing, "eqcomd");
        self.know(&equation, t!(old, new, "wceq"), facing);
        self.know(&equation, t!(new, old, "wceq"), back);
        equation
    }

    /// A substitution with no line to put its equation into claims `t = t′`,
    /// t′ being t with one side of the equation put for the other at some
    /// of the places it stands, every place or fewer: where the two differ,
    /// the equation says they are equal, and nothing else is asked
    /// (`congruence` over the equation alone). None where the equation does
    /// not make the claim.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn claim_rewritten(
        &mut self,
        step: &Step,
        node: &Node,
        old: &Rpn,
        new: &Rpn,
        equation: &Facts,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        // The checker recorded which side of the claim the equation is put
        // into (`SubstitutedInto::ClaimSide`), which way round it is put and
        // whether an identity element is dropped on the way.
        let Some(recorded) = self.checked.substituted.get(&step.just.line).cloned()
        else {
            return Err(self.unreached(
                step.line,
                "the checker recorded no substitution for the step",
            ));
        };
        let SubstitutedInto::ClaimSide(side) = recorded.into else {
            return Err(self.unreached(
                step.line,
                "the checker recorded a substitution into a line for a step with none",
            ));
        };
        let (left, right) = (
            self.term(&node.children()[0])?,
            self.term(&node.children()[1])?,
        );
        let (reads_map, drops) = (
            recorded.meeting.applies_map(),
            recorded.meeting.drops_identity(),
        );
        if !reads_map && !drops {
            // The equation alone makes the claim as it stands; the sides are
            // one term put either way round, so the congruence runs from the
            // claim's left side. Where a phrase written out makes the two
            // sides one term, as `2·(the average of x and y)` and
            // `2·((x + y)/2)` are, the claim is that term's identity.
            if left == right {
                return Ok(Some(pf!(self.b; scope, left, "eqidd")));
            }
            return Ok(
                match self.congruence(
                    &self.to_term(&left),
                    &self.to_term(&right),
                    scope,
                    equation,
                    Some(step),
                    &substitution_leaf(),
                )? {
                    Built(p) => Some(p),
                    Declined(_) => None,
                },
            );
        }
        // A map put in and read at its argument, or an identity element
        // dropped on the way: the equation is put into the side the record
        // names, and the claim is t = t′ either way round, t′ = t where that
        // side is its right.
        let (start, other) = match side {
            0 => (left, right),
            _ => (right, left),
        };
        let put = match recorded.put.turned {
            true => PutFor { was: new, now: old },
            false => PutFor { was: old, now: new },
        };
        let proof = match reads_map {
            true => {
                let met = &recorded.meeting;
                self.replaced_read(
                    &start, &other, put, met, scope, equation, facts, step,
                )?
            }
            false => {
                self.replaced_tidied(&start, &other, put, scope, equation, facts, step)?
            }
        };
        Ok(proof.map(|p| match side {
            0 => p,
            _ => pf!(self.b; scope, start, other, p, "eqcomd"),
        }))
    }

    /// ( scope -> start = other ), or `<->` of two claims, where `other` is
    /// `start` with the equation put in and each map it puts there read at
    /// its argument, as the record says the two meet (`met`): f(x) with f = (t ↦ t + 1) put in is
    /// (t ↦ t + 1)(x), written x + 1. None where the equation does not reach.
    #[allow(clippy::too_many_arguments)]
    fn replaced_read(
        &mut self,
        start: &Rpn,
        other: &Rpn,
        put: PutFor<'_>,
        met: &Meeting,
        scope: &Rpn,
        equation: &Facts,
        facts: &Facts,
        step: &Step,
    ) -> Checked<Option<Proof>> {
        let (from, to) = (self.to_term(start), self.to_term(other));
        let now = self.to_term(put.now);
        let made = self.replaced(&from, put.was, &now);
        let leaf = substitution_leaf();
        let Built(across) =
            self.congruence(&from, &made, scope, equation, Some(step), &leaf)?
        else {
            return Ok(None);
        };
        let reads = Reads::Met {
            met,
            said_in: Tree::First,
        };
        let Built(read) = self.written_out_read(&made, &to, reads, scope, facts)?
        else {
            return Ok(None);
        };
        let links = [
            ChainLink {
                from,
                to: made.clone(),
                proof: across,
            },
            ChainLink {
                from: made,
                to,
                proof: read,
            },
        ];
        Ok(Some(self.chained(scope, &links)))
    }

    /// A `substitute` step's rows (`substitute_rows`): the first is what the
    /// line it cites says, and each after it is the row above with one term
    /// put for another, by the equation its reason proves, as a requires
    /// line is proved (`as_a_step`), and nothing else (`congruence` over
    /// that equation alone). The last row is the claim.
    pub(super) fn substitute_by_rows(
        &mut self,
        step: &Step,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        let rows = substitute_rows(&step.just, &self.thm.path, &self.checked.rows_met);
        let Some(Ok(rows)) = rows else {
            return Err(self.unreached(step.line, "rows that do not cut"));
        };
        let Some(first) = rows.first() else {
            return Err(self.unreached(step.line, "a substitute with no rows"));
        };
        let mut reached = self.term(&self.read_one(&first.formula)?)?;
        // Each row's reason rests on the step's requires lines, as a step
        // giving that reason would (`supplied`).
        let supplied = self.supplied(Some(step), scope, facts)?;
        let said = match self.said_by(&first.cite, &reached, scope, facts, lines)? {
            Some(proof) => Some(proof),
            None => self.first_row_crossed(step, &reached, scope, facts, lines)?,
        };
        let Some(mut proof) = said else {
            return Err(self.defect(
                first.line,
                format!("{} does not say {}", first.cite, first.formula),
            ));
        };
        let mut above_line = first.line;
        for row in &rows[1..] {
            let Some(req) = &row.reason else {
                return Err(
                    self.unreached(row.line, "a row after the first with no reason")
                );
            };
            let what = format!("a row of {} writes {}", step.called(), row.formula);
            let change = match self.as_a_step(step, req, &what, scope, &supplied)? {
                Built(p) => p,
                Declined(d) => {
                    return Err(self.defect(
                        row.line,
                        format!(
                            "{what}, which {} does not give: {}",
                            req.how,
                            self.say(&d)
                        ),
                    ));
                }
            };
            let changed = self.read_one(&req.fact)?;
            let changed = self.term(&changed)?;
            let said = self.to_term(&changed);
            let (was, now) =
                (self.rpn(&said.children()[0]), self.rpn(&said.children()[1]));
            let equation = self.equation_facts(&was, &now, change, scope);
            let below = self.term(&self.read_one(&row.formula)?)?;
            // Each row as the record says the step reads it, with its
            // identity elements dropped, and the change made between the
            // two as read.
            let row_lines = [above_line, row.line];
            if let Some(r) = self.row_read(step, &row_lines, &reached, scope, facts)? {
                let read = self.rpn(&r.to);
                proof = pf!(self.b; scope, reached, read, proof, r.proof, "mpbid");
                reached = read;
            }
            let below_read = self.row_read(step, &row_lines, &below, scope, facts)?;
            let target = match &below_read {
                Some(r) => self.rpn(&r.to),
                None => below.clone(),
            };
            above_line = row.line;
            let alike = match self.congruence(
                &self.to_term(&reached),
                &self.to_term(&target),
                scope,
                &equation,
                Some(step),
                &substitution_leaf(),
            )? {
                Built(p) => p,
                Declined(d) => {
                    return Err(self.defect(
                        row.line,
                        format!(
                            "{what}, which its change does not make: {}",
                            self.say(&d)
                        ),
                    ));
                }
            };
            proof = pf!(self.b; scope, reached, target, proof, alike, "mpbid");
            if let Some(r) = below_read {
                proof = pf!(self.b; scope, below, target, proof, r.proof, "mpbird");
            }
            reached = below;
        }
        if reached == *term {
            return Ok(Built(proof));
        }
        // The last row may write the claim in its other form, carried back
        // (`rules::OTHER_FORMS`), as the checker recorded it
        // (`CheckedTheorem::substitute_ends`).
        let Some(ends) = self.checked.substitute_ends.get(&step.just.line) else {
            return Err(self.unreached(
                step.line,
                "the checker recorded no ends for the rows of the step",
            ));
        };
        if let Some(form) = self.noted_form_of_either(&ends.last, term) {
            let back = match self.crossing(form, &reached) {
                Some(crossing) => {
                    self.crossed(&crossing, &reached, &proof, scope, facts)?
                }
                None => None,
            };
            return match back {
                Some((said, p)) if said == *term => Ok(Built(p)),
                _ => Err(self.defect(
                    step.line,
                    "the last row's other form does not carry back to the claim",
                )),
            };
        }
        // The last row met with the claim as the record says (the row the
        // first tree).
        let last = ends.last.clone();
        match self.met_carried(
            &reached,
            proof,
            term,
            &last,
            Tree::First,
            scope,
            facts,
        )? {
            Some(p) => Ok(Built(p)),
            None => Ok(Route::no(
                "the last row is not carried to the claim as recorded",
            )),
        }
    }

    /// What the line `cite` says that is `wanted`, as a cited line gives it:
    /// the line's claim, or one of the things it says (`line_says`). None
    /// where it says no such thing.
    /// The first row of a `substitute` step's rows, `first_row`, from the
    /// fact of the line it cites where the record met the two in each
    /// other's form (`RowEnds::first_met`): "Z is on line AB" written as
    /// the row Z ∈ line AB. None where the record notes no other form.
    fn first_row_crossed(
        &mut self,
        step: &Step,
        first_row: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Option<Proof>> {
        let Some(ends) = self.checked.substitute_ends.get(&step.just.line).cloned()
        else {
            return Ok(None);
        };
        let (Some(at), Some(met)) = (ends.first.as_ref(), ends.first_met.as_ref())
        else {
            return Ok(None);
        };
        let Some((fact, proof)) = self.line_fact(at, scope, facts, lines)? else {
            return Ok(None);
        };
        let carry = Carry {
            said: &fact,
            wanted: first_row,
            met,
            said_in: Tree::First,
        };
        let Some(form) = self.noted_at_top(&carry) else {
            return Ok(None);
        };
        self.other_forms_crossed(form, &carry, proof, scope, facts, Self::met_as)
    }

    pub(super) fn said_by(
        &mut self,
        cite: &str,
        wanted: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Option<Proof>> {
        let Some(line) = self.line_written(cite, lines) else {
            return Err(self.unreached(self.thm.line, format!("no line {cite} cited")));
        };
        if line.claim == *wanted {
            return Ok(Some(self.carried(cite, facts, lines)));
        }
        // The row may spell the letters the line binds otherwise: ε of the
        // line's "for all ε > 0" read under the row's scope as another
        // setvar.
        let claim = line.claim.clone();
        let held = self.carried(cite, facts, lines);
        if let Some(renamed) = self.renamed_across(&claim, held, wanted, scope)? {
            return Ok(Some(renamed));
        }
        let known = self.line_says(cite, scope, facts, lines)?;
        if let Some((_, held)) =
            known.entries().into_iter().find(|(said, _)| said == wanted)
        {
            return Ok(Some(held));
        }
        // What rests on the line alone: the membership of a letter an obtain
        // on it gives, `L ∈ ℝ` of `L ∈ ℝ. f has derivative L at c.`, which the
        // scope holds by the line's sort (`{line}∈`), as `supplied_proof`
        // reads a line.
        let sort = format!("{cite}∈");
        Ok(facts
            .entries()
            .into_iter()
            .find(|(said, held)| {
                said == wanted
                    && !held.origin.is_empty()
                    && held.origin.iter().all(|o| *o == cite || *o == sort)
            })
            .map(|(_, held)| held))
    }

    /// `substitute line L`, which writes no equation: the claim, `t = t′`
    /// as a chain's line claims it, is one side of an equation L says put
    /// for the other in t (`skeleton::substitute`). The checker has held the
    /// claim to one of them; each is offered in the order L says it.
    pub(super) fn substitute_line(
        &mut self,
        step: &Step,
        node: &Node,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        let Some(source) = step.just.source.as_ref().map(|s| s.named().to_string())
        else {
            return Err(self.unreached(step.line, "a substitute that names no source"));
        };
        let said = self.line_says(&source, scope, facts, lines)?;
        // The equation the checker found the line to say
        // (`Substituted::from`), matched to what the line says in set.mm up
        // to a renamed bound variable.
        let Some(found) = self.checked.substituted.get(&step.just.line).cloned() else {
            return Err(self.unreached(
                step.line,
                "the checker recorded no substitution for the step",
            ));
        };
        // Where the line says it, or, where no sentence or part of it does
        // (a chain's pair, a set's members), the equation as read.
        let recorded = match &found.from {
            Some(at) => self.recorded_statement(at)?,
            None => self.term(&found.equation)?,
        };
        for (said_as, held) in said.entries() {
            let same = said_as == recorded
                || self
                    .renaming(&self.to_term(&recorded), &self.to_term(&said_as))?
                    .is_some();
            let equation = self.to_term(&said_as);
            if !same || equation.label() != Some("wceq") {
                continue;
            }
            let (old, new) = (
                self.rpn(&equation.children()[0]),
                self.rpn(&equation.children()[1]),
            );
            let offered = self.equation_facts(&old, &new, held, scope);
            if let Some(p) =
                self.claim_rewritten(step, node, &old, &new, &offered, scope, facts)?
            {
                return Ok(Built(p));
            }
        }
        Err(self.defect(
            step.line,
            format!("no equation {source} says makes the claim"),
        ))
    }

    pub(super) fn substitute(
        &mut self,
        step: &Step,
        node: &Node,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        if !step.just.rows.is_empty() {
            return self.substitute_by_rows(step, term, scope, facts, lines);
        }
        let Some(source) = &step.just.source else {
            return Err(self.unreached(step.line, "a substitute that names no source"));
        };
        let Some(written) = &step.just.equation else {
            return self.substitute_line(step, node, scope, facts, lines);
        };
        let equation = self.read_one(written)?;
        let (left, right) = (
            equation.children()[0].clone(),
            equation.children()[1].clone(),
        );
        let (old, new) = (self.term(&left)?, self.term(&right)?);
        // Which way the equation faces in the kernel is the lemma's choice,
        // not the text's, so either is accepted and turned if it has to be.
        let what = format!("{} substitutes {written}", step.called());
        let by_define = source.named().to_string();
        // An equation whose sides are one term puts nothing in: ℤ = ℤ of
        // `substitute W = ℤ (D1)`, a name for a number system being read as
        // the system (`Known::systems`). The claim is what the line it is
        // put into says.
        if old == new {
            return match self.held(facts, term, scope)? {
                Some(p) => Ok(Built(p)),
                None => {
                    Err(self.defect(step.line, "the substitution misses the claim"))
                }
            };
        }
        let facing = match source {
            Source::Arithmetic => self.closed_fact(
                &t!(old, new, "wceq"),
                scope,
                facts,
                &what,
                Some(step),
            )?,
            Source::RealArithmetic => {
                self.real_fact(&t!(old, new, "wceq"), scope, facts, &what)?
            }
            _ => {
                // The way the equation faces what the source says, as the
                // checker recorded it for the substitution
                // (`CheckedTheorem::substituted`): a define says the
                // equation between its name and what it names
                // (`SYNTAX.md`, substitute), and a line says it as it is
                // written or turned round.
                let Some(recorded) = self.checked.substituted.get(&step.just.line)
                else {
                    return Err(self.unreached(
                        step.line,
                        "the checker recorded no substitution for the step",
                    ));
                };
                let by_line = recorded.line_facing;
                let by_name = recorded.define_facing;
                if self.defined_by.values().any(|l| *l == by_define) {
                    let Some(named) = by_name else {
                        return Err(self.unreached(
                            step.line,
                            "the checker recorded no side the define names",
                        ));
                    };
                    let (a, b) = (self.to_term(&old), self.to_term(&new));
                    let turned = named == Facing::Turned;
                    match self.equation_by_define(step, &a, &b, turned, scope, facts)? {
                        Built(p) => p,
                        Declined(d) => {
                            return Err(self.defect(
                                step.line,
                                format!(
                                    "{by_define} does not say {old} = {new}: {}",
                                    self.say(&d)
                                ),
                            ));
                        }
                    }
                } else {
                    let (said, turned) = match by_line {
                        Some(Facing::Turned) => (t!(new, old, "wceq"), true),
                        _ => (t!(old, new, "wceq"), false),
                    };
                    // What the scope holds, or a part of the line named that
                    // was laid down whole: h(s) = y of "h grows and
                    // h(s) = y", an obtain's.
                    let held = match self.held(facts, &said, scope)? {
                        Some(held) => Some(held),
                        None => {
                            let says =
                                self.line_supplies(&by_define, scope, facts, lines)?;
                            self.held(&says, &said, scope)?
                        }
                    };
                    let Some(held) = held else {
                        return Err(self.defect(
                            step.line,
                            format!("no equation {old} = {new} in scope"),
                        ));
                    };
                    match turned {
                        true => pf!(self.b; scope, new, old, held, "eqcomd"),
                        false => held,
                    }
                }
            }
        };
        let equation = self.equation_facts(&old, &new, facing, scope);
        let leaf = substitution_leaf();
        let into = step.just.into.as_ref().map(|p| p.named().to_string());
        let Some(where_) = into else {
            return match self
                .claim_rewritten(step, node, &old, &new, &equation, scope, facts)?
            {
                Some(p) => Ok(Built(p)),
                None => {
                    Err(self.defect(step.line, "the substitution misses the claim"))
                }
            };
        };
        // What the equation is put into and what it makes, as the checker
        // recorded it (`CheckedTheorem::substituted`): the line's sentence
        // or part the putting starts from, whether it makes the claim or the
        // claim in its other form (`rules::OTHER_FORMS`), carried back, or
        // an equation claimed the other way round, and whether an identity
        // element is dropped on the way.
        let Some(recorded) = self.checked.substituted.get(&step.just.line).cloned()
        else {
            return Err(self.unreached(
                step.line,
                "the checker recorded no substitution for the step",
            ));
        };
        let known = self.line_says(&where_, scope, facts, lines)?;
        let mut start = self.term(&recorded.start)?;
        let other_form = self.noted_form_of_either(&recorded.meeting, term);
        let (aim, toward) = match (other_form, recorded.meeting.turned) {
            (Some(form), _) => match self.crossing(form, term) {
                Some(other) => (self.rpn(&other.link.reached), Toward::OtherForm(form)),
                None => {
                    return Err(self.unreached(
                        step.line,
                        "the checker recorded the claim's other form, which it has none",
                    ));
                }
            },
            (None, true) => match self.turned_claim(term) {
                Some((turned, _)) => (turned, Toward::Turned),
                None => {
                    let whole = self.to_term(term);
                    // An equation inside the claim, one sentence's of "A. 5 =
                    // f(x)", turned where the record places it.
                    let inside = self.turned_at_places(&whole, &recorded.meeting.turns);
                    if let Some(turned) = inside {
                        (self.rpn(&turned), Toward::TurnedInside)
                    // A congruence claimed the other way round from the line
                    // is put into the line's own turned form, which the line
                    // says (`line_says`).
                    } else {
                        if let Some(turned) = self.pair_turned(&self.to_term(&start)) {
                            start = self.rpn(&turned);
                        }
                        (term.clone(), Toward::Claim)
                    }
                }
            },
            (None, false) => (term.clone(), Toward::Claim),
        };
        if !self.holds(&known, &start) {
            if let Some(p) = self.held(facts, &start, scope)? {
                self.know(&known, start.clone(), p);
            }
        }
        // Put into the line's fact in its standard form, the form the record
        // names crossed from the fact as the line writes it.
        if let SubstitutedInto::Line(
            at @ FirstAt {
                implied: Some(Implication::OtherForm { form }),
                ..
            },
        ) = &recorded.into
        {
            if !self.holds(&known, &start) {
                if let Some(p) =
                    self.implying_crossed(form, at, &start, &known, scope, facts)?
                {
                    self.know(&known, start.clone(), p);
                }
            }
        }
        let Some(given) = self.held(&known, &start, scope)? else {
            return Err(self.defect(
                step.line,
                format!("{where_} does not say what the checker put the equation into"),
            ));
        };
        let put = match recorded.put.turned {
            true => PutFor {
                was: &new,
                now: &old,
            },
            false => PutFor {
                was: &old,
                now: &new,
            },
        };
        let made = if recorded.meeting.applies_map() {
            let met = &recorded.meeting;
            let read = self
                .replaced_read(&start, &aim, put, met, scope, &equation, facts, step)?;
            let Some(alike) = read else {
                return Err(self.defect(step.line, "the substitution misses the claim"));
            };
            pf!(self.b; scope, start, aim, given, alike, "mpbid")
        } else if !recorded.meeting.drops_identity() {
            let walked = self.congruence(
                &self.to_term(&start),
                &self.to_term(&aim),
                scope,
                &equation,
                Some(step),
                &leaf,
            )?;
            match walked {
                Built(alike) if start != aim => {
                    pf!(self.b; scope, start, aim, given, alike, "mpbid")
                }
                _ => {
                    return Err(
                        self.defect(step.line, "the substitution misses the claim")
                    );
                }
            }
        } else {
            let tidy = self.substituted_tidied(
                &start, &aim, &given, put, scope, &equation, facts, step,
            )?;
            let Some(made) = tidy else {
                return Err(self.defect(step.line, "the substitution misses the claim"));
            };
            made
        };
        match toward {
            Toward::Claim => Ok(Built(made)),
            Toward::Turned => match self.turned_proof(scope, &aim, made) {
                Some(back) => Ok(Built(back.proof)),
                None => {
                    Err(self.unreached(step.line, "a turned claim that is no equation"))
                }
            },
            Toward::TurnedInside => {
                let met = [recorded.meeting.clone()];
                match self.turned_as_met(&aim, made, &met, scope, facts)? {
                    Some(back) if back.claim == *term => Ok(Built(back.proof)),
                    _ => {
                        Err(self.defect(step.line, "the substitution misses the claim"))
                    }
                }
            }
            Toward::OtherForm(form) => {
                let back = match self.crossing(form, &aim) {
                    Some(crossing) => {
                        self.crossed(&crossing, &aim, &made, scope, facts)?
                    }
                    None => None,
                };
                match back {
                    Some((said, p)) if said == *term => Ok(Built(p)),
                    _ => {
                        Err(self.defect(step.line, "the substitution misses the claim"))
                    }
                }
            }
        }
    }
}

/// The order a flip gives read from the other tree: where `order[k]` is
/// the place in one tree of the part against the other's k-th, the place in
/// the other of the part against the one's k-th.
fn inverse_order(order: &[usize]) -> Vec<usize> {
    let mut back = vec![0; order.len()];
    for (k, &j) in order.iter().enumerate() {
        if let Some(slot) = back.get_mut(j) {
            *slot = k;
        }
    }
    back
}

/// The parts of `term`'s "and", in order: itself where it is no "and".
fn and_leaves(term: &Term) -> Vec<Term> {
    match (term.label(), term.children()) {
        (Some("wa" | "w3a"), kids) => kids.iter().flat_map(and_leaves).collect(),
        _ => vec![term.clone()],
    }
}
