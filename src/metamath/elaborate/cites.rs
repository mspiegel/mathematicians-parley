//! Citing a claim's reasons.

use super::*;
use crate::corpus::records::{LemmaReading, Side};
use crate::corpus::Ask;
use crate::formula::{page, Sort};
use crate::matching;
use crate::metamath::matcher::{ItemFact, ItemHypotheses};
use crate::notations::PROPERTY_OF;

/// The item's hypotheses as a citation reads them, and the record's entries
/// for a lemma, which `hypotheses_met` pairs.
struct EntriesRead<'r> {
    /// What the record says each hypothesis the lemma asks stands for.
    entries: &'r [Ask],
    /// Each hypothesis the step supplies, by label, at the citation's
    /// values.
    said: &'r [(String, Term)],
}

/// `binding` with what the lemma's ask `ask` takes from the item's
/// hypotheses, by the record's entries from `next` on (`metamath-hypotheses`):
/// the whole from the one item hypothesis the next entry names, however many
/// facts set.mm writes it as, `gbetne0`'s "R is between S and T"; otherwise
/// an "and" part by part, `fco`'s g's type and f's. A part whose entry is
/// set.mm's own (`none`), the sentence's premise, several items joined, or a
/// hypothesis the step supplies no fact for, takes no letter. None where an
/// item hypothesis the entry names is not what the lemma asks.
fn hypotheses_met(
    ask: &Term,
    read: &EntriesRead<'_>,
    next: &mut usize,
    binding: &Binding,
    variables: &Vars,
) -> Option<Binding> {
    let said = match read.entries.get(*next) {
        Some(Ask::Items(labels)) => match labels.as_slice() {
            [label] => read.said.iter().find(|(l, _)| l == label).map(|(_, s)| s),
            _ => None,
        },
        _ => None,
    };
    if let Some(filled) = said.and_then(|s| fit(ask, s, binding, variables)) {
        *next += 1;
        return Some(filled);
    }
    if matches!(ask.label(), Some("wa" | "w3a")) {
        let mut binding = binding.clone();
        for part in ask.children() {
            binding = hypotheses_met(part, read, next, &binding, variables)?;
        }
        return Some(binding);
    }
    match (read.entries.get(*next), said) {
        // Past the entries: the other side of the sentence's ↔.
        (None, _) => Some(binding.clone()),
        (Some(_), Some(_)) => None,
        (Some(_), None) => {
            *next += 1;
            Some(binding.clone())
        }
    }
}

impl<'a> Elaborator<'a> {
    /// An existence claim shown by naming something that answers it: the
    /// witness is the value the checker read the step as showing, and the
    /// lines the step cites say the claim's body of it.
    pub(super) fn exhibit(
        &mut self,
        step: &Step,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        let whole = self.to_term(term);
        if whole.label() != Some("wrex") {
            return Err(
                self.unreached(step.line, "an exhibit that claims no existence")
            );
        }
        // A witness for each letter the claim binds, one or several, from
        // what the checker recorded as showing it (`exhibited`).
        let supplied = self.supplied(Some(step), scope, facts)?;
        self.cited_parts(step, scope, &supplied, lines)?;
        self.exhibited(step, &whole, scope, &supplied)
    }

    /// An existence claim with the equation under its quantifiers turned
    /// round, where a definition's lemma writes it the other way from the
    /// page (`targets::unfolding`).
    pub(super) fn body_turned(term: &Term) -> Term {
        if term.label() == Some("wrex") {
            let mut kids = term.children().to_vec();
            kids[0] = Self::body_turned(&kids[0]);
            return Term::apply("wrex", kids);
        }
        if term.label() == Some("wceq") && term.children().len() == 2 {
            return Term::apply(
                "wceq",
                vec![term.children()[1].clone(), term.children()[0].clone()],
            );
        }
        term.clone()
    }

    /// A definition used the other way: its right side, an existence claim
    /// with as many witnesses as it quantifies over, is shown at the
    /// witnesses the checker recorded it unfolded at (`folded_at_witness`),
    /// and the definition folds it into the claim.
    pub(super) fn conclude(
        &mut self,
        step: &Step,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let head = step.just.head.to_string();
        // The values are read in the proof's names, before any letter of
        // the definition is given one: `n := d, d := a` gives n the proof's
        // d, not the definition's.
        let values = self.instantiated(&step.just)?;
        let Item::Record(cited) = self.item_cited(&head)? else {
            panic!("{head} is a definition of the database");
        };
        // Each letter of the definition is what the citation makes it,
        // `matched_here`: the g of `u ∈ gH` is the element the step's claim
        // writes there, whatever the proof calls it.
        let mut matched = Vec::new();
        // A letter the citation makes a rule, E := n ↦ 2n in set-image, has
        // no term of its own: the right side is read with the rule applied
        // where it applies the letter (`citing::filled`).
        let mut rules = matching::Binding::new();
        for (name, node) in self.matched_here(step, cited)? {
            if node.notation() == PROPERTY_OF {
                rules.insert(name, node);
            } else {
                matched.push((name, self.term(&node)?));
            }
        }
        // What the definition is about is a letter of it as any other is: the
        // F of `F is differentiable at x`, whatever the page calls f.
        let given: Vec<(String, Rpn)> = values
            .iter()
            .cloned()
            .chain(
                matched
                    .iter()
                    .map(|(name, t)| (name.to_string(), t.clone())),
            )
            .collect();
        let subject = self.subject_given(&head, &given, step.line)?;
        let (lemma, flipped, right) =
            self.names_kept(|me| -> Checked<(String, bool, Rpn)> {
                for (name, term) in matched {
                    me.names.insert(name.to_string(), term);
                }
                // A definition may name more than the thing it is about.
                for (name, term) in values {
                    me.names.insert(name, term);
                }
                let item = cited;
                let (lemma, flipped) = targets::unfolding(item);
                let Some(lemma) = lemma else {
                    return Err(
                        me.defect(me.at, format!("{head} has no metamath-proof field"))
                    );
                };
                let node = me.in_its_names(Item::Record(item), |me| {
                    me.read_one(&item.stated()[0])
                })?;
                let left = node.children()[0].clone();
                let right =
                    citing::filled(&node.children()[1], &rules, &me.item_library().ctx);
                me.names
                    .insert(left.leftmost().text().to_string(), subject.clone());
                // Each name the right side binds is a letter nothing in the
                // proof holds and the subject does not spell (`unheld_for`, as
                // the renaming rule gives one), given for this reading only.
                let mut bound = Vec::new();
                let mut rest = vec![right.clone()];
                while let Some(node) = rest.pop() {
                    for at in me.bound_holes(&node) {
                        if node.children()[at].is_name() {
                            bound.push(node.children()[at].text());
                        }
                    }
                    rest.extend(node.children().iter().cloned());
                }
                let Some(letters) = me.unheld_for(bound, &[&me.to_term(&subject)])
                else {
                    return Err(me.defect(
                        step.line,
                        "no letter left to read the definition by",
                    ));
                };
                let kept = me.bound_as.clone();
                for (name, letter) in &letters {
                    me.bound_as
                        .insert(name.to_string(), me.rpn(letter).to_string());
                }
                let read = me.term(&right);
                me.bound_as = kept;
                Ok((lemma, flipped, read?))
            })?;
        // Its equation faces the way the lemma writes it.
        let mut whole = self.to_term(&right);
        if flipped {
            whole = Self::body_turned(&whole);
        }
        let ex = self.rpn(&whole);
        let (var, over) = (
            self.rpn(&whole.children()[1]).to_string(),
            self.rpn(&whole.children()[2]),
        );
        let supplied = self.supplied(Some(step), scope, facts)?;
        let p_ex =
            take!(self.folded_at_witness(step, &whole, flipped, scope, &supplied)?);
        let (made, _) = take!(self.unfolding(
            step,
            &lemma,
            term,
            Some(&ex),
            Some(&var),
            Some(&over),
            scope,
            facts,
            None
        )?);
        Ok(Built(pf!(self.b; scope, term, ex, p_ex, made, "mpbird")))
    }

    /// An equation or disequation with its sides the other way round, and
    /// the lemma that turns a proof of it back: `B = A` and `eqcomd`, `B ≠ A`
    /// and `necomd`, or `¬ B = A`, as the page's ≠ is read, and `neqcomd`.
    /// None for any other claim.
    pub(crate) fn turned_claim(&self, term: &Rpn) -> Option<(Rpn, &'static str)> {
        let whole = self.to_term(term);
        let flip = match whole.label() {
            Some("wceq") => "eqcomd",
            Some("wne") => "necomd",
            Some("wn") if whole.children()[0].label() == Some("wceq") => "neqcomd",
            _ => return None,
        };
        let Sides { left, right } = self.equation_sides(term);
        Some(match whole.label()? {
            "wn" => t!(t!(right, left, "wceq"), "wn"),
            label => t!(right, left, label),
        })
        .map(|turned| (turned, flip))
    }

    /// ( scope -> turned ) from `proof` of ( scope -> claim ), `turned` being
    /// `claim` with its sides the other way round, by the lemma
    /// `turned_claim` names for its shape. None where `claim` is no equation
    /// or disequation.
    pub(crate) fn turned_proof(
        &self,
        scope: &Rpn,
        claim: &Rpn,
        proof: Proof,
    ) -> Option<TurnedProof> {
        let (turned, flip) = self.turned_claim(claim)?;
        let Sides { left, right } = self.equation_sides(claim);
        Some(TurnedProof {
            claim: turned,
            proof: pf!(self.b; scope, left, right, proof, flip),
        })
    }

    /// The two sides of an equation or a disequation, as the lemma that
    /// turns it takes them: of a negated equation, the equation's.
    pub(crate) fn equation_sides(&self, claim: &Rpn) -> Sides {
        let mut whole = self.to_term(claim);
        if whole.label() == Some("wn") {
            whole = whole.children()[0].clone();
        }
        Sides {
            left: self.rpn(&whole.children()[0]),
            right: self.rpn(&whole.children()[1]),
        }
    }

    /// A theorem cited: either set.mm supplies it or this corpus does.
    pub(super) fn cite(
        &mut self,
        step: &Step,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        let _ = lines;
        match self.item_cited(&step.just.head.to_string())? {
            Item::Theorem(t) => {
                self.cite_corpus(step, term, scope, facts, t).map(Built)
            }
            Item::Record(r) => self.cite_library(step, term, scope, facts, r),
        }
    }

    /// Apply the set.mm theorem the item's `target` names, its variables read
    /// off matching its conclusion against the claim, or given by the item's
    /// `with` where the conclusion is the claim said differently.
    pub(super) fn cite_library(
        &mut self,
        step: &Step,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        item: &'a Record,
    ) -> Checked<Route<Proof>> {
        if self.target_labels(step, item)?.is_empty() {
            return Err(self.untargeted(step, item));
        }
        let labels = self.cited_labels(step, item)?;
        let seed = self.filling(step, item)?;
        let facts = &self.with_reflexive(step, item, scope, facts)?;
        let facts = &self.with_defined_types(step, item, scope, facts)?;
        // The facts the checker recorded as supplying the item's hypotheses,
        // which discharge the lemma's antecedents that are those hypotheses.
        let recorded = self.recorded_hypotheses(step, scope, facts)?;
        let items =
            self.item_hypotheses(step, item, &labels, recorded.items, scope, facts)?;
        let given = recorded.facts;
        // The facts carried to the hypotheses are the step's own, which a
        // lemma asking one under its own context, `( ph /\ k e. A ) -> B = C`
        // of a sum's term, settles from as from a line.
        let facts = &facts.with(&given);
        let kept = self.hypotheses_given.replace(given);
        let kept_items = self.item_facts.replace(items);
        // The claim as the record reads it, and where the record names a
        // witness the item's lemmas build together, as they build it.
        let found = match self.recorded_library(step, term, scope, facts, item, &seed) {
            Ok(Some(p)) => Ok(Built(p)),
            Ok(None) => self.by_lemmas(&labels, term, scope, facts, step, Some(&seed)),
            Err(e) => Err(e),
        };
        self.hypotheses_given = kept;
        self.item_facts = kept_items;
        match found? {
            Built(p) => Ok(Built(p)),
            Declined(d) => Err(self.defect(
                step.line,
                format!(
                    "no clause of {} reaches what {} claims: {}",
                    step.just.head,
                    step.called(),
                    self.say(&d)
                ),
            )),
        }
    }

    /// `facts` with each hypothesis of `item` that is an equation whose two
    /// sides are one under the citation, t = t, which needs no line
    /// (`SYNTAX.md`, "An identity element goes without saying"), proved as
    /// it stands: |X| = m at X := A and m := |A|, which the lemma's own
    /// hypotheses may then be settled from as from a line.
    pub(super) fn with_reflexive(
        &mut self,
        step: &Step,
        item: &'a Record,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Facts> {
        let out = facts.copy();
        let written: NodeBinding = self
            .cited_here(step, &item.qualified())?
            .written
            .into_iter()
            .collect();
        let library = self.item_library();
        let Some(groups) = library.groups(&item.qualified()) else {
            return Ok(out);
        };
        let none = IndexMap::new();
        for group in groups.iter() {
            for tree in group.asked() {
                let said = filled(tree, &written, &library.ctx);
                let [left, right] = said.children() else {
                    continue;
                };
                if !library.ctx.equations.contains(&said.notation())
                    || !matching::alike(left, right, &library.ctx, &none, &none)
                {
                    continue;
                }
                let Ok(side) =
                    self.in_its_names(Item::Record(item), |me| me.term(left))
                else {
                    continue;
                };
                let equation = t!(side, side, "wceq");
                let proof =
                    self.b
                        .ap("eqidd", &binds! {"ph" => scope, "A" => &side}, &[]);
                self.know(&out, equation, proof);
            }
        }
        Ok(out)
    }

    /// `facts` with each type `f : X → Y` that `item` asks of a function
    /// the citation fills with a define's, where the page says it once: the
    /// define's rule is in Y at every point of X (`map_into`, `SYNTAX.md`, "A
    /// define with a parameter also states what its function is on"). It is
    /// proved here, where the define's line is in hand, so that the lemma's
    /// own hypotheses, a value f(a) ∈ ℂ, may be settled from it as from a
    /// line.
    pub(super) fn with_defined_types(
        &mut self,
        step: &Step,
        item: &'a Record,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Facts> {
        let out = facts.copy();
        let written: NodeBinding = self
            .cited_here(step, &item.qualified())?
            .written
            .into_iter()
            .collect();
        let library = self.item_library();
        for tree in library.function_types(&item.qualified()) {
            // A type whose sets the citation leaves to the match, as
            // `product-termwise` leaves its functions' domains, names no
            // define's domain to prove it over.
            let unfilled = tree
                .walk()
                .iter()
                .any(|n| n.is_name() && !written.contains_key(&n.text()));
            if unfilled {
                continue;
            }
            let said = filled(&tree, &written, &library.ctx);
            let typed = self.in_its_names(Item::Record(item), |me| me.term(&said))?;
            if let Some(proof) =
                self.map_into(&self.to_term(&typed), scope, facts, 3)?
            {
                self.know(&out, typed, proof);
            }
        }
        Ok(out)
    }

    /// The part of its lemma's conclusion a sentence read `way` is, through
    /// the side its `metamath-reads` names (`LemmaSide`), the two sides
    /// swapped where it says `turned`.
    fn side_of(
        &self,
        step: &Step,
        way: citing::Way,
        reading: LemmaReading,
    ) -> Checked<LemmaSide> {
        let side = match (way, reading.side) {
            (citing::Way::AsWritten, None) => LemmaSide::Whole,
            (citing::Way::AsWritten, Some(Side::Left)) => LemmaSide::Left,
            (citing::Way::AsWritten, Some(Side::Right)) => LemmaSide::Right,
            (citing::Way::Forward, None) => LemmaSide::Right,
            (citing::Way::Backward, None) => LemmaSide::Left,
            // A define's equation read at a point is its lemma whole, at
            // the rule's value: `same` reads the map applied at the point
            // as its rule there, from the line putting the point in the
            // map's domain.
            (citing::Way::AtAPoint, None) => LemmaSide::Whole,
            (_, Some(_)) => {
                return Err(self.unreached(
                    step.line,
                    "the checker read through a sentence the record says is a side of its lemma",
                ))
            }
        };
        Ok(match (side, reading.turned) {
            (LemmaSide::Left, true) => LemmaSide::Right,
            (LemmaSide::Right, true) => LemmaSide::Left,
            (side, _) => side,
        })
    }

    /// A step citing a record, read as the checker recorded it: for each
    /// conclusion the record names (`Cited::concluded`), the item's sentence
    /// read the recorded way at the citation's values (`sentence_read`),
    /// proved by the lemma the record pairs it with (`sentence_lemmas`), at
    /// the side and the part its `metamath-reads` names (`lemma_instance`);
    /// and the claim made of those as `claim_from_readings` makes it, each
    /// part of it carried as the record says it meets the claim. None where
    /// the record names a witness the lemmas build together, which is read
    /// otherwise (`by_lemmas`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn recorded_library(
        &mut self,
        step: &Step,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        item: &'a Record,
        seed: &Binding,
    ) -> Checked<Option<Proof>> {
        let Some(cited) = self.citation_read(step).cloned() else {
            return Err(self.unreached(
                step.line,
                "the checker recorded no reading of this citation",
            ));
        };
        let paired = targets::sentence_lemmas(item)
            .map_err(|why| self.defect(step.line, format!("{}: {why}", cited.item)))?;
        // Each concluded sentence is applied at the record's reading of it,
        // in the item's letters; `claim_from_readings` carries the readings
        // to the claim as the record's meetings say they meet.
        let mut readings = Vec::new();
        for (k, concluded) in cited.concluded.iter().enumerate() {
            let Some(paired) = paired.get(concluded.sentence) else {
                return Err(self.unreached(
                    step.line,
                    "the checker concluded a sentence the record pairs with no lemma",
                ));
            };
            if paired.reading.witness {
                return Ok(None);
            }
            let side = self.side_of(step, concluded.way, paired.reading)?;
            let known = self.premise_given(step, &cited, k, scope, facts)?;
            let instance = self.sentence_read(
                step,
                &cited,
                concluded.sentence,
                concluded.way,
                LemmaReading::default(),
            )?;
            let label = paired.labels[0].clone();
            let proof = self.lemma_instance(
                &label,
                &instance,
                side,
                paired.reading.part,
                scope,
                &known,
                step,
                seed,
            )?;
            let proof = match proof {
                Built(p) => p,
                Declined(d) => {
                    return Err(self.defect(
                        step.line,
                        format!(
                            "{label}, which {} names, does not give {}: {}",
                            cited.item,
                            self.render(&self.rpn(&instance)),
                            self.say(&d)
                        ),
                    ));
                }
            };
            readings.push((self.rpn(&instance), proof));
        }
        self.claim_from_readings(step, term, &cited, readings, scope, facts)
            .map(Some)
    }

    /// For the `k`th concluded sentence read through its `↔` or "if", the
    /// side it is read from, proved from where the checker recorded its
    /// parts stand (`firsts_proof`), and given to the lemma as a recorded
    /// hypothesis is (`hypotheses_given`). Nothing for a sentence read as
    /// written. Gives back what the lemma may rest on: `facts`, and of a
    /// define read at a point the point's place in the map's domain, which
    /// applying the map there asks, and which the line may say by another
    /// name for the domain.
    fn premise_given(
        &mut self,
        step: &Step,
        cited: &Cited,
        k: usize,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Facts> {
        let concluded = &cited.concluded[k];
        if concluded.way == citing::Way::AsWritten {
            return Ok(facts.clone());
        }
        let firsts = cited.firsts.get(k).map_or(&[][..], Vec::as_slice);
        let premise = match concluded.way {
            citing::Way::AtAPoint => {
                self.point_placed(step, cited, concluded.sentence)?
            }
            way => {
                let whole = self.sentence_read(
                    step,
                    cited,
                    concluded.sentence,
                    citing::Way::AsWritten,
                    LemmaReading::default(),
                )?;
                let [a, b] = whole.children() else {
                    return Err(self.unreached(
                        step.line,
                        "the checker read a sentence through, which is no ↔ or if",
                    ));
                };
                match way {
                    citing::Way::Backward => self.rpn(b),
                    _ => self.rpn(a),
                }
            }
        };
        // The step's requires lines, each proved from what its reason names,
        // as a recorded hypothesis is carried from them (`recorded_hypotheses`).
        let supplied = &facts.with(&self.supplied(Some(step), scope, facts)?);
        let Some(proof) = self.firsts_proof(step, firsts, &premise, scope, supplied)?
        else {
            return Err(self.defect(
                step.line,
                format!(
                    "{} gives what {} claims where {} holds, and the line the checker read that from does not give it",
                    step.just.head,
                    step.called(),
                    self.render(&premise)
                ),
            ));
        };
        let given = self.hypotheses_given.get_or_insert_with(Facts::new);
        let given = given.clone();
        self.know(&given, premise.clone(), proof.clone());
        if concluded.way != citing::Way::AtAPoint {
            return Ok(facts.clone());
        }
        let known = facts.copy();
        self.know(&known, premise, proof);
        Ok(known)
    }

    /// ( scope -> goal ) for an obtain citing a record: the sentence the
    /// checker obtains from (`Cited::obtained`), taken whole, proved by the
    /// lemma the record pairs it with (`sentence_lemmas`) at the side and
    /// the part its `metamath-reads` names (`lemma_instance`), as a citation
    /// proves a sentence it concludes. None where the record names a witness
    /// the item's lemmas build together (`by_lemmas`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn obtained_library(
        &mut self,
        step: &Step,
        goal: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        item: &'a Record,
        seed: &Binding,
    ) -> Checked<Option<Proof>> {
        let Some(cited) = self.citation_read(step).cloned() else {
            return Err(self.unreached(
                step.line,
                "the checker recorded no reading of this citation",
            ));
        };
        let paired = targets::sentence_lemmas(item)
            .map_err(|why| self.defect(step.line, format!("{}: {why}", cited.item)))?;
        let Some(paired) = cited.obtained.and_then(|i| paired.get(i)) else {
            return Err(self.unreached(
                step.line,
                "the checker obtains from a sentence the record pairs with no lemma",
            ));
        };
        if paired.reading.witness {
            return Ok(None);
        }
        let side = self.side_of(step, citing::Way::AsWritten, paired.reading)?;
        let label = paired.labels[0].clone();
        let goal_term = self.to_term(goal);
        let proof = self.lemma_instance(
            &label,
            &goal_term,
            side,
            paired.reading.part,
            scope,
            facts,
            step,
            seed,
        )?;
        match proof {
            Built(p) => Ok(Some(p)),
            Declined(d) => Err(self.defect(
                step.line,
                format!(
                    "{label}, which {} names, does not give what {} obtains from: {}",
                    cited.item,
                    step.called(),
                    self.say(&d)
                ),
            )),
        }
    }

    /// ( scope -> instance ) by `label`: the lemma applied at the side of
    /// its conclusion `side` names, or, where its conclusion is an "and"
    /// the sentence is part `part` of (`metamath-reads part N`), applied at
    /// the whole that part fits and the part taken out of it.
    #[allow(clippy::too_many_arguments)]
    fn lemma_instance(
        &mut self,
        label: &str,
        instance: &Term,
        side: LemmaSide,
        part: Option<usize>,
        scope: &Rpn,
        facts: &Facts,
        step: &Step,
        seed: &Binding,
    ) -> Checked<Route<Proof>> {
        let Some(q) = part else {
            self.lemma_side = Some(side);
            return self.apply_lemma(
                label,
                instance,
                scope,
                facts,
                Some(step),
                true,
                Some(seed),
            );
        };
        let statement = self.statement(label);
        let variables = names_of(&statement);
        let mut concluded = statement;
        while concluded.label() == Some("wi") {
            concluded = concluded.children()[1].clone();
        }
        let whole = match (side, concluded.label()) {
            (LemmaSide::Left, Some("wb")) => concluded.children()[0].clone(),
            (LemmaSide::Right, Some("wb")) => concluded.children()[1].clone(),
            _ => concluded,
        };
        let Some(piece) = conjuncts_of(&whole).get(q).cloned() else {
            return Ok(Route::no(format!("{label} concludes no part {}", q + 1)));
        };
        let Some(mut binding) = self.fits_as(&piece, instance, &variables, Some(seed))
        else {
            return Ok(Route::no(format!(
                "part {} of {label} is not the sentence",
                q + 1
            )));
        };
        // A part need not name every variable of the whole: what is left
        // open is what the item's hypotheses say at the citation's values,
        // each the lemma's ask in the order the record says it asks them
        // (`metamath-hypotheses`, the item's order by default).
        if names_of(&whole).iter().any(|v| !binding.contains_key(v)) {
            let asks = self.lemma_asks(label, side);
            let said = self.item_hypotheses_labelled(step)?;
            let (entries, listed) = self.entries_of(step, label)?;
            let read = EntriesRead {
                entries: &entries,
                said: &said,
            };
            let mut next = 0;
            for ask in &asks {
                let Some(filled) =
                    hypotheses_met(ask, &read, &mut next, &binding, &variables)
                else {
                    return Ok(self.no(
                        format!("{label} asks {{}}, which is not the item hypotheses its entries name"),
                        &[&self.rpn(ask)],
                    ));
                };
                binding = filled;
            }
            if listed && next != entries.len() {
                return Ok(Route::no(format!(
                    "{label} asks {next} facts, and the record's metamath-hypotheses lists {}",
                    entries.len()
                )));
            }
        }
        let at = whole.substitute(&binding);
        self.lemma_side = Some(side);
        let proved = take!(self.apply_lemma(
            label,
            &at,
            scope,
            facts,
            Some(step),
            true,
            Some(seed)
        )?);
        // The part by its place, carried to the sentence where set.mm spells
        // it otherwise, x =/= y for the page's x ≠ y.
        let at = self.rpn(&at);
        let Some((taken, proof)) =
            self.conjuncts_proved(&at, proved, scope).get(q).cloned()
        else {
            return Ok(Route::no(format!("{label} concludes no part {}", q + 1)));
        };
        let target = self.rpn(instance);
        Ok(
            match self.written_out_carried(&taken, proof, &target, scope, facts)? {
                Some(p) => Built(p),
                None => {
                    Route::no(format!("part {} of {label} is not the sentence", q + 1))
                }
            },
        )
    }

    /// What the lemma `label` asks, in order: each antecedent, then, where
    /// the sentence is one side of its `↔` (`side`), the other side, which
    /// it is read from (`hypotheses_met` pairs them with the item's).
    fn lemma_asks(&self, label: &str, side: LemmaSide) -> Vec<Term> {
        let mut asks = Vec::new();
        let mut walk = self.statement(label);
        while walk.label() == Some("wi") {
            asks.push(walk.children()[0].clone());
            walk = walk.children()[1].clone();
        }
        if walk.label() == Some("wb") {
            match side {
                LemmaSide::Left => asks.push(walk.children()[1].clone()),
                LemmaSide::Right => asks.push(walk.children()[0].clone()),
                LemmaSide::Whole => {}
            }
        }
        asks
    }

    /// The cited record's hypotheses as the step supplies them (`items`,
    /// from `recorded_hypotheses`), with what the record says each
    /// hypothesis of its lemmas `lemmas` stands for (`metamath_asks`), at
    /// the citation's scope.
    pub(super) fn item_hypotheses(
        &mut self,
        step: &Step,
        record: &Record,
        lemmas: &[String],
        items: Vec<ItemFact>,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<ItemHypotheses> {
        let lists = record
            .metamath_lists()
            .map_err(|why| self.defect(step.line, format!("{}: {why}", record.name)))?;
        Ok(ItemHypotheses {
            lists,
            labels: record.hypotheses.iter().map(|h| h.label.clone()).collect(),
            items,
            lemmas: lemmas.to_vec(),
            scope: scope.clone(),
            at_citation: facts.copy(),
            groups: self.groups_cited(step, scope, facts)?,
        })
    }

    /// What each hypothesis of the item a step cites says at the citation's
    /// values (`Cited::supplied`, `binding_with_written`), as terms in the
    /// step's names, by the hypothesis's label, for the ones the step
    /// supplies.
    fn item_hypotheses_labelled(
        &mut self,
        step: &Step,
    ) -> Checked<Vec<(String, Term)>> {
        let Some(cited) = self.citation_read(step).cloned() else {
            return Ok(Vec::new());
        };
        let labels: Vec<Option<String>> = match self.items.get(&cited.item) {
            Some(Item::Record(r)) => {
                r.hypotheses.iter().map(|h| h.label.clone()).collect()
            }
            _ => Vec::new(),
        };
        let library = self.item_library();
        let binding: NodeBinding = cited.binding_with_written().into_iter().collect();
        let mut out = Vec::new();
        for supplied in &cited.supplied {
            let Some(at) = supplied.at else { continue };
            let Some(Some(label)) = labels.get(at.line).cloned() else {
                continue;
            };
            let filled = filled(&supplied.want, &binding, &library.ctx);
            let read = self.term(&filled)?;
            out.push((label, self.to_term(&read)));
        }
        Ok(out)
    }

    /// The entries for `lemma` in the record the step cites
    /// (`metamath-hypotheses`), and whether it lists them; the item's
    /// hypotheses one for one where it does not. None where the step cites
    /// no record.
    fn entries_of(&mut self, step: &Step, lemma: &str) -> Checked<(Vec<Ask>, bool)> {
        let Some(cited) = self.citation_read(step).cloned() else {
            return Ok((Vec::new(), false));
        };
        let Some(Item::Record(record)) = self.items.get(&cited.item) else {
            return Ok((Vec::new(), false));
        };
        let listed = record
            .metamath_asks(lemma)
            .map_err(|why| self.defect(step.line, format!("{}: {why}", record.name)))?;
        if !listed.is_empty() {
            return Ok((listed, true));
        }
        let each = record
            .hypotheses
            .iter()
            .filter_map(|h| h.label.clone())
            .map(|l| Ask::Items(vec![l]))
            .collect();
        Ok((each, false))
    }

    /// What a `with` target says the lemma's variables stand for, read under
    /// the citation's instantiation.
    pub(super) fn filling(
        &mut self,
        step: &Step,
        item: &'a Record,
    ) -> Checked<Binding> {
        let (label, fills) = targets::lemma(item);
        if fills.is_empty() {
            return Ok(Binding::new());
        }
        // A fill is written in the record's letters, each replaced by what it
        // stands for in the proof's names: a letter the step gives a value is
        // that value as the step writes it, and any other is what the
        // citation makes it (`matched_here`), never what the proof calls by
        // the same letter.
        let given = self.instantiated_nodes(&step.just)?;
        let matched: NodeBinding = self.matched_here(step, item)?.into_iter().collect();
        let mut bound: NodeBinding = matched
            .iter()
            .filter(|(name, _)| !given.iter().any(|v| v.name == name.as_str()))
            .map(|(name, value)| (*name, value.clone()))
            .collect();
        // A value the step gives as a name its citation reads as what the
        // name names, a define the step cites, is that, as the checker
        // matched it (`SYNTAX.md`, a defined name and the term it names are
        // one formula), so a map the fill builds over it runs over the set
        // the claim writes out.
        for v in given {
            let value = match matched.get(&Symbol::of(&v.name)) {
                Some(m) if v.value.is_name() && !m.is_name() => m.clone(),
                _ => v.value,
            };
            bound.insert(Symbol::of(&v.name), value);
        }
        let library = self.item_library();
        // A class a fill puts in may bind a letter of its own that the lemma
        // keeps apart from the variable it fills: a lemma about a sequence
        // may keep n apart from F, and F be the map sending n ∈ ℕ to s(n). Such a letter is
        // spelt with one the lemma uses nowhere.
        let theirs: BTreeSet<String> =
            match label.as_deref().and_then(|l| self.b.sigs.get(l)) {
                Some(sig) => sig
                    .statement
                    .iter()
                    .chain(sig.essentials.iter().flatten())
                    .map(|t| t.to_string())
                    .collect(),
                None => BTreeSet::new(),
            };
        let mut names = Vec::new();
        let mut terms = Vec::new();
        for (name, formula) in &fills {
            let fill = Written::new(formula, &item.path, item.line);
            let node =
                self.in_its_names(Item::Record(item), |me| me.read_one(&fill))?;
            let node = filled(&node, &bound, &library.ctx);
            let term = self.term(&node)?;
            names.push(Symbol::of(name));
            terms.push(self.to_term(&term));
        }
        let Some(apart) = self.put_apart(&terms, &Binding::new(), &theirs) else {
            return Err(self.defect(
                step.line,
                "no letter is left to keep a fill's bound letters apart from the lemma's",
            ));
        };
        Ok(names.into_iter().zip(apart).collect())
    }

    /// What a citation pushes, in the order the cited theorem's own statement
    /// declares, and that statement over its own variables in that order.
    /// Each of its variables is what it stands at in `applied`, the
    /// statement as this proof applies it: a variable is told by where it
    /// stands, so a bound letter of any binder is found as a class is.
    pub(super) fn cited_pushes(
        &self,
        step: &Step,
        name: &str,
        applied: &Rpn,
    ) -> Checked<Pushed> {
        let said = (self.statements)(name).ok_or_else(|| {
            self.defect(
                step.line,
                format!(
                    "{name}, which this step cites, has no built file under corpus/elaboration/: build it first, or build everything with `parley build metamath`"
                ),
            )
        })?;
        let words: Vec<&str> = said.split_whitespace().skip(1).collect();
        let pattern = self.b.syntax().parse(&words, "wff")?;
        let mut theirs: Vec<Symbol> = Vec::new();
        for token in words.iter().copied() {
            if let Some(label) = self.b.flabel.get(token) {
                if !theirs.contains(&label) {
                    theirs.push(label);
                }
            }
        }
        theirs.sort_by_key(|label| self.b.float_order(label).unwrap_or(usize::MAX));
        let variables: BTreeSet<Symbol> =
            theirs.iter().map(|l| self.sig(l).statement[1]).collect();
        let Some(binding) = fit(
            &pattern,
            &self.to_term(applied),
            &Binding::new(),
            &variables,
        ) else {
            return Err(self.defect(
                step.line,
                format!(
                    "{name} states {}, which is not what this step applies",
                    self.render(&self.rpn(&pattern))
                ),
            ));
        };
        let values = theirs
            .iter()
            .map(|l| self.rpn(&binding[self.sig(l).statement[1].as_str()]))
            .collect();
        let floats = theirs
            .iter()
            .map(|l| {
                let float = &self.sig(l).statement;
                Float {
                    typecode: float[0],
                    variable: float[1],
                }
            })
            .collect();
        Ok(Pushed {
            values,
            statement: said.split_whitespace().map(Symbol::of).collect(),
            floats,
        })
    }

    /// What the cited theorem of `pushed` concludes, at what the citation
    /// gives its classes, each letter it binds in its conclusion alone given
    /// one nothing holds: one letter of the theorem's is one letter
    /// throughout, as applying it asks. A letter its hypotheses write too,
    /// where it has any (`supposes`), keeps the one they were supplied over.
    /// None when no letter is left to move one to.
    pub(super) fn concluded_apart(
        &self,
        pushed: &Pushed,
        supposes: bool,
    ) -> Checked<Option<Rpn>> {
        let words: Vec<&str> = pushed
            .statement
            .iter()
            .skip(1)
            .map(|s| s.as_str())
            .collect();
        let states = self.b.syntax().parse(&words, "wff")?;
        let (supposed, concludes) = match (supposes, states.children()) {
            (true, [supposed, concludes]) => (names_of(supposed), concludes.clone()),
            _ => (Default::default(), states.clone()),
        };
        let mut binding = Binding::new();
        let mut bound: Vec<Symbol> = Vec::new();
        for (float, value) in pushed.floats.iter().zip(&pushed.values) {
            let own = float.typecode.as_str() == "setvar"
                && !supposed.contains(&float.variable);
            match own {
                true => bound.push(float.variable),
                false => {
                    binding.insert(float.variable, self.to_term(value));
                }
            }
        }
        let fresh = {
            let spelt: Vec<&Term> = binding.values().collect();
            self.unheld_for(bound, &spelt)
        };
        Ok(fresh.map(|fresh| {
            binding.extend(fresh);
            self.rpn(&concludes.substitute(&binding))
        }))
    }

    /// What each letter of a cited corpus theorem stands for where the
    /// citation fixes it, as a term in the step's own names, each read in
    /// the names as they stand before any is given, as the checker read the
    /// citation (`cited_here`): first what the citation's own pairs give as
    /// the page writes them (`Cited::written`), `a := b/k, b := a/k` swapping
    /// the two, a define they name kept by its name, then what
    /// its match gives the rest (`Cited::binding`). An obtain's is read off
    /// the lines it cites, as `obtain B: thm:convergent-bounded, from 1.1`
    /// finds x in 1.1.
    pub(in crate::metamath) fn corpus_matched(
        &mut self,
        step: &Step,
        other: &'a Theorem,
    ) -> Checked<IndexMap<String, Rpn>> {
        let mut out = IndexMap::new();
        let obtain = step.just.head.is(Method::Obtain);
        let taken = self.cited_here(step, &other.qualified())?;
        for (name, node) in &taken.written {
            let value = self.matched_value(other, name, node, &taken)?;
            out.insert(name.to_string(), value);
        }
        // A name the match gives itself, as a library function's C in
        // C(m, k) is, stands as it already does.
        for (name, node) in &taken.binding {
            if out.contains_key(name.as_str())
                || (node.is_name() && node.text() == *name)
            {
                continue;
            }
            // An obtain reads a letter it obtains, which the proof names by
            // the same word, as that name, as it reads the item's sentence;
            // every other letter, `k` of `card-nonempty` where the proof has
            // a k of its own, is what the match gives it.
            if obtain
                && step.just.obtained.iter().any(|o| *o == *name)
                && self.names.contains_key(name.as_str())
            {
                continue;
            }
            let value = self.matched_value(other, name, node, &taken)?;
            out.insert(name.to_string(), value);
        }
        Ok(out)
    }

    /// A letter of the cited corpus theorem `other` at its value `node`, as
    /// a term in the step's names. A function letter given a rule, t := x ↦
    /// x·c, by the match or by the citation's own pair where the define it
    /// names is read out, stands for the map the rule is over the letter's
    /// domain, as a function a define gives by a rule is read where it is
    /// written alone (`rule_as_map`). One given a function of the page's on
    /// a part of its domain, g : M → ℤ of the page's g : X → ℤ, stands for
    /// the map sending x ∈ M to g(x), as a function of set.mm's is on one
    /// domain (`on_a_part`).
    fn matched_value(
        &mut self,
        other: &'a Theorem,
        name: &Symbol,
        node: &Node,
        taken: &Cited,
    ) -> Checked<Rpn> {
        let binding = &taken.binding;
        if node.is_name() && self.on_a_part(name, taken)? {
            if let Some(map) = self.map_on_asked(other, name, node, binding)? {
                return self.term(&map);
            }
        }
        if node.notation() == PROPERTY_OF {
            if let Some(map) = self.rule_as_map(other, name, node, binding)? {
                return self.term(&map);
            }
        }
        self.term(node)
    }

    /// Whether the checker supplied the type the citation asks of its item's
    /// function letter `name` from another than the function's own: the type
    /// its `let` declares on a set holding the one asked
    /// (`SuppliedBy::OnAPart`), or a line saying its values on the one asked
    /// (`SuppliedBy::DefinedValues`), where a define does not give it on
    /// that set.
    fn on_a_part(&mut self, name: &Symbol, taken: &Cited) -> Checked<bool> {
        let asked = taken.supplied.iter().find(|s| {
            s.want.notation() == FUNCTION_TYPE
                && s.want
                    .children()
                    .first()
                    .is_some_and(|f| f.is_name() && f.text() == *name)
        });
        let Some(asked) = asked else {
            return Ok(false);
        };
        match &asked.by {
            SuppliedBy::OnAPart { .. } => Ok(true),
            SuppliedBy::DefinedValues { .. } => {
                let library = self.item_library();
                let said =
                    filled(&asked.want, &taken.binding_with_written(), &library.ctx);
                let [function, domain, _] = said.children() else {
                    return Ok(false);
                };
                let own = self.defined_on(&function.text())?;
                let none = IndexMap::new();
                Ok(!own.is_some_and(|own| {
                    matching::alike(&own, domain, &library.ctx, &none, &none)
                }))
            }
            _ => Ok(false),
        }
    }

    /// The set a define of the page gives the function `name` on, of one
    /// argument. None where no define gives it so.
    fn defined_on(&mut self, name: &str) -> Checked<Option<Node>> {
        for d in &self.thm.defines {
            let Built(DefineParts::One(def)) = define_parts(&d.text) else {
                continue;
            };
            if let (true, [param]) = (def.name == name, def.params.as_slice()) {
                return Ok(Some(
                    self.read_one(&param.domain_written(&d.path, d.line))?,
                ));
            }
        }
        Ok(None)
    }

    /// The map sending x ∈ D to `function`(x), D the set the `let` of
    /// `other` gives its letter `name` on, in the step's names. None where
    /// no `let` of it types the letter.
    fn map_on_asked(
        &mut self,
        other: &'a Theorem,
        name: &str,
        function: &Node,
        binding: &NodeBinding,
    ) -> Checked<Option<Node>> {
        let Some(domain) = self.function_domain(other, name)? else {
            return Ok(None);
        };
        let domain = matching::substitute_apart_by(&domain, binding, &self.g.binders());
        let sort = domain.sort().held().unwrap_or_else(Sort::unknown);
        let letter = Node::name(sort, MAP_LETTERS[0]);
        let at = page::made_as(self.g, "_(_)", vec![function.clone(), letter.clone()]);
        Ok(at.and_then(|at| self.map_over(&letter, &at, domain)))
    }

    /// The map a rule bound to a cited theorem's function letter is, over
    /// the domain the theorem's `let` gives the letter, put in the step's
    /// names: t := x ↦ x·c, of `let t : X → ℤ`, is the map sending x ∈ X to
    /// x·c. None where no `let` of the theorem types the letter.
    pub(super) fn rule_as_map(
        &mut self,
        other: &'a Theorem,
        name: &str,
        rule: &Node,
        binding: &NodeBinding,
    ) -> Checked<Option<Node>> {
        // A rule holds its letter as its text and its body as its one part.
        let [body] = rule.children() else {
            return Ok(None);
        };
        let Some(domain) = self.function_domain(other, name)? else {
            return Ok(None);
        };
        let domain = matching::substitute_apart_by(&domain, binding, &self.g.binders());
        Ok(self.map_over(rule, body, domain))
    }

    /// The map sending x ∈ `domain` to `body`, the body of the rule `rule`,
    /// which holds x as its text. None where no letter is left to bind.
    fn map_over(&self, rule: &Node, body: &Node, domain: Node) -> Option<Node> {
        // The map binds a letter of its own, apart from every letter the
        // step holds, the domain and the body write: where the map is
        // applied at the bound letter of a sum or product over the
        // domain, the two are kept apart (`fvmptd3`).
        let used: BTreeSet<String> = body
            .names()
            .into_iter()
            .chain(domain.names())
            .chain(self.names.keys().cloned())
            .collect();
        let fresh = MAP_LETTERS.iter().find(|l| !used.contains(**l))?;
        let sort = body
            .walk()
            .into_iter()
            .find(|n| n.is_name() && n.text() == rule.text())
            .map(|n| n.sort().clone())
            .or_else(|| domain.sort().held())
            .unwrap_or_else(Sort::unknown);
        let letter = Node::name(sort, fresh);
        let mut put = NodeBinding::new();
        put.insert(rule.text(), letter.clone());
        let body = matching::substitute_apart_by(body, &put, &self.g.binders());
        page::made_as(
            self.g,
            "the map sending _ ∈ _ to _",
            vec![letter, domain, body],
        )
    }

    /// The map `rule` is where it is the rule of one of the proof's own
    /// defines, x ↦ (d if x = c, x otherwise) of `let r(x) = …, for x ∈ A`,
    /// over the define's domain. A theorem stated over a define of its own
    /// is cited with the two defines read out, and its tree and the claim's
    /// both hold the rule. None where no define of the proof has it.
    fn defined_rule_as_map(&mut self, rule: &Node) -> Checked<Option<Node>> {
        let [body] = rule.children() else {
            return Ok(None);
        };
        let library = self.item_library();
        let none = IndexMap::new();
        for d in &self.thm.defines {
            let Built(DefineParts::One(one)) = define_parts(&d.text) else {
                continue;
            };
            let [param] = one.params.as_slice() else {
                continue;
            };
            let own = self.read_one(&d.rule(&one.body))?;
            let letter = self.read_one(&d.formula(&param.name))?;
            let put = NodeBinding::from_iter([(letter.text(), rule_letter(rule))]);
            let own = matching::substitute_apart_by(&own, &put, &self.g.binders());
            // The checker's tree may write the rule's condition turned, 5 < x
            // of the page's x > 5: the two are one, as the checker reads
            // them.
            if matching::alike(&own, body, &library.ctx, &none, &none) {
                let domain = self.read_one(&d.domain(param))?;
                return Ok(self.map_over(rule, body, domain));
            }
        }
        Ok(None)
    }

    /// The set the cited theorem `other` has its function letter `name` on,
    /// in the theorem's names: X of `let t : X → ℤ`. None where no `let`
    /// types the letter.
    fn function_domain(
        &mut self,
        other: &'a Theorem,
        name: &str,
    ) -> Checked<Option<Node>> {
        for h in other.hypotheses.iter().filter(|h| h.kind == Intro::Let) {
            let typed = self.in_its_names(Item::Theorem(other), |me| {
                me.hypothesis_node(Intro::Let, &h.body(&other.path))
            })?;
            let (FUNCTION_TYPE, [f, domain, _]) = (typed.notation(), typed.children())
            else {
                continue;
            };
            if f.is_name() && f.text() == name {
                return Ok(Some(domain.clone()));
            }
        }
        Ok(None)
    }

    /// `trees`, of the corpus theorem `step` cites and its claim, with each
    /// function the citation gives as a rule and a tree writes alone, s of
    /// `s : A → A is one-to-one` or the define's name r read out for it,
    /// read as the map the rule is (`rules_as_maps`). `trees` as they are
    /// where the step cites none.
    pub(super) fn cited_rules_as_maps(
        &mut self,
        step: &Step,
        mut trees: [Node; 4],
    ) -> Checked<[Node; 4]> {
        let Some(cited) = self.citation_read(step) else {
            return Ok(trees);
        };
        let binding: NodeBinding = cited.binding_with_written().into_iter().collect();
        let Some(Item::Theorem(other)) = self.items.get(&cited.item).copied() else {
            return Ok(trees);
        };
        for tree in &mut trees {
            *tree = self.rules_as_maps(other, tree, &binding)?;
        }
        Ok(trees)
    }

    /// `node` with each rule of `binding`, a citation of the theorem
    /// `other`, that it writes alone read as a map (`rule_as_map`).
    fn rules_as_maps(
        &mut self,
        other: &'a Theorem,
        node: &Node,
        binding: &NodeBinding,
    ) -> Checked<Node> {
        if node.notation() == PROPERTY_OF {
            let given: Vec<Symbol> = binding
                .iter()
                .filter(|(_, value)| value.spelt_alike(node))
                .map(|(name, _)| *name)
                .collect();
            for name in given {
                if let Some(map) = self.rule_as_map(other, &name, node, binding)? {
                    return Ok(map);
                }
            }
            let own = self.defined_rule_as_map(node)?;
            return Ok(own.unwrap_or_else(|| node.clone()));
        }
        let mut parts = Vec::new();
        for part in node.children() {
            parts.push(self.rules_as_maps(other, part, binding)?);
        }
        Ok(node.with_children(parts))
    }
}

/// The letter `rule` binds, x of x ↦ x·c, as a name.
fn rule_letter(rule: &Node) -> Node {
    let written = rule
        .walk()
        .into_iter()
        .find(|n| n.is_name() && n.text() == rule.text());
    written.unwrap_or_else(|| Node::name(Sort::unknown(), &rule.text()))
}
