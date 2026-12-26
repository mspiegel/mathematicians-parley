//! Renaming, tidying and reaching.

use std::mem;

use super::*;
use crate::metamath;

/// One "there is" of a lemma's conclusion, as set.mm writes it: the letter
/// it binds and the set the letter is in.
struct ExistsLayer {
    letter: Rpn,
    domain: Rpn,
}

/// Two terms that differ in their bound letters, each binder inside them
/// that binds one of the letters renamed moved to a spare letter, the same
/// on both sides where the two binders stand in one place
/// (`Elaborator::inner_moved_apart`).
struct MovedApart {
    given: Term,
    want: Term,
}

/// The children of two terms, moved apart as `MovedApart` moves a term.
struct MovedApartParts {
    given: Vec<Term>,
    want: Vec<Term>,
}

impl<'a> Elaborator<'a> {
    /// The two as one claim, spelt with different bound variables:
    /// `cbvrexvw` is set.mm saying those are one claim. Closed, and lifted
    /// by closed lemmas, since none of this wants a scope.
    pub fn renaming(&mut self, given: &Term, want: &Term) -> Checked<Option<Proof>> {
        if self.rpn(given) == self.rpn(want) {
            return Ok(None); // nothing is spelt differently
        }
        if given.label() != want.label()
            || given.children().len() != want.children().len()
        {
            return Ok(None);
        }
        let Some(label) = given.label().map(str::to_string) else {
            return Ok(None);
        };
        let by_parts = rules::binder(&label)
            .filter(|b| b.renamed_by_parts)
            .and_then(|b| rules::walked(b.label));
        if let Some(walked) = by_parts {
            let (same_lemma, cross) = (walked.body_lemma, walked.letter_lemma);
            let (body, variable, other, renamed, over);
            if given.children().len() == 3 {
                body = given.children()[0].clone();
                variable = given.children()[1].clone();
                over = Some(given.children()[2].clone());
                other = want.children()[0].clone();
                renamed = want.children()[1].clone();
                let runs = want.children()[2].clone();
                if self.rpn(over.as_ref().unwrap()) != self.rpn(&runs) {
                    // The domains may be one class spelt with other bound
                    // letters inside. The domain is carried across first,
                    // and the rest renamed.
                    let lemma = lookup(rules::DOMAIN, &label);
                    let same_class = self.class_alpha(over.as_ref().unwrap(), &runs)?;
                    let (Some(lemma), Some(same_class)) = (lemma, same_class) else {
                        return Ok(None);
                    };
                    let moved = Term::apply(
                        &label,
                        vec![body.clone(), variable.clone(), runs.clone()],
                    );
                    let Some(first) =
                        self.by_lemma(lemma, given, &moved, &[&same_class])
                    else {
                        return Ok(None);
                    };
                    if self.rpn(&moved) == self.rpn(want) {
                        return Ok(Some(first));
                    }
                    let Some(rest) = self.renaming(&moved, want)? else {
                        return Ok(None);
                    };
                    return Ok(Some(self.b.ap(
                        "bitri",
                        &binds! {"ph" => self.rpn(given), "ps" => self.rpn(&moved), "ch" => self.rpn(want)},
                        &[&first, &rest],
                    )));
                }
            } else {
                body = given.children()[0].clone();
                variable = given.children()[1].clone();
                other = want.children()[0].clone();
                renamed = want.children()[1].clone();
                over = None;
            }
            let x = self.rpn(&variable);
            let mut binds =
                binds! {"ph" => self.rpn(&body), "ps" => self.rpn(&other), "x" => &x};
            if let Some(over) = &over {
                binds.insert("A".to_string(), self.rpn(over));
            }
            let bound = |me: &Self, said: &Rpn| -> Rpn {
                match &over {
                    Some(runs) => t!(said, x, me.rpn(runs), label),
                    None => t!(said, x, label),
                }
            };
            if variable.variable() == renamed.variable() {
                let Some(inner) = self.renaming(&body, &other)? else {
                    return Ok(None);
                };
                return Ok(Some(self.b.ap(same_lemma, &binds, &[&inner])));
            }
            // The cross lemma keeps the new letter apart from the old body
            // and the old letter apart from the new: a class inside that
            // binds either is moved to a spare letter first, and the three
            // renamings joined. A class inside binding the side's own letter
            // again, the map of `∀x ∈ ℝ, ((x ∈ ℝ ↦ F(x))(x)) ∈ ℝ`, is moved
            // too, or once the bodies agree the new letter is bound in the
            // old body. Binders in one place of the two sides go to one
            // spare (`inner_moved_apart`).
            let y = self.rpn(&renamed);
            let (Some(x_name), Some(y_name)) =
                (variable.variable(), renamed.variable())
            else {
                return Ok(None);
            };
            let (x_name, y_name) = (x_name.to_string(), y_name.to_string());
            let caught = self.rpn(&body).tokens().iter().any(|t| *t == y.to_string())
                || self
                    .rpn(&other)
                    .tokens()
                    .iter()
                    .any(|t| *t == x.to_string());
            if caught || binds_inside(given, &x_name) || binds_inside(want, &y_name) {
                let letters = [Symbol::of(&x_name), Symbol::of(&y_name)];
                let Some(apart) = self.inner_moved_apart(given, want, &letters) else {
                    return Ok(None);
                };
                let (given_moved, want_moved) = (apart.given, apart.want);
                if self.rpn(&given_moved) == self.rpn(given)
                    && self.rpn(&want_moved) == self.rpn(want)
                {
                    return Ok(None);
                }
                let mut made: Option<Proof> = None;
                let from = self.rpn(given);
                for (one, two) in [
                    (given.clone(), given_moved.clone()),
                    (given_moved.clone(), want_moved.clone()),
                    (want_moved.clone(), want.clone()),
                ] {
                    if self.rpn(&one) == self.rpn(&two) {
                        continue;
                    }
                    let Some(step) = self.renaming(&one, &two)? else {
                        return Ok(None);
                    };
                    let to = self.rpn(&two);
                    made = Some(match made {
                        None => step,
                        Some(sofar) => self.b.ap(
                            "bitri",
                            &binds! {"ph" => &from, "ps" => self.rpn(&one), "ch" => &to},
                            &[&sofar, &step],
                        ),
                    });
                }
                return Ok(made);
            }
            // The cross lemma changes one binder and wants a hypothesis
            // relating the two bodies at x = y, which a body still spelt two
            // ways inside is not. So the bodies are made to agree first, over
            // this binder as it stands, and only then is it changed.
            let here = self.free_renamed(&other, &y, &x);
            let mut middle = binds.clone();
            middle.insert("ph".to_string(), self.rpn(&here));
            let at = t!(
                t!(x, "cv", y, "cv", "wceq"),
                t!(middle["ph"], binds["ps"], "wb"),
                "wi"
            );
            let Built(said) = self.prove_essential(
                &self.to_term(&at),
                &Rpn::default(),
                &Facts::new(),
            )?
            else {
                return Ok(None);
            };
            let mut crossed = middle.clone();
            crossed.insert("y".to_string(), y.clone());
            let changed = self.b.ap(cross, &crossed, &[&said]);
            if middle["ph"] == binds["ph"] {
                return Ok(Some(changed));
            }
            let Some(inner) = self.renaming(&body, &here)? else {
                return Ok(None);
            };
            let mut agreeing = binds.clone();
            agreeing.insert("ps".to_string(), middle["ph"].clone());
            let agreed = self.b.ap(same_lemma, &agreeing, &[&inner]);
            return Ok(Some(self.b.ap(
                "bitri",
                &binds! {"ph" => bound(self, &binds["ph"]), "ps" => bound(self, &middle["ph"]), "ch" => self.rpn(want)},
                &[&agreed, &changed],
            )));
        }
        let spelt: Vec<Rpn> = given.children().iter().map(|c| self.rpn(c)).collect();
        let other: Vec<Rpn> = want.children().iter().map(|c| self.rpn(c)).collect();
        // Both halves of an implication may be spelt differently at once. The
        // lifters each change one side and hold the other, so the sides are
        // changed one at a time and the halfway claim is what joins the two.
        let mut here = spelt.clone();
        let start = applied(&spelt, &label, None);
        let mut proof: Option<Proof> = None;
        for slot in (0..spelt.len()).filter(|&i| spelt[i] != other[i]) {
            // A connective carries a renamed statement, and a predicate over
            // classes a class renamed inside it (`class_alpha`); either
            // lemma is applied by matching what it states to the claim
            // before and after, whatever else the constructor takes.
            let (lemma, inner) = if let Some(lemma) = rules::renamed(&label, slot) {
                (
                    lemma,
                    self.renaming(&given.children()[slot], &want.children()[slot])?,
                )
            } else if let Some(lemma) = rules::PREDICATE_LIFT
                .iter()
                .find(|(l, s, _)| *l == label && *s == slot)
                .map(|(_, _, lemma)| *lemma)
            {
                (
                    lemma,
                    self.class_alpha(&given.children()[slot], &want.children()[slot])?,
                )
            } else {
                return Ok(None);
            };
            let Some(inner) = inner else {
                return Ok(None);
            };
            let was = applied(&here, &label, None);
            let mut next = here.clone();
            next[slot] = other[slot].clone();
            let now = applied(&next, &label, None);
            let Some(step) = self.by_lemma(
                lemma,
                &self.to_term(&was),
                &self.to_term(&now),
                &[&inner],
            ) else {
                return Ok(None);
            };
            here = next;
            proof = Some(match proof {
                None => step,
                Some(p) => self.b.ap(
                    "bitri",
                    &binds! {"ph" => &start, "ps" => &was, "ch" => applied(&here, &label, None)},
                    &[&p, &step],
                ),
            });
        }
        Ok(proof)
    }

    /// A proof of a claim, made a proof of the literal instance it is with
    /// identity elements dropped (`Row::Identity`): L(p) ≤ L(p) carried to
    /// L(p) ≤ L(p + 0). None where the two differ in anything else.
    pub fn tidied(
        &mut self,
        proof: &Proof,
        said: &Rpn,
        want: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        if said == want {
            return Ok(Some(proof.clone()));
        }
        // What the identity law asks inside is not reached by tidying again
        // (`Elaborator::tidying`).
        if !self.tidying.is_empty() {
            return Ok(None);
        }
        self.tidying.insert(want.clone());
        let (from, to) = (self.to_term(said), self.to_term(want));
        let across = self.congruence(
            &from,
            &to,
            scope,
            facts,
            None,
            &Leaf::Rows(vec![Row::Identity]),
        );
        self.tidying.shift_remove(want);
        Ok(match across? {
            Built(across) => {
                Some(pf!(self.b; scope, said, want, proof, across, "mpbid"))
            }
            Declined(_) => None,
        })
    }

    /// The term with every identity element dropped where it stands, parts
    /// first.
    pub fn without_identities(&self, term: &Term) -> Term {
        if term.variable().is_some() || term.children().is_empty() {
            return term.clone();
        }
        let kids: Vec<Term> = term
            .children()
            .iter()
            .map(|c| self.without_identities(c))
            .collect();
        let mut out = term.with_children(kids);
        while let Some(kept) = self.identity_dropped(&out) {
            out = kept;
        }
        out
    }

    /// A proof of a claim, made a proof of it spelt another way: what is
    /// proved is the same claim, and `same` is what says so, asking nothing
    /// of the scope.
    pub fn respelt(
        &mut self,
        proof: &Proof,
        said: &Rpn,
        want: &Rpn,
        scope: &Rpn,
    ) -> Checked<Option<Proof>> {
        if said == want {
            return Ok(Some(proof.clone()));
        }
        // The same equation the other way round, as a block's last line may
        // claim what the block says turned (`SYNTAX.md`, an equation either
        // way round is the same claim).
        if self
            .turned_claim(said)
            .is_some_and(|(turned, _)| turned == *want)
        {
            return Ok(self
                .turned_proof(scope, said, proof.clone())
                .map(|t| t.proof));
        }
        let alike = self.written_out_alike(
            &self.to_term(said),
            &self.to_term(want),
            scope,
            &Facts::new(),
        )?;
        let Built(alike) = alike else {
            return Ok(None);
        };
        Ok(Some(pf!(self.b; scope, said, want, proof, alike, "mpbid")))
    }

    /// ( scope -> want ) from `proof` of ( scope -> said ), where the two
    /// differ only in the letters they bind (`rebound`): ∀x ∈ ℕ as ∀q ∈ ℕ,
    /// carried across by `rebound_proof`. The one way the build carries a
    /// fact over renamed letters. None where they differ otherwise.
    pub fn renamed_across(
        &mut self,
        said: &Rpn,
        proof: Proof,
        want: &Rpn,
        scope: &Rpn,
    ) -> Checked<Option<Proof>> {
        if !self.rebound(said, want) {
            return Ok(None);
        }
        let (one, other) = (self.to_term(said), self.to_term(want));
        let Route::Built(across) = self.rebound_proof(&one, &other)? else {
            return Ok(None);
        };
        let tied = pf!(self.b; t!(said, want, "wb"), scope, across, "a1i");
        Ok(Some(pf!(self.b; scope, said, want, proof, tied, "mpbid")))
    }

    /// `renaming` by way of letters neither statement holds: every letter
    /// the first statement binds where the second binds another, under a
    /// statement's binder or a class's, is moved to one nothing holds, and
    /// the statement is renamed from there, where nothing can be caught. The
    /// letters are only looked at, not taken.
    ///
    /// A letter both bind at the same place stays: a sequence by recursion
    /// written out binds letters inside it, which the two statements share,
    /// and set.mm has no lemma carrying a renaming through a sequence.
    pub fn renaming_apart(&mut self, said: &Rpn, want: &Rpn) -> Checked<Option<Proof>> {
        let mut letters: Vec<Symbol> = Vec::new();
        // Letters both bind at the same place, and the letters the second
        // binds where the first binds another: a shared letter that is also
        // one the renaming goes to is moved too, as the map given for F in
        // `A. i e. NN ( ( n e. NN |-> B ) ` i ) <_ C` is when i goes to n.
        let mut shared: Vec<Symbol> = Vec::new();
        let mut targets: Vec<Symbol> = Vec::new();
        let mut rest = vec![(self.to_term(said), Some(self.to_term(want)))];
        while let Some((node, theirs)) = rest.pop() {
            // Where the two are built alike, each part is compared with the
            // other's part in its place; below a place where they are not,
            // no letter of the first is bound where the second binds it.
            let theirs = theirs.filter(|t| {
                t.label() == node.label() && t.children().len() == node.children().len()
            });
            // What a binder binds is the set variable it takes as an
            // operand, wherever the binder puts it.
            let binder = node
                .label()
                .and_then(rules::binder)
                .is_some_and(|b| b.renamed_by_parts || b.class);
            for (at, kid) in node.children().iter().enumerate() {
                let other = theirs.as_ref().map(|t| t.children()[at].clone());
                rest.push((kid.clone(), other.clone()));
                if !binder {
                    continue;
                }
                let Some(letter) = kid.variable_symbol() else {
                    continue;
                };
                if self.typecode(self.rpn(kid).alone().unwrap_or_default()) != "setvar"
                {
                    continue;
                }
                let theirs = other.and_then(|o| o.variable_symbol());
                if theirs == Some(letter) {
                    shared.push(letter);
                    continue;
                }
                if let Some(theirs) = theirs {
                    targets.push(theirs);
                }
                if !letters.contains(&letter) {
                    letters.push(letter);
                }
            }
        }
        for letter in shared {
            if targets.contains(&letter) && !letters.contains(&letter) {
                letters.push(letter);
            }
        }
        if letters.is_empty() {
            return Ok(None); // it binds nothing, so it is not the other respelt
        }
        let Some(moved) =
            self.unheld_for(letters, &[&self.to_term(said), &self.to_term(want)])
        else {
            return Ok(None);
        };
        let middle = self.to_term(said).substitute(&moved);
        let there = self.renaming(&self.to_term(said), &middle)?;
        let back = self.renaming(&middle, &self.to_term(want))?;
        let (Some(there), Some(back)) = (there, back) else {
            return Ok(None);
        };
        Ok(Some(self.b.ap(
            "bitri",
            &binds! {"ph" => said, "ps" => self.rpn(&middle), "ch" => want},
            &[&there, &back],
        )))
    }

    /// A set variable no name in the proof holds and none of `terms` spells,
    /// or None when there is none left. Looked at, not taken.
    pub fn unheld(&self, terms: &[&Term]) -> Option<Term> {
        let mut held = self.names_held();
        held.extend(self.reserved.iter().cloned());
        held.extend(self.bound_as.values().cloned());
        for t in terms {
            held.extend(self.rpn(t).tokens().iter().map(|t| t.to_string()));
        }
        let free = self.spare.iter().find(|v| !held.contains(*v))?;
        Some(self.var_of(free))
    }

    /// `given` and `want`, whose own binder is being renamed, with every
    /// binder inside either that binds one of `letters` moved to a spare
    /// letter. Two binders standing in one place of the two terms are moved
    /// to one spare, whatever letters they bind: an inner binder may keep
    /// its letter across the renaming (∀x, beside ∀t over a body holding
    /// ∀x again) or be renamed with the outer one, and only the place says
    /// which binder answers to which. None where too few letters are left.
    fn inner_moved_apart(
        &self,
        given: &Term,
        want: &Term,
        letters: &[Symbol],
    ) -> Option<MovedApart> {
        let mut spares: IndexMap<(Symbol, Symbol), Term> = IndexMap::new();
        let roots = [given, want];
        let parts =
            self.parts_moved_apart(given, want, letters, &roots, &mut spares)?;
        Some(MovedApart {
            given: given.with_children(parts.given),
            want: want.with_children(parts.want),
        })
    }

    /// The children of `given` and `want`, each moved apart
    /// (`binders_moved_apart`); the two unchanged where their shapes part.
    fn parts_moved_apart(
        &self,
        given: &Term,
        want: &Term,
        letters: &[Symbol],
        roots: &[&Term],
        spares: &mut IndexMap<(Symbol, Symbol), Term>,
    ) -> Option<MovedApartParts> {
        if given.children().len() != want.children().len() {
            return Some(MovedApartParts {
                given: given.children().to_vec(),
                want: want.children().to_vec(),
            });
        }
        let mut parts = MovedApartParts {
            given: Vec::new(),
            want: Vec::new(),
        };
        for (g, w) in given.children().iter().zip(want.children()) {
            let moved = self.binders_moved_apart(g, w, letters, roots, spares)?;
            parts.given.push(moved.given);
            parts.want.push(moved.want);
        }
        Some(parts)
    }

    /// `given` and `want`, standing in one place of two terms, with the
    /// binder each is moved to a spare where either binds one of `letters`,
    /// and the binders inside moved the same way.
    fn binders_moved_apart(
        &self,
        given: &Term,
        want: &Term,
        letters: &[Symbol],
        roots: &[&Term],
        spares: &mut IndexMap<(Symbol, Symbol), Term>,
    ) -> Option<MovedApart> {
        let unchanged = || MovedApart {
            given: given.clone(),
            want: want.clone(),
        };
        if given.variable().is_some()
            || want.variable().is_some()
            || given.label() != want.label()
            || given.children().len() != want.children().len()
        {
            return Some(unchanged());
        }
        let bound = (given.label() != Some("cv"))
            .then(|| {
                given
                    .children()
                    .iter()
                    .zip(want.children())
                    .find_map(|(g, w)| {
                        let (a, b) = (g.variable_symbol()?, w.variable_symbol()?);
                        (letters.contains(&a) || letters.contains(&b)).then_some((a, b))
                    })
            })
            .flatten();
        let (given, want) = match bound {
            Some(pair) => {
                if !spares.contains_key(&pair) {
                    let mut seen: Vec<&Term> = roots.to_vec();
                    seen.extend(spares.values());
                    let spare = self.unheld(&seen)?;
                    spares.insert(pair, spare);
                }
                let spare = spares[&pair].clone();
                let moved = |term: &Term, letter: Symbol| {
                    let mut put = Binding::new();
                    put.insert(letter, spare.clone());
                    term.substitute(&put)
                };
                (moved(given, pair.0), moved(want, pair.1))
            }
            None => (given.clone(), want.clone()),
        };
        let parts = self.parts_moved_apart(&given, &want, letters, roots, spares)?;
        Some(MovedApart {
            given: given.with_children(parts.given),
            want: want.with_children(parts.want),
        })
    }

    /// Each of `letters` with a letter of its own from `unheld`: none that
    /// `terms` spells or that another of them was given. None when too few
    /// are left. Looked at, not taken.
    pub fn unheld_for(
        &self,
        letters: impl IntoIterator<Item = Symbol>,
        terms: &[&Term],
    ) -> Option<Binding> {
        let mut moved = Binding::new();
        for letter in letters {
            let fresh = {
                let mut seen: Vec<&Term> = terms.to_vec();
                seen.extend(moved.values());
                self.unheld(&seen)?
            };
            moved.insert(letter, fresh);
        }
        Some(moved)
    }

    /// `terms` with `values` put in, each letter a binder in them binds that
    /// a value spells, or that `apart` names, first moved to a letter
    /// nothing holds (`unheld_for`): substitution that captures nothing, the
    /// one rule by which a value goes under a binder. A letter is moved the
    /// same way in every one of `terms`, as a theorem's set variable is one
    /// variable across its hypotheses and statement, and at once with the
    /// values put in, so a value's own letter is not moved. A letter
    /// `values` gives is put in, not moved. None where too few letters are
    /// left.
    pub fn put_apart(
        &self,
        terms: &[Term],
        values: &Binding,
        apart: &BTreeSet<String>,
    ) -> Option<Vec<Term>> {
        let mut keep: BTreeSet<String> = apart.clone();
        for value in values.values() {
            for token in self.rpn(value).tokens() {
                if self.is_setvar(token) {
                    if let Some(v) = self.var_of(token).variable() {
                        keep.insert(v.to_string());
                    }
                }
            }
        }
        let mut moving: Vec<Symbol> = Vec::new();
        for t in terms {
            for v in self.letters_bound(t) {
                if keep.contains(v.as_str())
                    && !values.contains_key(&v)
                    && !moving.contains(&v)
                {
                    moving.push(v);
                }
            }
        }
        let mut seen: Vec<&Term> = terms.iter().collect();
        seen.extend(values.values());
        let mut put = self.unheld_for(moving, &seen)?;
        put.extend(values.iter().map(|(k, v)| (*k, v.clone())));
        Some(terms.iter().map(|t| t.substitute(&put)).collect())
    }

    /// Every token the scopes of the open frames spell.
    pub(super) fn frames_spell(&self) -> BTreeSet<String> {
        self.frames
            .iter()
            .flat_map(|f| {
                f.scope
                    .tokens()
                    .iter()
                    .map(|t| t.to_string())
                    .collect::<Vec<_>>()
            })
            .collect()
    }

    /// `binding` with a letter nothing in the proof holds, for each set
    /// variable the lemma keeps apart from its scope and the claim did not
    /// fix: always, and not only where the frames spell the lemma's own, so
    /// that which letter a line happened to bind decides nothing
    /// (`METAMATH.md`, "Where a step is proved").
    pub(super) fn letters_unheld(&self, sig: &Signature, binding: Binding) -> Binding {
        let kinds: IndexMap<&str, &str> = sig
            .floats
            .iter()
            .map(|f| (f.variable.as_str(), f.typecode.as_str()))
            .collect();
        let mut apart: BTreeSet<Symbol> = BTreeSet::new();
        for (a, b) in &sig.disjoint {
            for (one, other) in [(a, b), (b, a)] {
                if kinds.get(one.as_str()) != Some(&"setvar") {
                    continue;
                }
                // Kept apart from a class the claim leaves open, which the
                // scope may spell; or from another letter the claim has
                // fixed, which a cited line may bind as well: a lemma about a
                // product may keep its x from the product's k, and a line
                // saying "for all r ∈ S" would hand x the r the product fixed
                // as k.
                let from_class = !binding.contains_key(other)
                    && !matches!(kinds.get(other.as_str()), None | Some(&"setvar"));
                let from_fixed = kinds.get(other.as_str()) == Some(&"setvar")
                    && binding.contains_key(other);
                // Or from a class the claim has fixed as one that binds a
                // letter inside it: ffnfv's x kept apart from F, F the map
                // sending x ∈ ℝ to F(x), is not the map's x.
                let from_binding_class =
                    !matches!(kinds.get(other.as_str()), None | Some(&"setvar"))
                        && binding.get(other).is_some_and(|v| self.binds_a_letter(v));
                if from_class || from_fixed || from_binding_class {
                    apart.insert(*one);
                }
            }
        }
        let mut out = binding;
        let open: Vec<Symbol> =
            apart.into_iter().filter(|v| !out.contains_key(v)).collect();
        let moved = {
            let frames: Vec<Term> =
                self.frames.iter().map(|f| self.to_term(&f.scope)).collect();
            let mut terms: Vec<&Term> = frames.iter().collect();
            terms.extend(out.values());
            self.unheld_for(open, &terms)
        };
        if let Some(moved) = moved {
            out.extend(moved);
        }
        out
    }

    /// The claim proved with its bound letters moved off what the frames
    /// spell, and spelt back; `why` where it binds none of those.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn over_other_letters(
        &mut self,
        label: &str,
        goal: &Term,
        scope: &Rpn,
        facts: &Facts,
        step: Option<&Step>,
        crossing: bool,
        seed: Option<&Binding>,
        why: Decline,
    ) -> Checked<Route<Proof>> {
        let held = self.names_held();
        let spelt = self.frames_spell();
        let mut letters: BTreeSet<Symbol> = BTreeSet::new();
        let mut rest = vec![goal.clone()];
        while let Some(node) = rest.pop() {
            if let Some(letter) = node.variable_symbol() {
                let said = self.rpn(&node);
                let said = said.alone().unwrap_or_default();
                if self.typecode(said) == "setvar"
                    && !held.contains(said)
                    && spelt.contains(said)
                {
                    letters.insert(letter);
                }
                continue;
            }
            rest.extend(node.children().iter().cloned());
        }
        if letters.is_empty() {
            return Ok(Declined(why));
        }
        let frames: Vec<Term> =
            self.frames.iter().map(|f| self.to_term(&f.scope)).collect();
        let mut terms: Vec<&Term> = vec![goal];
        terms.extend(frames.iter());
        let Some(moved) = self.unheld_for(letters, &terms) else {
            return Ok(Declined(why));
        };
        let other = goal.substitute(&moved);
        // What the citation fixed of the claim is fixed of it over the new
        // letters too: a set-builder's letter the seed names moves with it.
        let seed: Option<Binding> =
            seed.map(|s| s.iter().map(|(k, v)| (*k, v.substitute(&moved))).collect());
        let proof = take!(self.apply_lemma(
            label,
            &other,
            scope,
            facts,
            step,
            crossing,
            seed.as_ref()
        )?);
        // The two differ in their bound letters alone, so a defined name in
        // them stays a name: written out, g(y) would be its map applied to
        // y, which asks that y is in the map's domain.
        let defined: BTreeSet<String> = self.defined_by.values().cloned().collect();
        let kept = mem::replace(&mut self.kept_named, defined);
        let back = self.respelt(&proof, &self.rpn(&other), &self.rpn(goal), scope);
        self.kept_named = kept;
        Ok(match back? {
            Some(p) => Built(p),
            None => Declined(why),
        })
    }

    /// A lemma that binds two letters apart, where the claim binds one: the
    /// sum on the right is renamed to a letter nothing holds, the lemma
    /// proves that, and `cbvsumv` says the two sums are one.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn letters_apart(
        &mut self,
        label: &str,
        goal: &Term,
        scope: &Rpn,
        facts: &Facts,
        step: Option<&Step>,
        crossing: bool,
        seed: Option<&Binding>,
    ) -> Checked<Route<Proof>> {
        if goal.label() != Some("wceq") || goal.children()[1].label() != Some("csu") {
            return Ok(Route::no(format!(
                "{label} binds two letters apart where the claim binds one, and the claim is not an equation with a sum on its right"
            )));
        }
        let (left, right) = (goal.children()[0].clone(), goal.children()[1].clone());
        let (limits, summand, index) = (
            right.children()[0].clone(),
            right.children()[1].clone(),
            right.children()[2].clone(),
        );
        let Some(index_letter) = index.variable().map(Symbol::of) else {
            return Ok(Route::no(format!(
                "{label} binds two letters apart where the claim binds one, and the sum's index is no letter"
            )));
        };
        let Some(letter) = self.unheld(&[goal]) else {
            return Ok(Route::no("no letter left to rename a sum with"));
        };
        let mut put = Binding::new();
        put.insert(index_letter, letter.clone());
        let moved = summand.substitute(&put);
        let renamed =
            Term::apply("csu", vec![limits.clone(), moved.clone(), letter.clone()]);
        let first = take!(self.apply_lemma(
            label,
            &Term::apply("wceq", vec![left.clone(), renamed.clone()]),
            scope,
            facts,
            step,
            crossing,
            seed
        )?);
        let tie = Term::apply(
            "wi",
            vec![
                Term::apply(
                    "wceq",
                    vec![
                        Term::apply("cv", vec![letter.clone()]),
                        Term::apply("cv", vec![index.clone()]),
                    ],
                ),
                Term::apply("wceq", vec![moved.clone(), summand.clone()]),
            ],
        );
        let tie = take!(self.prove_essential(&tie, scope, facts)?);
        let same_sum = self.b.ap(
            "cbvsumv",
            &binds! {"j" => self.rpn(&letter), "k" => self.rpn(&index), "A" => self.rpn(&limits),
            "B" => self.rpn(&moved), "C" => self.rpn(&summand)},
            &[&tie],
        );
        let (was, now) = (self.rpn(&renamed), self.rpn(&right));
        let carried = pf!(self.b; t!(was, now, "wceq"), scope, same_sum, "a1i");
        Ok(Built(self.b.ap(
            "eqtrd",
            &binds! {"ph" => scope, "A" => self.rpn(&left), "B" => &was, "C" => &now},
            &[&first, &carried],
        )))
    }

    // --- one lemma ------------------------------------------------------

    /// A lemma's existential taken apart, and the claim's put back: the
    /// lemma's existential is proved, weakened where it says exactly one,
    /// eliminated, and the claim introduced at the variables it gave up.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn through_existential(
        &mut self,
        label: &str,
        reads: &Term,
        goal: &Term,
        scope: &Rpn,
        facts: &Facts,
        step: Option<&Step>,
        seed: Option<&Binding>,
    ) -> Checked<Route<Proof>> {
        if goal.label() != Some("wrex")
            || !matches!(reads.label(), Some("wrex") | Some("wreu"))
        {
            return Ok(Route::no(format!(
                "{label} and the claim are not both \"there is\""
            )));
        }
        let own = self.bound_in(reads);
        let unfixed = match seed {
            None => true,
            Some(seed) => reads
                .names()
                .iter()
                .any(|n| !seed.contains_key(n) && !own.iter().any(|b| **b == **n)),
        };
        if unfixed {
            return Ok(Route::no(format!("nothing fixes the variables of {label}")));
        }
        let seed = seed.unwrap();
        let mut ground = reads.substitute(seed);
        // The lemma's binders become names in the open, so they must be
        // variables nothing else holds, and the claim's own binders are
        // among what is held.
        let taken = self.bound_in(goal);
        let mut swap = Binding::new();
        for name in self.bound_in(&ground) {
            let mut fresh = self.spare_var()?;
            while taken.contains(&self.sig(&fresh).statement[1]) {
                fresh = self.spare_var()?;
            }
            swap.insert(name, self.var_of(&fresh));
        }
        ground = ground.substitute(&swap);
        let mut strong = take!(self.apply_lemma(
            label,
            &ground,
            scope,
            facts,
            step,
            false,
            Some(seed)
        )?);
        if ground.label() == Some("wreu") {
            let weaker = Term::apply("wrex", ground.children().to_vec());
            let kids: Vec<Rpn> =
                ground.children().iter().map(|c| self.rpn(c)).collect();
            let law = self.b.ap(
                "reurex",
                &binds! {"ph" => &kids[0], "x" => &kids[1], "A" => &kids[2]},
                &[],
            );
            strong = pf!(self.b; scope, self.rpn(&ground), self.rpn(&weaker), strong, law, "syl");
            ground = weaker;
        }
        let mut layers: Vec<ExistsLayer> = Vec::new();
        let mut rest = ground.clone();
        while rest.label() == Some("wrex") {
            let kids = rest.children().to_vec();
            layers.push(ExistsLayer {
                letter: self.rpn(&kids[1]),
                domain: self.rpn(&kids[2]),
            });
            rest = kids[0].clone();
        }
        let body = self.rpn(&rest);
        let memberships: Vec<Rpn> = layers
            .iter()
            .map(|l| t!(l.letter, "cv", l.domain, "wcel"))
            .collect();
        let mut member =
            Rpn::joined(&memberships.iter().map(Rpn::tokens).collect::<Vec<_>>());
        if layers.len() > 1 {
            member = t!(member, "wa");
        }
        let made = self.frames_kept(|me| {
            let (outer, held) = me.widen(scope, facts, &member, None);
            let (inner, lifted) = me.widen(&outer, &held, &body, None);
            me.introduced(goal, &inner, &lifted)
                .map(|r| r.map(|p| (outer, p)))
        })?;
        let (outer, made) = take!(made);
        let want = self.rpn(goal);
        let discharge = if layers.len() == 1 {
            "rexlimdva"
        } else {
            "rexlimdvva"
        };
        let mut pushed: Vec<Rpn> = layers.iter().map(|l| l.letter.clone()).collect();
        pushed.extend(layers.iter().map(|l| l.domain.clone()));
        let lifted = pf!(self.b; outer, body, want, made, "ex");
        let mut all: Vec<crate::metamath::spell::Part> = vec![
            metamath::part(scope),
            metamath::part(&body),
            metamath::part(&want),
        ];
        all.extend(pushed.iter().map(|p| metamath::part(p)));
        all.push(metamath::part(&lifted));
        all.push(metamath::part(discharge));
        let eliminated = self.b.proof(&all);
        Ok(Built(
            pf!(self.b; scope, self.rpn(&ground), want, strong, eliminated, "mpd"),
        ))
    }
}
