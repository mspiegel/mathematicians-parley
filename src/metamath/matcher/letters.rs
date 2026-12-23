//! Two terms that differ in the letters they bind alone, shown one.

use super::*;

/// A term with every letter it binds moved to a letter of its own
/// (`Elaborator::letters_fresh`), and the closed proof that the two are one:
/// None where it binds nothing and stays as it was.
struct Moved {
    to: Term,
    proof: Option<Proof>,
}

/// A closed claim and its proof, given a lemma for the hypothesis that
/// asks it (`Elaborator::lemma_between`).
struct Shown {
    claim: Rpn,
    proof: Proof,
}

/// Whether a binder the renaming walks (`rules::walked`) stands anywhere in
/// `term`.
fn binds_any(term: &Term) -> bool {
    if term.variable().is_some() {
        return false;
    }
    term.label() == Some(MAP_OF_TWO)
        || term.label().and_then(rules::walked).is_some()
        || term.children().iter().any(binds_any)
}

/// The label of a map of two arguments, which binds two letters where every
/// binder the renaming walks by its table (`rules::walked`) binds one.
const MAP_OF_TWO: &str = "cmpo";

/// How many binders the renaming walks (`rules::walked`) stand one inside
/// another in `term`, at the most, a map of two arguments counted as two.
fn binders_deep(term: &Term) -> usize {
    if term.variable().is_some() {
        return 0;
    }
    let here = match term.label() {
        Some(MAP_OF_TWO) => 2,
        label => usize::from(label.and_then(rules::walked).is_some()),
    };
    here + term.children().iter().map(binders_deep).max().unwrap_or(0)
}

/// Whether a binder the table has and the renaming does not walk, an
/// integral, stands anywhere in `term`.
fn binds_unwalked(term: &Term) -> bool {
    if term.variable().is_some() {
        return false;
    }
    let here = term.label().is_some_and(|l| {
        l != MAP_OF_TWO && rules::binder(l).is_some() && rules::walked(l).is_none()
    });
    here || term.children().iter().any(binds_unwalked)
}

/// The closed lemma carrying a change in part `place` of a term built by
/// `label` to the whole, where one does.
fn lift_lemma(label: &str, place: usize) -> Option<&'static str> {
    let in_table = |table: &[(&'static str, usize, &'static str)]| {
        table
            .iter()
            .find(|(l, p, _)| *l == label && *p == place)
            .map(|(_, _, lemma)| *lemma)
    };
    rules::renamed(label, place)
        .or_else(|| in_table(rules::PREDICATE_LIFT))
        .or_else(|| class_lift(label, place))
        .or_else(|| in_table(rules::IF_LIFT))
}

impl<'a> Elaborator<'a> {
    /// A closed proof that `one` and `other`, which differ in the letters
    /// they bind alone, are one: every letter moved where the renaming walks
    /// each binder in them (`letters_renamed`), and otherwise the letters
    /// that differ, by the lemma of the binder each stands at (`renaming`,
    /// `class_alpha`).
    pub(in crate::metamath) fn rebound_proof(
        &mut self,
        one: &Term,
        other: &Term,
    ) -> Checked<Route<Proof>> {
        if !binds_unwalked(one) {
            return self.letters_renamed(one, other);
        }
        let made = match self.is_wff(one) {
            true => self.renamed_apart(one, other)?,
            false => self.class_alpha(one, other)?,
        };
        Ok(match made {
            Some(proof) => Built(proof),
            None => Route::no("no lemma renames the letters the two bind"),
        })
    }

    /// A closed proof that `one` and `other` are one class, or one claim,
    /// where they differ in the letters they bind alone, at any depth: a
    /// map whose domain is a set-builder and whose rule is a description
    /// over "for all" and "there is" spelt over other letters throughout.
    ///
    /// Each is moved to the same letters, which neither spells, binder by
    /// binder from the innermost out, each to the letter of its depth
    /// (`letters_fresh`), so the two come to one term exactly where they
    /// differ in their bound letters alone; the two moves are then joined.
    /// A binder's letter is renamed only once nothing inside it binds the
    /// letter it goes to or comes from, which is what set.mm's renaming
    /// lemmas keep apart.
    pub fn letters_renamed(
        &mut self,
        one: &Term,
        other: &Term,
    ) -> Checked<Route<Proof>> {
        let mut fresh: Vec<Term> = Vec::new();
        for _ in 0..binders_deep(one) {
            let mut seen: Vec<&Term> = vec![one, other];
            seen.extend(fresh.iter());
            let Some(letter) = self.unheld(&seen) else {
                return Ok(Route::no(
                    "no letters left to rename a term's bound letters to",
                ));
            };
            fresh.push(letter);
        }
        let around = BTreeSet::new();
        let ours = take!(self.letters_fresh(one, Some(other), &around, &fresh)?);
        let theirs = take!(self.letters_fresh(other, Some(one), &around, &fresh)?);
        let middle = self.rpn(&ours.to);
        if middle != self.rpn(&theirs.to) {
            return Ok(Route::no(
                "two terms that differ in more than the letters they bind",
            ));
        }
        let (a, b) = (self.rpn(one), self.rpn(other));
        let wff = self.is_wff(one);
        let proof = match (ours.proof, theirs.proof) {
            (None, None) => self.reflexive(&a, wff),
            (Some(p), None) => p,
            (None, Some(q)) => match wff {
                true => pf!(self.b; b, a, q, "bicomi"),
                false => pf!(self.b; b, a, q, "eqcomi"),
            },
            (Some(p), Some(q)) => match wff {
                true => self.b.ap(
                    "bitr4i",
                    &binds! {"ph" => &a, "ps" => &middle, "ch" => &b},
                    &[&p, &q],
                ),
                false => self.b.ap(
                    "eqtr4i",
                    &binds! {"A" => &a, "B" => &middle, "C" => &b},
                    &[&p, &q],
                ),
            },
        };
        Ok(Built(proof))
    }

    /// A closed proof that two classes built by one binder over one letter
    /// are one, where their bodies and the sets their letter runs over differ
    /// in the letters they bind inside alone: each part that differs is
    /// carried by the binder's own lemma for it (`rules::Walked`), a class
    /// part by `class_alpha` and a claim by `renaming`. The renaming lemmas
    /// hold their two letters apart, so one letter over both is not theirs.
    /// {c ∈ ℝ : ∀x ∈ ℝ, φ(x)} is so {c ∈ ℝ : ∀o ∈ ℝ, φ(o)}.
    pub(super) fn parts_renamed_under_one_letter(
        &mut self,
        one: &Term,
        other: &Term,
    ) -> Checked<Route<Proof>> {
        let Some(b) = one.label().and_then(rules::walked) else {
            return Ok(Route::no("a class built by no binder the table has"));
        };
        let mut here = one.clone();
        let mut proof: Option<Proof> = None;
        for place in parts_before_letter(b) {
            let (x, y) = (&here.children()[place], &other.children()[place]);
            if self.rpn(x) == self.rpn(y) {
                continue;
            }
            let wff = self.is_wff(x);
            let inner = match wff {
                true => self.renaming(x, y)?,
                false => self.class_alpha(x, y)?,
            };
            let Some(inner) = inner else {
                return Ok(Route::no(format!(
                    "part {place} of a {} differs in more than its bound letters",
                    b.label
                )));
            };
            let lemma = match place == b.body {
                true => Some(b.body_lemma),
                false => b.domain_lemma,
            };
            let Some(lemma) = lemma else {
                return Ok(Route::no(format!(
                    "no lemma carries a renamed part {place} of a {}",
                    b.label
                )));
            };
            let mut kids = here.children().to_vec();
            kids[place] = y.clone();
            let there = here.with_children(kids);
            let shown = Shown {
                claim: self.sameness(&self.rpn(x), &self.rpn(y), wff),
                proof: inner,
            };
            let step = take!(self.lemma_between(lemma, &here, &there, &[shown])?);
            proof = Some(self.moves_joined(one, &here, &there, proof, step));
            here = there;
        }
        match proof {
            Some(p) => Ok(Built(p)),
            None => Ok(Route::no("two classes that are one term")),
        }
    }

    /// `term` with every letter a binder in it binds moved to the one of
    /// `fresh` for how many binders stand one inside another below it, the
    /// binders inside a binder first and its own letter last, each move
    /// closed. Two binders neither inside the other may take one letter;
    /// one inside another stands lower, and takes another.
    ///
    /// `twin` is the part of the other term standing where `term` stands,
    /// and `around` the letters the binders above it bind in either term. A
    /// part the twin has as it stands, holding none of those letters, stays
    /// as it is in both: no renaming above it reaches into it, and the
    /// letters it goes to are ones nothing holds. A recursion's function
    /// at a sum's index, frecs(T, D, G), is so left whole.
    fn letters_fresh(
        &mut self,
        term: &Term,
        twin: Option<&Term>,
        around: &BTreeSet<Symbol>,
        fresh: &[Term],
    ) -> Checked<Route<Moved>> {
        let shared = twin.is_some_and(|t| self.rpn(t) == self.rpn(term))
            && term.names().is_disjoint(around);
        if shared || !binds_any(term) {
            return Ok(Built(Moved {
                to: term.clone(),
                proof: None,
            }));
        }
        let Some(label) = term.label().map(str::to_string) else {
            return Ok(Route::no("a binder in a term with no head"));
        };
        if label == MAP_OF_TWO {
            return self.map_of_two_fresh(term, twin, around, fresh);
        }
        let binder = rules::walked(&label);
        let twin = twin.filter(|t| {
            t.label() == term.label() && t.children().len() == term.children().len()
        });
        let mut inside = around.clone();
        if let Some(b) = binder {
            for t in [Some(term), twin].into_iter().flatten() {
                inside.extend(t.children()[b.letter].variable_symbol());
            }
        }
        let mut here = term.clone();
        let mut proof: Option<Proof> = None;
        let places: Vec<usize> = match binder {
            Some(b) => parts_before_letter(b),
            None => (0..term.children().len()).collect(),
        };
        for place in places {
            let part = take!(self.letters_fresh(
                &here.children()[place],
                twin.map(|t| &t.children()[place]),
                &inside,
                fresh
            )?);
            let Some(moved) = part.proof else {
                continue;
            };
            let lemma = match binder {
                Some(b) if place == b.body => Some(b.body_lemma),
                Some(b) => b.domain_lemma,
                None => lift_lemma(&label, place),
            };
            let Some(lemma) = lemma else {
                return Ok(Route::no(format!(
                    "no lemma carries a renamed part {place} of a {label}"
                )));
            };
            let mut kids = here.children().to_vec();
            let was = self.rpn(&kids[place]);
            let wff = self.is_wff(&kids[place]);
            kids[place] = part.to.clone();
            let there = here.with_children(kids);
            let shown = Shown {
                claim: self.sameness(&was, &self.rpn(&part.to), wff),
                proof: moved,
            };
            let step = take!(self.lemma_between(lemma, &here, &there, &[shown])?);
            proof = Some(self.moves_joined(term, &here, &there, proof, step));
            here = there;
        }
        let Some(b) = binder else {
            return Ok(Built(Moved { to: here, proof }));
        };
        let Some(letter) = here.children()[b.letter].variable_symbol() else {
            return Ok(Route::no(format!("a {label} binding no letter")));
        };
        let Some(to) = fresh.get(binders_deep(term) - 1).cloned() else {
            return Ok(Route::no(
                "too few letters to rename a term's bound letters to",
            ));
        };
        let mut put = Binding::new();
        put.insert(letter, to.clone());
        let mut kids = here.children().to_vec();
        kids[b.body] = kids[b.body].substitute(&put);
        kids[b.letter] = to;
        let there = here.with_children(kids);
        let step = take!(self.lemma_between(b.letter_lemma, &here, &there, &[])?);
        let proof = self.moves_joined(term, &here, &there, proof, step);
        Ok(Built(Moved {
            to: there,
            proof: Some(proof),
        }))
    }

    /// `letters_fresh` of a map of two arguments, ( x e. A , y e. B |-> C ),
    /// the step of a function given by recursion: what its rule binds is
    /// moved first and carried up through the map (`mpoeq3ia`), and then its
    /// two letters (`map_of_two_renamed`), to the two of `fresh` above those
    /// the rule's go to. Declined where a letter is bound in A or B.
    fn map_of_two_fresh(
        &mut self,
        term: &Term,
        twin: Option<&Term>,
        around: &BTreeSet<Symbol>,
        fresh: &[Term],
    ) -> Checked<Route<Moved>> {
        let [x, y, first, second, rule] = term.children() else {
            return Ok(Route::no("a map of two arguments of other than five parts"));
        };
        if binds_any(first) || binds_any(second) {
            return Ok(Route::no(
                "no lemma carries a renamed domain of a map of two",
            ));
        }
        let twin = twin.filter(|t| {
            t.label() == term.label() && t.children().len() == term.children().len()
        });
        let mut inside = around.clone();
        for t in [Some(term), twin].into_iter().flatten() {
            inside.extend(t.children()[..2].iter().filter_map(Term::variable_symbol));
        }
        let twin_rule = twin.map(|t| &t.children()[4]);
        let moved = take!(self.letters_fresh(rule, twin_rule, &inside, fresh)?);
        let mut kids = term.children().to_vec();
        kids[4] = moved.to.clone();
        let here = term.with_children(kids.clone());
        let mut proof = None;
        if let Some(shown) = moved.proof {
            let given = Shown {
                claim: self.sameness(&self.rpn(rule), &self.rpn(&moved.to), false),
                proof: shown,
            };
            proof = Some(take!(self.lemma_between(
                "mpoeq3ia",
                term,
                &here,
                &[given]
            )?));
        }
        let deep = binders_deep(term);
        let (Some(to_x), Some(to_y)) = (fresh.get(deep - 1), fresh.get(deep - 2))
        else {
            return Ok(Route::no(
                "too few letters to rename a term's bound letters to",
            ));
        };
        let mut put = Binding::new();
        for (from, to) in [(x, to_x), (y, to_y)] {
            let Some(letter) = from.variable_symbol() else {
                return Ok(Route::no("a map of two arguments binding no letter"));
            };
            put.insert(letter, to.clone());
        }
        kids[0] = to_x.clone();
        kids[1] = to_y.clone();
        kids[4] = moved.to.substitute(&put);
        let there = here.with_children(kids);
        let Some(step) = self.map_of_two_renamed(&here, &there)? else {
            return Ok(Route::no("the two letters of a map do not rename"));
        };
        let proof = self.moves_joined(term, &here, &there, proof, step);
        Ok(Built(Moved {
            to: there,
            proof: Some(proof),
        }))
    }

    /// The closed `lemma`, stating `one` against `other`, its hypotheses
    /// taken from `given` (under the antecedent a hypothesis may add, by
    /// `a1i`), or shown where they say a thing is itself or tie two bodies
    /// at x = y (`prove_essential`). Declined where its variables kept
    /// apart are not.
    fn lemma_between(
        &mut self,
        lemma: &str,
        one: &Term,
        other: &Term,
        given: &[Shown],
    ) -> Checked<Route<Proof>> {
        let says = self.statement(lemma);
        let variables = names_of(&says);
        let Some(binding) = fit(&says.children()[0], one, &Binding::new(), &variables)
            .and_then(|b| fit(&says.children()[1], other, &b, &variables))
        else {
            return Ok(Route::no(format!("{lemma} does not state the renaming")));
        };
        let sig = self.sig(lemma).clone();
        let apart = sig.disjoint.iter().all(|(a, b)| {
            let (Some(x), Some(y)) = (binding.get(a), binding.get(b)) else {
                return true;
            };
            let theirs = y.names();
            x.names().iter().all(|n| !theirs.contains(n))
        });
        if !apart {
            return Ok(Route::no(format!(
                "{lemma} keeps apart letters the renaming does not"
            )));
        }
        let mut shown = Vec::new();
        for essential in &sig.essentials {
            let asked = self.essential(essential).substitute(&binding);
            let claim = self.rpn(&asked);
            if let Some(g) = given.iter().find(|g| g.claim == claim) {
                shown.push(g.proof.clone());
                continue;
            }
            let under = asked.label() == Some("wi")
                && given
                    .iter()
                    .any(|g| g.claim == self.rpn(&asked.children()[1]));
            if under {
                let inside = self.rpn(&asked.children()[1]);
                let first = self.rpn(&asked.children()[0]);
                let g = given.iter().find(|g| g.claim == inside).unwrap();
                shown.push(pf!(self.b; inside, first, g.proof.clone(), "a1i"));
                continue;
            }
            let kids = asked.children();
            let itself = matches!(asked.label(), Some("wceq") | Some("wb"))
                && self.rpn(&kids[0]) == self.rpn(&kids[1]);
            if itself {
                let same = self.rpn(&kids[0]);
                shown.push(self.reflexive(&same, asked.label() == Some("wb")));
                continue;
            }
            shown.push(take!(self.prove_essential(
                &asked,
                &Rpn::default(),
                &Facts::new()
            )?));
        }
        let given: Vec<&Proof> = shown.iter().collect();
        Ok(Built(self.b.ap(lemma, &self.spelt(&binding), &given)))
    }

    /// |- A = A, or |- ( ph <-> ph ).
    fn reflexive(&self, term: &Rpn, wff: bool) -> Proof {
        match wff {
            true => self.b.ap("biid", &binds! {"ph" => term}, &[]),
            false => self.b.ap("eqid", &binds! {"A" => term}, &[]),
        }
    }

    /// The claim that two classes, or two claims, are one.
    fn sameness(&self, one: &Rpn, other: &Rpn, wff: bool) -> Rpn {
        match wff {
            true => t!(one, other, "wb"),
            false => t!(one, other, "wceq"),
        }
    }

    /// `step`, from `was` to `now`, joined to `sofar`, from `start` to
    /// `was`.
    fn moves_joined(
        &self,
        start: &Term,
        was: &Term,
        now: &Term,
        sofar: Option<Proof>,
        step: Proof,
    ) -> Proof {
        let Some(sofar) = sofar else {
            return step;
        };
        let (a, b, c) = (self.rpn(start), self.rpn(was), self.rpn(now));
        match self.is_wff(start) {
            true => self.b.ap(
                "bitri",
                &binds! {"ph" => &a, "ps" => &b, "ch" => &c},
                &[&sofar, &step],
            ),
            false => self.b.ap(
                "eqtri",
                &binds! {"A" => &a, "B" => &b, "C" => &c},
                &[&sofar, &step],
            ),
        }
    }
}

/// The parts of a binder a renaming moves before its letter: its body,
/// then the set its letter runs over.
fn parts_before_letter(b: rules::Walked) -> Vec<usize> {
    let mut places = vec![b.body];
    places.extend(b.domain);
    places
}
