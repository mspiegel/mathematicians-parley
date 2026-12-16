//! Defines, recursion values and indexed values.

use std::{mem, slice};

use crate::citing::Implication;
use crate::formula::page;

use super::*;
use crate::checker::record::{
    AppliedDomain, Applies, DefineSide, DomainSaid, Facing, FirstAt, PassedCondition,
};
use crate::matching::{Meeting, Tree};
use crate::metamath::matcher::Reads;
use crate::metamath::spell::Binds;
use crate::metamath::tables::RecordedLetter;
use crate::notations::{APPLICATION, APPLICATION_TO_SEVERAL, FOR_ALL, MEMBERSHIP};
use crate::rules::System;

/// A defined function's type proved from a line saying its values
/// (`Elaborator::defined_type_from_values`).
pub struct TypedFromValues {
    /// f : D --> E.
    pub typed: Rpn,
    /// ( scope -> f : D --> E ).
    pub proof: Proof,
}

/// What `bound_letters` named for a reading of one domain entry, to be
/// taken back out after it.
#[derive(Default)]
struct LettersAdded {
    /// Letters given a kernel name.
    names: Vec<String>,
    /// Letters let into their binder's set.
    sets: Vec<String>,
}

/// A step citing a define, and the define's label: whose record a value it
/// reads out is met by (`CheckedTheorem::value_meetings`,
/// `PassedCondition::meeting`).
#[derive(Clone, Copy)]
pub(super) struct DefineCited<'c> {
    pub step: &'c Step,
    pub label: &'c str,
}

impl<'a> Elaborator<'a> {
    /// The proof of one link of a chain, from what it cites.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn link_held(
        &mut self,
        step: &Step,
        line: &ChainLine,
        claim: &Term,
        written: &str,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
        falling: bool,
    ) -> Checked<Proof> {
        let cite = line.cite.as_str();
        let link_line = line.line;
        let what = format!("a link of {} claims {written}", step.called());
        // A line giving a reason of its own proves its link as the step it
        // would be, resting on the calculation's requires lines, as a
        // requires line is proved (`as_a_step`).
        if let Some(req) = &line.reason {
            let supplied = self.supplied(Some(step), scope, facts)?;
            let held = match self.as_a_step(step, req, &what, scope, &supplied)? {
                Built(p) => p,
                Declined(d) => {
                    return Err(self.defect(
                        line.line,
                        format!(
                            "{written} does not follow by {cite}: {}",
                            self.say(&d)
                        ),
                    ));
                }
            };
            let node = self.read_one(&req.fact)?;
            let proved = self.term(&node)?;
            let wanted = self.rpn(claim);
            if proved == wanted {
                return Ok(held);
            }
            // A chain going down is built going up (`Chain::upward`), so
            // the reason proves an equation of it the other way round from
            // the link built.
            let said = self.to_term(&proved);
            if said.label() == Some("wceq") {
                let (was, now) =
                    (self.rpn(&said.children()[0]), self.rpn(&said.children()[1]));
                if t!(now, was, "wceq") == wanted {
                    return Ok(pf!(self.b; scope, was, now, held, "eqcomd"));
                }
            }
            return Err(self.unreached(
                line.line,
                format!("the reason of {written} proves a formula other than the link"),
            ));
        }
        // A link of numerals alone may name `arithmetic` rather than a line,
        // and is worked out whole where arithmetic works out everything in
        // it. One holding an operation it does not work out, 2! = (1 + 1)!,
        // is read as a link with letters is, a piece at a time.
        let pieces =
            claim.label() == Some("wceq") && field::decide_closed(claim).is_declined();
        if cite == "arithmetic" && claim.names().is_empty() && !pieces {
            return self.closed_fact(&self.rpn(claim), scope, facts, &what, Some(step));
        }
        // A closed link naming `real arithmetic` is worked out whole; one
        // whose terms have letters changes closed pieces alone, which the
        // checker holds it to, each worked out where it stands.
        if cite == "real arithmetic" {
            if claim.names().is_empty() {
                return self.real_fact(&self.rpn(claim), scope, facts, &what);
            }
            if claim.label() != Some("wceq") {
                return Err(self.unreached(
                    step.line,
                    format!("{written} relates terms with letters in them, which real arithmetic does not"),
                ));
            }
            let leaf = Leaf::RealArithmetic { what };
            return match self.congruence(
                &claim.children()[0],
                &claim.children()[1],
                scope,
                facts,
                Some(step),
                &leaf,
            )? {
                Built(p) => Ok(p),
                Declined(d) => Err(self.defect(
                    step.line,
                    format!(
                        "{written} changes more than closed pieces: {}",
                        self.say(&d)
                    ),
                )),
            };
        }
        // One whose terms have letters in them may too, where only pieces of
        // numerals alone change.
        if cite == "arithmetic" {
            if claim.label() != Some("wceq") {
                return Err(self.unreached(
                    step.line,
                    format!("{written} relates terms with letters in them, which arithmetic does not"),
                ));
            }
            let leaf = Leaf::Arithmetic {
                what,
                step: Box::new(step.clone()),
            };
            return match self.congruence(
                &claim.children()[0],
                &claim.children()[1],
                scope,
                facts,
                Some(step),
                &leaf,
            )? {
                Built(p) => Ok(p),
                Declined(d) => Err(self.defect(
                    step.line,
                    format!("{written} changes more than numerals: {}", self.say(&d)),
                )),
            };
        }
        let line = self
            .line_written(cite, lines)
            .unwrap_or_else(|| panic!("no line {cite} cited"));
        let wanted = self.rpn(claim);
        // A define says what its name is, and a link citing it says what that
        // comes to somewhere: the standard form reads the name as its rule.
        // Which links cite a define is the checker's
        // (`CheckedTheorem::define_links`).
        let cites_define = self.checked.define_links.contains_key(&link_line);
        if cites_define && line.claim != wanted {
            // The record's facing is of the link as the chain is written; a
            // chain going down is built going up (`Chain::upward`).
            let faces = self.checked.define_facings.get(&link_line).map(|f| {
                match (*f, falling) {
                    (f, false) => f,
                    (Facing::Straight, true) => Facing::Turned,
                    (Facing::Turned, true) => Facing::Straight,
                }
            });
            // The record met the link as written; a falling chain built going
            // up has its sides the other way.
            let Some(Some(met)) = self.checked.define_links.get(&link_line).cloned()
            else {
                return Err(self.unreached(
                    step.line,
                    "the checker recorded no meeting of the link's sides",
                ));
            };
            let said_in = if falling { Tree::Second } else { Tree::First };
            return match self
                .define_makes(step, &wanted, faces, &met, said_in, cite, scope, facts)?
            {
                Built(p) => Ok(p),
                Declined(d) => Err(self.defect(
                    step.line,
                    format!("{written} is not what {cite} makes it: {}", self.say(&d)),
                )),
            };
        }
        let proof = self.carried(cite, facts, lines);
        if line.claim == wanted {
            return Ok(proof);
        }
        // A line may say several things, and the link be one of them
        // (`line_says`): the one the checker found it in
        // (`CheckedTheorem::link_places`), matched to what the line says in
        // set.mm up to a renamed bound variable.
        let says = self.line_says(cite, scope, facts, lines)?;
        let Some(at) = self.checked.link_places.get(&link_line).cloned() else {
            return Err(self.defect(
                step.line,
                format!("the checker recorded no place in {cite} for {written}"),
            ));
        };
        let recorded = self.recorded_statement(&at)?;
        let known = Facts::new();
        for (said_as, held) in says.entries() {
            let same = said_as == recorded
                || self
                    .renaming(&self.to_term(&recorded), &self.to_term(&said_as))?
                    .is_some();
            if same {
                self.know(&known, said_as, held);
            }
        }
        if known.entries().is_empty() {
            return Err(self.defect(
                step.line,
                format!(
                    "the checker found {written} in {cite}, which says nothing it read there"
                ),
            ));
        }
        // How the checker met the line's fact with the link
        // (`CheckedTheorem::link_meetings`) says which way to carry it: as it
        // stands; the equation turned round and nothing else; an identity
        // element written that the link leaves out, or the other way about
        // (`SYNTAX.md`), the facing saying whether the claim is turned; or
        // the two met by `same`, as with two sides its notation puts in no
        // order the other way round, c ≡ b (mod n) for a link from b to c.
        // That lemma asks that each side is a number, which the step's
        // requires lines may be what say.
        let met = self.checked.link_meetings.get(&link_line).cloned();
        let faces = self.checked.link_facings.get(&link_line).copied().flatten();
        // The record's facing is of the link as the chain is written; a chain
        // going down is built going up, each link the other way round
        // (`Chain::upward`), so the link built faces the line the other way.
        let turned_round = faces.map(|f| (f == Facing::Turned) != falling);
        // Turned: the equation the link claims is the line's turned round,
        // with nothing else different between the two (`Meeting::
        // turned_only`). A bound letter renamed is a step of its own in
        // Metamath, so here it is something else.
        let turned_only = turned_round == Some(true)
            && met
                .as_ref()
                .is_none_or(|m| (m.as_written() || m.turned_only()) && !m.renamed);
        // Spelt differently, or with an identity element dropped, and no
        // part in another order: the sides are the same once each spelling
        // is read, which `tidied` carries.
        let spelt_only = met.as_ref().is_some_and(|m| {
            (m.respells() || m.drops_identity())
                && !m.permuted
                && !m.renamed
                && m.flips.is_empty()
        });
        if met.is_none() && !turned_only {
            return match known
                .entries()
                .into_iter()
                .find(|(said, _)| *said == wanted)
            {
                Some((_, held)) => Ok(held),
                None => Err(self.defect(
                    step.line,
                    format!("{cite} says {written} as written, and no line does"),
                )),
            };
        }
        if turned_only {
            for (said_as, held) in known.entries() {
                let said = self.to_term(&said_as);
                if said.label() == Some("wceq") {
                    let (was, now) =
                        (self.rpn(&said.children()[0]), self.rpn(&said.children()[1]));
                    if t!(now, was, "wceq") == wanted {
                        return Ok(pf!(self.b; scope, was, now, held, "eqcomd"));
                    }
                }
            }
        } else if spelt_only {
            let turned = self
                .turned_claim(&wanted)
                .filter(|_| turned_round == Some(true));
            for (said_as, held) in known.entries() {
                match &turned {
                    None => {
                        if let Some(p) =
                            self.tidied(&held, &said_as, &wanted, scope, facts)?
                        {
                            return Ok(p);
                        }
                    }
                    Some((turned, _)) => {
                        if let Some(p) =
                            self.tidied(&held, &said_as, turned, scope, facts)?
                        {
                            if let Some(back) = self.turned_proof(scope, turned, p) {
                                return Ok(back.proof);
                            }
                        }
                    }
                }
            }
        } else if let Some(met) = &met {
            // Parts in another order or letters renamed: carried as the
            // record met the line (the first tree) with the link.
            let offered = facts.with(&self.supplied(Some(step), scope, facts)?);
            for (said_as, held) in known.entries() {
                if let Some(p) = self.met_carried(
                    &said_as,
                    held,
                    &wanted,
                    met,
                    Tree::First,
                    scope,
                    &offered,
                )? {
                    return Ok(p);
                }
            }
        }
        Err(self.defect(step.line, format!("{cite} does not say {written}")))
    }

    /// An equation a define the step cites makes, `wanted`, as a link
    /// citing the define reads it (`SYNTAX.md`, a step may cite a define):
    /// the define's own equation, either way round and over another bound
    /// letter, as a define of a count read its index before the step's lines
    /// took theirs; or two sides that meet with the define read out where the
    /// checker read it out, `met`, of which `wanted`'s left side is the tree
    /// `said_in`. `faces` is which way `wanted` faces the define's own
    /// equation, as the checker recorded it, and `label` is the define.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn define_makes(
        &mut self,
        step: &Step,
        wanted: &Rpn,
        faces: Option<Facing>,
        met: &Meeting,
        said_in: Tree,
        label: &str,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let supplied = self.supplied(Some(step), scope, facts)?;
        let known = self.with_cited(Some(step), scope, &supplied, None)?;
        // Where the claim faces an equation the define says of a name
        // (`CheckedTheorem::define_facings`), the equation the elaborator
        // holds for it, the facts resting on the define alone, may spell a
        // bound letter another way than the page, which `held` carries
        // across; the claim is otherwise the two sides read by
        // `same`.
        let own = known.filtered(|_, p| {
            !p.origin.is_empty() && p.origin.iter().all(|o| o == label)
        });
        if let Some(facing) = faces {
            let target = match facing {
                Facing::Straight => None,
                Facing::Turned => self.turned_claim(wanted).map(|(turned, _)| turned),
            };
            match &target {
                None => {
                    if let Some(p) = self.held(&own, wanted, scope)? {
                        return Ok(Built(p));
                    }
                }
                Some(turned) => {
                    if let Some(p) = self.held(&own, turned, scope)? {
                        if let Some(back) = self.turned_proof(scope, turned, p) {
                            return Ok(Built(back.proof));
                        }
                    }
                }
            }
        }
        // The two sides meet with the define read out where the checker read
        // it out (`CheckedTheorem::define_links`).
        let claim = self.to_term(wanted);
        let offered = facts.with(&known);
        self.written_out_read(
            &claim.children()[0],
            &claim.children()[1],
            Reads::Met {
                met,
                said_in,
                spelt: &[],
            },
            scope,
            &offered,
        )
    }

    /// ( scope -> at ∈ domain ) as the checker recorded the reason being
    /// built finds it (`CheckedTheorem::domains_read`): by the one
    /// membership rule's derivation, carried to the domain where it is a
    /// wider system (`DomainSaid::Shown`), or by the line it names, of the
    /// entries for what `applies` names, the function applied. None where
    /// it recorded no such entry for `at`.
    fn read_domain(
        &mut self,
        at: &Rpn,
        domain: &Rpn,
        applies: &Applies,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Option<Proof>> {
        let mut entries = self
            .reason_line
            .and_then(|l| self.checked.domains_read.get(&l))
            .cloned()
            .unwrap_or_default();
        // A step citing a define by recursion takes its step rule at an
        // index, which the record places as one more application
        // (`CheckedTheorem::recursion_steps`).
        let stepped = self
            .reason_line
            .and_then(|l| self.checked.recursion_steps.get(&l))
            .map(|r| r.indices.clone())
            .unwrap_or_default();
        entries.extend(stepped);
        // At the last step, the conclusion's applications too, which the
        // step carried to the statement as set.mm writes it reads
        // (`CheckedTheorem::conclusion_domains`).
        if let Some(conclusion) = &self.checked.conclusion_domains {
            if self.reason_line == Some(conclusion.line) {
                entries.extend(conclusion.entries.iter().cloned());
            }
        }
        // What the reason may rest on, as the search is offered it.
        let held = &self.in_hand(held);
        // Only the entries for the function applied: an argument two
        // functions take, 1 of q(1) and of F(2·1 − 1), has an entry for
        // each. Of these, an entry whose argument is a binder's letter
        // speaks of the setvar the build binds there, which the binder's
        // set it records tells apart from another binder's.
        for entry in entries.into_iter().filter(|e| e.applies == *applies) {
            // A letter a binder gives, the claim's member or a sum's index,
            // is whatever setvar the build binds there, renamed or not: it
            // is the one held in the binder's set.
            if let Some(proof) =
                self.bound_in_domain(&entry, at, domain, scope, held)?
            {
                return Ok(Some(proof));
            }
            // A letter a binder gives that has no kernel name here stands for
            // whatever setvar the build bound there, renamed or not: the one
            // `at` holds where the argument holds the letter (`bound_letters`).
            let Some(added) = self.bound_letters(&entry, at)? else {
                continue;
            };
            let proof = self.entry_proof(&entry, at, domain, scope, held);
            for n in &added.names {
                self.names.shift_remove(n);
            }
            for n in &added.sets {
                self.sets.shift_remove(n);
            }
            if let Some(p) = proof? {
                return Ok(Some(p));
            }
        }
        Ok(None)
    }

    /// The names of the sequences the define `label` gives, where it is a
    /// define by recursion: a value read by it, as `recursion_value` writes
    /// it, spells them as set.mm's sequence term where the checker keeps the
    /// names (`Reads::Met`'s `spelt`). None for another define.
    fn sequences_spelt(&self, label: &str) -> Vec<String> {
        self.recursion_maps
            .get(label)
            .map(|maps| maps.keys().cloned().collect())
            .unwrap_or_default()
    }

    /// The label of the define whose function `term` applies at its head,
    /// f of f(x) or of f(x, y); None where it applies no define's function.
    fn define_at_head(&self, term: &Node) -> Option<String> {
        if !matches!(term.notation(), APPLICATION | APPLICATION_TO_SEVERAL) {
            return None;
        }
        let function = term.children().first().filter(|f| f.is_name())?;
        let named = self.names.get(function.text().as_str())?;
        let var = self.setvar_named(&self.to_term(named))?;
        self.defined_by.get(&var).cloned()
    }

    /// Each letter of `entry`'s argument the scope has no kernel name for,
    /// named for the setvar `at` holds in its place, the argument fitted to
    /// `at` with those letters open, and let into the set its binder runs
    /// over where the record names one (`AppliedDomain::binders`): what was
    /// named and let, which the caller takes back out. None where the
    /// argument does not fit `at` so, or no letter is left to hold a place
    /// with. The fit is a match of the argument onto `at`, each open letter
    /// standing in the argument, so where it fits it fits one way: the
    /// setvar it finds is the build's own, which the record cannot name.
    fn bound_letters(
        &mut self,
        entry: &AppliedDomain,
        at: &Rpn,
    ) -> Checked<Option<LettersAdded>> {
        let arg = &entry.arg;
        let unnamed: Vec<String> = arg
            .names()
            .iter()
            .filter(|n| !self.names.contains_key(n.as_str()))
            .map(|n| n.to_string())
            .collect();
        if unnamed.is_empty() {
            return Ok(Some(LettersAdded::default()));
        }
        let ground = self.to_term(at);
        let mut places: Vec<Term> = Vec::new();
        for _ in &unnamed {
            let mut seen: Vec<&Term> = vec![&ground];
            seen.extend(places.iter());
            let Some(place) = self.unheld(&seen) else {
                return Ok(None);
            };
            places.push(place);
        }
        let pattern = self.term_at_places(arg, &unnamed, &places)?;
        let open: BTreeSet<Symbol> =
            places.iter().filter_map(Term::variable_symbol).collect();
        let Some(binding) = fit(&pattern, &ground, &Binding::new(), &open) else {
            return Ok(None);
        };
        let mut added = LettersAdded::default();
        for (letter, place) in unnamed.iter().zip(&places) {
            let Some(found) = place.variable_symbol().and_then(|v| binding.get(&v))
            else {
                continue;
            };
            let found = t!(self.rpn(found), "cv");
            self.names.insert(letter.clone(), found);
            added.names.push(letter.clone());
        }
        for b in &entry.binders {
            let ours =
                added.names.contains(&b.letter) && !self.sets.contains_key(&b.letter);
            let named = b
                .set
                .names()
                .iter()
                .all(|n| self.names.contains_key(n.as_str()));
            if ours && named {
                let set = self.term(&b.set)?;
                self.let_into(b.letter.clone(), set)?;
                added.sets.push(b.letter.clone());
            }
        }
        Ok(Some(added))
    }

    /// ( scope -> at ∈ domain ) where `entry` places a letter a binder gives
    /// (`DomainSaid::Member`, `DomainSaid::SumRange`), or a sequence's index
    /// under its limit, which runs over ℕ (`DomainSaid::LimitIndex`), and
    /// `at` is a setvar the scope holds in the binder's set, as the walk
    /// under the binder lays it down: carried from that set into the domain
    /// (`member_within`). None for any other entry or argument.
    fn bound_in_domain(
        &mut self,
        entry: &AppliedDomain,
        at: &Rpn,
        domain: &Rpn,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Option<Proof>> {
        let letter = self.to_term(at);
        let is_setvar = letter.label() == Some("cv")
            && letter
                .children()
                .first()
                .is_some_and(|v| v.variable().is_some());
        if !is_setvar {
            return Ok(None);
        }
        let set = match &entry.said {
            DomainSaid::Member { set } => set,
            DomainSaid::SumRange { range } => range,
            DomainSaid::LimitIndex => {
                let naturals = t!(System::N.label());
                return self.held_in_domain(at, &naturals, domain, scope, held);
            }
            _ => return Ok(None),
        };
        let Some(set) = self.binder_set_held(set, at, held)? else {
            return Ok(None);
        };
        self.held_in_domain(at, &set, domain, scope, held)
    }

    /// `set`, which a binder of the page's runs over, as the scope writes it.
    /// A letter of it with no kernel name here, the n of {1, …, n} where an
    /// outer "for all" binds n, is the setvar the build bound there: the one
    /// `at ∈ {1, …, _}` holds in its place, as the walk under the binder laid
    /// it down. None where such a letter has no membership to be read from,
    /// the induction letter of a sum in a line cited from outside, whose set
    /// no binder here runs over.
    fn binder_set_held(
        &mut self,
        set: &Node,
        at: &Rpn,
        held: &Facts,
    ) -> Checked<Option<Rpn>> {
        let unnamed: Vec<String> = set
            .names()
            .iter()
            .filter(|n| !self.names.contains_key(n.as_str()))
            .map(|n| n.to_string())
            .collect();
        if unnamed.is_empty() {
            return Ok(Some(self.term(set)?));
        }
        for said in held.keys() {
            let said = self.to_term(&said);
            let (Some("wcel"), [member, within]) = (said.label(), said.children())
            else {
                continue;
            };
            if self.rpn(member) != *at {
                continue;
            }
            let mut places: Vec<Term> = Vec::new();
            for _ in &unnamed {
                let mut seen: Vec<&Term> = vec![within];
                seen.extend(places.iter());
                let Some(place) = self.unheld(&seen) else {
                    return Ok(None);
                };
                places.push(place);
            }
            let pattern = self.term_at_places(set, &unnamed, &places)?;
            let open: BTreeSet<Symbol> =
                places.iter().filter_map(Term::variable_symbol).collect();
            if fit(&pattern, within, &Binding::new(), &open).is_some() {
                return Ok(Some(self.rpn(within)));
            }
        }
        Ok(None)
    }

    /// `node` as the scope writes it, each of `letters`, which the scope has
    /// no kernel name for, written as the setvar in its place in `places`.
    fn term_at_places(
        &mut self,
        node: &Node,
        letters: &[String],
        places: &[Term],
    ) -> Checked<Term> {
        for (letter, place) in letters.iter().zip(places) {
            self.names.insert(letter.clone(), t!(self.rpn(place), "cv"));
        }
        let written = self.term(node);
        for letter in letters {
            self.names.shift_remove(letter);
        }
        Ok(self.to_term(&written?))
    }

    /// ( scope -> at ∈ domain ) from `at ∈ set` held, as a binder lays it
    /// down, carried from `set` into the domain (`member_within`). None
    /// where it is not held.
    fn held_in_domain(
        &mut self,
        at: &Rpn,
        set: &Rpn,
        domain: &Rpn,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Option<Proof>> {
        let set = set.clone();
        let member = match self.held(held, &t!(at, &set, "wcel"), scope)? {
            Some(member) => Some(member),
            None => self.held_from_upper(at, &set, scope, held)?,
        };
        let Some(member) = member else {
            return Ok(None);
        };
        if set == *domain {
            return Ok(Some(member));
        }
        Ok(self
            .member_within(at, &set, domain, member, scope, held)?
            .built())
    }

    /// ( scope -> at ∈ set ) for ℕ or ℕ₀ where a series holds its letter in
    /// the integers from its start, `at e. ( ZZ>= ` 1 )`, carried by the
    /// lemma saying the two are one set (`rules::UPPER_INTEGERS`,
    /// `eleqtrrdi`). None for another set, or where that is not held.
    fn held_from_upper(
        &mut self,
        at: &Rpn,
        set: &Rpn,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Option<Proof>> {
        let Some(upper) = rules::UPPER_INTEGERS
            .iter()
            .find(|u| set.alone() == Some(u.system))
        else {
            return Ok(None);
        };
        let from = t!(upper.start, "cuz", "cfv");
        let Some(member) = self.held(held, &t!(at, &from, "wcel"), scope)? else {
            return Ok(None);
        };
        let same = self.b.ap(upper.lemma, &binds! {}, &[]);
        Ok(Some(self.b.ap(
            "eleqtrrdi",
            &binds! {"ph" => scope, "A" => at, "B" => &from, "C" => set},
            &[&member, &same],
        )))
    }

    /// ( scope -> at ∈ domain ) by one entry of `domains_read`, where its
    /// argument is `at`; None otherwise.
    fn entry_proof(
        &mut self,
        entry: &AppliedDomain,
        at: &Rpn,
        domain: &Rpn,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Option<Proof>> {
        let page = self.term(&entry.arg)?;
        if page != *at {
            // The argument as a reading through the defines asks it: with
            // the build's names written out, and with the defines in it read
            // out where the reason reads them. Proved as the page writes it
            // and carried across those defines (`written_out_carried`).
            let page_term = self.to_term(&page);
            let named = self.names_out(&page_term);
            let read = self.read_out(&page_term);
            if self.rpn(&named) != *at && self.rpn(&read) != *at {
                return Ok(None);
            }
            let Some(proof) = self.entry_proof(entry, &page, domain, scope, held)?
            else {
                return Ok(None);
            };
            return self.written_out_carried(
                &t!(&page, domain, "wcel"),
                proof,
                &t!(at, domain, "wcel"),
                scope,
                held,
            );
        }
        let wanted = t!(at, domain, "wcel");
        match &entry.said {
            DomainSaid::Shown { system, shown } => {
                let Some(member) =
                    self.derived_membership_as(None, at, *system, shown, scope, held)?
                else {
                    return Ok(None);
                };
                let Some(label) = domain.alone().map(String::from) else {
                    return Ok(None);
                };
                Ok(self
                    .carried_within(at, system.label(), &t!(label), member, scope)?
                    .built())
            }
            DomainSaid::Line { at, meeting } => {
                self.placed_proof(at, meeting.as_ref(), &wanted, held, scope, held)
            }
            // The line says the argument is in the domain with points taken
            // out, x ∈ V ∖ {v(0)}, and a member of B ∖ C is one of B
            // (`eldifi`).
            DomainSaid::TakenFrom(place) => {
                let said = self.term(&place.written)?;
                let Some(line) =
                    self.placed_proof(place, None, &said, held, scope, held)?
                else {
                    return Ok(None);
                };
                let member = self.to_term(&said);
                let ([_, without], Some("wcel")) = (member.children(), member.label())
                else {
                    return Ok(None);
                };
                let ([whole, taken], Some("cdif")) =
                    (without.children(), without.label())
                else {
                    return Ok(None);
                };
                let (whole, taken) = (self.rpn(whole), self.rpn(taken));
                if whole != *domain {
                    return Ok(None);
                }
                let law = self.b.ap(
                    "eldifi",
                    &binds! {"A" => at, "B" => &whole, "C" => &taken},
                    &[],
                );
                Ok(Some(pf!(self.b; scope, said, wanted, line, law, "syl")))
            }
            // The letter's introduction says it once, kept as the scope
            // there holds it (`introduced_held`); a range's letter in the
            // system the range puts it in, as the line implies it
            // (`placed_proof`); where it says a system inside the domain,
            // n ∈ ℕ of a define on ℕ₀, carried up to it from the letter's
            // system as the record has it.
            DomainSaid::Introduced(place) => {
                if !entry.arg.is_name() {
                    return Ok(None);
                }
                let letter = entry.arg.text().to_string();
                match place.implied {
                    None => {
                        return self.introduced_held(at, &letter, domain, scope, held)
                    }
                    Some(Implication::RangeSystem { .. }) => {
                        return self
                            .placed_proof(place, None, &wanted, held, scope, held)
                    }
                    Some(_) => {}
                }
                let Some(RecordedLetter::Number(system)) =
                    self.recorded_letter(&letter)
                else {
                    return Ok(None);
                };
                let set = t!(system.label());
                Ok(self
                    .letter_within(at, &letter, &set, domain, scope, held)?
                    .built())
            }
            // The claim's member, which the scope under its binder holds.
            // A binder's letter, which `bound_in_domain` takes.
            DomainSaid::Member { .. } | DomainSaid::SumRange { .. } => Ok(None),
            DomainSaid::LimitIndex => Ok(None),
            // The membership rule's derivation of the argument with its
            // define written out, carried back across the define to the
            // argument as the page writes it, and up to the domain.
            DomainSaid::ShownReadOut {
                system,
                shown,
                read,
                stated,
            } => {
                // Each line the derivation names, proved from where the
                // record says the step supplies it, and held for it.
                let Some(step) = self.step_now.and_then(|i| self.thm.steps.get(i))
                else {
                    return Ok(None);
                };
                let step = step.clone();
                let given = held.copy();
                for line in stated {
                    let fact = self.term(&line.fact)?;
                    if let Some(p) =
                        self.supplied_proof(&step, &line.by, None, &fact, scope, held)?
                    {
                        self.know(&given, fact, p);
                    }
                }
                // The argument written out, by the membership rule's
                // derivation the record gives, over those lines.
                let read = self.term(read)?;
                let Some(member) = self.derived_membership_as(
                    None, &read, *system, shown, scope, &given,
                )?
                else {
                    return Ok(None);
                };
                // The define read is the one the argument applies at its
                // head, which the derivation's argument has written out.
                let Some(define) = self.define_at_head(&entry.arg) else {
                    return Ok(None);
                };
                let label = system.label();
                let (read_in, at_in) =
                    (t!(&read, label, "wcel"), t!(at, label, "wcel"));
                let Built(alike) = self.written_out_read(
                    &self.to_term(&read_in),
                    &self.to_term(&at_in),
                    Reads::Cited { labels: &[define] },
                    scope,
                    held,
                )?
                else {
                    return Ok(None);
                };
                let member = pf!(self.b; scope, read_in, at_in, member, alike, "mpbid");
                let Some(domain) = domain.alone().map(String::from) else {
                    return Ok(None);
                };
                Ok(self
                    .carried_within(at, label, &t!(domain), member, scope)?
                    .built())
            }
            // As the step supplies a cited item's hypothesis.
            DomainSaid::Supplied(by) => {
                let Some(step) = self.step_now.and_then(|i| self.thm.steps.get(i))
                else {
                    return Ok(None);
                };
                let step = step.clone();
                self.supplied_proof(&step, by, None, &wanted, scope, held)
            }
        }
    }

    /// ( where -> at ∈ domain ) for the argument of a function a define lets
    /// on the domain, or of a map, in the reason being elaborated, as the
    /// checker recorded what puts it there (`read_domain`); a decline where
    /// the record has no entry for it, which nothing searches for.
    /// `function` is the function applied, as the term writes it.
    pub(crate) fn domain_membership(
        &mut self,
        at: &Rpn,
        domain: &Rpn,
        function: &Rpn,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<Proof>> {
        let wanted = t!(at, domain, "wcel");
        // How the checker found the argument in the domain at the reason
        // being built (`CheckedTheorem::domains_read`).
        let applies = self.applies_of(function);
        if let Some(proof) = self.read_domain(at, domain, &applies, scope, held)? {
            return Ok(Built(proof));
        }
        // An argument holding a letter a "for all" around the read binds
        // asks nothing of the page, which says the line of every member, so
        // the checker records nothing for it. The scope the read is made
        // under holds the binder's own membership, k ∈ ℕ under "for all
        // k ∈ ℕ", and a term built from it is in a number system by its
        // parts, n + 1 ∈ ℕ₀ under "for all n ∈ ℕ₀".
        if let Some(proof) = self.held(held, &wanted, scope)? {
            return Ok(Built(proof));
        }
        if domain.alone().and_then(System::of_label).is_some() {
            if let Built(proof) = self.part(at, domain, scope, held)? {
                return Ok(Built(proof));
            }
        }
        // No entry here: a hypothesis whose argument only a step's line puts
        // in the domain is read with the name at that step, not before.
        Ok(self.no("the record places no {} here", &[&wanted]))
    }

    /// A step citing a define: the name, applied or not, is its value, and
    /// where that is a rule by cases the lines the step cites say which case.
    pub(super) fn by_define(
        &mut self,
        step: &Step,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let whole = self.to_term(term);
        if whole.label() == Some("wfn") {
            let supplied = self.supplied(Some(step), scope, facts)?;
            let held = self.with_cited(Some(step), scope, &supplied, None)?;
            return self.define_on(&whole, scope, &held);
        }
        if whole.label() != Some("wceq") {
            return Err(self.unreached(
                step.line,
                format!(
                    "{} is cited for a claim that is no equation",
                    step.just
                        .defined
                        .clone()
                        .unwrap_or_else(|| "None".to_string())
                ),
            ));
        }
        let (a, b) = (whole.children()[0].clone(), whole.children()[1].clone());
        // A define standing inside a side, as ∫(0 to 1) p(t) dt holds p, is
        // read where it stands, as a calculation's link citing it is.
        let Some(side) = self.checked.define_sides.get(&step.just.line).copied() else {
            return Err(self.unreached(
                step.line,
                "the checker recorded no side of the equation that names the define",
            ));
        };
        let Some(label) = step.just.defined.clone() else {
            return Err(self.unreached(step.line, "a step by a define names no define"));
        };
        if side == DefineSide::Inside {
            let faces = self.checked.define_facings.get(&step.just.line).copied();
            let Some(Some(met)) =
                self.checked.define_links.get(&step.just.line).cloned()
            else {
                return Err(self.unreached(
                    step.line,
                    "the checker recorded no meeting of the claim's sides",
                ));
            };
            return self.define_makes(
                step,
                term,
                faces,
                &met,
                Tree::First,
                &label,
                scope,
                facts,
            );
        }
        let supplied = self.supplied(Some(step), scope, facts)?;
        let held = self.with_cited(Some(step), scope, &supplied, None)?;
        let turned = side == DefineSide::Right;
        self.equation_by_define(step, &label, &a, &b, turned, scope, &held)
    }

    /// ( scope -> a = b ) where one side is a defined name, applied or not,
    /// and the other its value, as the define says it: the left side is the
    /// name, or the right where `turned`, as the checker recorded
    /// (`CheckedTheorem::define_sides`); a decline where the side's value is
    /// not the other. `label` is the define the step cites.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn equation_by_define(
        &mut self,
        step: &Step,
        label: &str,
        a: &Term,
        b: &Term,
        turned: bool,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<Proof>> {
        let (one, other) = if turned { (b, a) } else { (a, b) };
        let passed: Vec<PassedCondition> = self
            .checked
            .define_cases
            .get(&step.just.line)
            .map(|taken| taken.passed.clone())
            .unwrap_or_default();
        let cited = DefineCited { step, label };
        let (value, mut proof) =
            take!(self.define_value(Some(cited), one, &passed, scope, held)?);
        if self.rpn(&value) != self.rpn(other) {
            // The value meets the other side with the step's defines read out
            // where the checker read them out (`CheckedTheorem::value_meetings`).
            let Some(met) = self.checked.value_meetings.get(&step.just.line).cloned()
            else {
                return Err(self.unreached(
                    step.line,
                    "the checker recorded no meeting of the define's value",
                ));
            };
            let spelt = self.sequences_spelt(label);
            let reads = Reads::Met {
                met: &met,
                said_in: Tree::First,
                spelt: &spelt,
            };
            let alike =
                take!(self.written_out_read(&value, other, reads, scope, held)?);
            proof = self.b.ap(
                "eqtrd",
                &binds! {"ph" => scope, "A" => self.rpn(one), "B" => self.rpn(&value), "C" => self.rpn(other)},
                &[&proof, &alike],
            );
        }
        if !turned {
            return Ok(Built(proof));
        }
        Ok(Built(self.b.ap(
            "eqcomd",
            &binds! {"ph" => scope, "A" => self.rpn(one), "B" => self.rpn(other)},
            &[&proof],
        )))
    }

    /// ( scope -> f : D --> E ) for a function a define gives, from a line
    /// saying its values, `for all k ∈ D, f(k) ∈ E` (`values`, proved by
    /// `values_proof`): the define makes f a function on D (`define_on`), and
    /// the two are its type (`ffnfv`). A cited item asking the type takes
    /// it where the checker recorded the values line supplying it
    /// (`SuppliedBy::DefinedValues`). Declined where the line is no such
    /// "for all", or f no function a define gives on D.
    pub fn defined_type_from_values(
        &mut self,
        values: &Node,
        values_proof: &Proof,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<TypedFromValues>> {
        let (FOR_ALL, [letter, domain, body]) = (values.notation(), values.children())
        else {
            return Ok(Route::no("a values line that is no \"for all\""));
        };
        let (MEMBERSHIP, [applied, codomain]) = (body.notation(), body.children())
        else {
            return Ok(Route::no("a values line saying no membership"));
        };
        let (APPLICATION, [function, at]) = (applied.notation(), applied.children())
        else {
            return Ok(Route::no("a values line saying no function's values"));
        };
        if !function.is_name() || !at.spelt_alike(letter) {
            return Ok(Route::no("a values line at no letter of its own"));
        }
        let made = |pattern: &str, parts: Vec<Node>| {
            page::made_as(self.g, pattern, parts)
                .expect("the database declares a function's type and domain")
        };
        let on_node = made(
            "_ is a function on _",
            vec![function.clone(), domain.clone()],
        );
        let type_node = made(
            "_ : _ → _",
            vec![function.clone(), domain.clone(), codomain.clone()],
        );
        let on = self.term(&on_node)?;
        // The step cites the define beside the values line
        // (`check_defined_types`), so its equation is in hand.
        let on_proof = take!(self.define_on(&self.to_term(&on), scope, held)?);
        let said = self.term(values)?;
        let typed = self.term(&type_node)?;
        // The bound letter as the "for all" binds it, a set variable.
        let every = self.to_term(&said);
        let (Some("wral"), [_, x, _]) = (every.label(), every.children()) else {
            return Ok(Route::no("a values line Metamath writes as no \"for all\""));
        };
        let x = self.rpn(x);
        let (f, d, e) = (
            self.term(function)?,
            self.term(domain)?,
            self.term(codomain)?,
        );
        let both = t!(on, said, "wa");
        let joined = pf!(self.b; scope, on, said, on_proof, values_proof, "jca");
        let unfolded = self.b.ap(
            "ffnfv",
            &binds! {"F" => &f, "A" => &d, "B" => &e, "x" => &x},
            &[],
        );
        let proof = self.b.ap(
            "sylibr",
            &binds! {"ph" => scope, "ps" => &both, "ch" => &typed},
            &[&joined, &unfolded],
        );
        Ok(Built(TypedFromValues { typed, proof }))
    }

    /// ( scope -> t Fn A ) for a function a define gives on A: the map is a
    /// function on its domain where each value its rule gives is a set
    /// (`mptfng`), and the define's equation carries that to its name
    /// (`fneq1d`), for a step citing the define and for a `requires` line
    /// resting on it. `METAMATH.md`, "A defined function is a map".
    pub fn define_on(
        &mut self,
        whole: &Term,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<Proof>> {
        let name = whole.children()[0].clone();
        let (map, is_map) = take!(self.define_value(None, &name, &[], scope, held)?);
        if map.label() != Some("cmpt") || map.children().len() != 3 {
            return Ok(Route::no(
                "what is claimed a function is no function a define gives",
            ));
        }
        let (letter, over, rule) = (
            self.rpn(&map.children()[0]),
            self.rpn(&map.children()[1]),
            self.rpn(&map.children()[2]),
        );
        let every = t!(t!(rule, "cvv", "wcel"), letter, over, "wral");
        let sets = take!(self.settle(&self.to_term(&every), scope, held, 3)?);
        let map_rpn = self.rpn(&map);
        let on = self.b.ap(
            "mptfng",
            &binds! {"F" => &map_rpn, "x" => &letter, "A" => &over, "B" => &rule},
            &[&self.b.ap("eqid", &binds! {"A" => &map_rpn}, &[])],
        );
        let map_on = t!(map_rpn, over, "wfn");
        let mapped = self.b.ap(
            "sylib",
            &binds! {"ph" => scope, "ps" => &every, "ch" => &map_on},
            &[&sets, &on],
        );
        let name_rpn = self.rpn(&name);
        let carried = self.b.ap(
            "fneq1d",
            &binds! {"ph" => scope, "F" => &name_rpn, "G" => &map_rpn, "A" => &over},
            &[&is_map],
        );
        let on_over = t!(name_rpn, over, "wfn");
        let named = self.b.ap(
            "mpbird",
            &binds! {"ph" => scope, "ps" => &on_over, "ch" => &map_on},
            &[&mapped, &carried],
        );
        // A domain the claim names by a define is the set the define's body
        // holds written out, and the two are one in standard form.
        let claimed = self.rpn(whole);
        if claimed == on_over {
            return Ok(Built(named));
        }
        let alike = take!(self.written_out_alike(
            &self.to_term(&on_over),
            whole,
            scope,
            held
        )?);
        Ok(Built(
            pf!(self.b; scope, on_over, claimed, named, alike, "mpbid"),
        ))
    }

    /// ( scope -> asked ), a define's condition or its denial, from the line
    /// the checker recorded as saying so (`PassedCondition::said_by`), carried
    /// to the condition as the define writes it by set.mm's written-out forms
    /// (`written_out_alike`): `0 ≠ r` for the define's ¬ r = 0. A decline
    /// where the line is not in hand or does not say it.
    fn condition_said(
        &mut self,
        cited: DefineCited<'_>,
        at: &FirstAt,
        met: Option<&Meeting>,
        asked: &Term,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<Proof>> {
        let DefineCited { step, label } = cited;
        let wanted = self.rpn(asked);
        let by = SuppliedBy::Line(at.clone());
        if let Some(p) = self.supplied_proof(step, &by, None, &wanted, scope, held)? {
            return Ok(Built(p));
        }
        let said = self.recorded_statement(at)?;
        let Some(proof) = self.supplied_proof(step, &by, None, &said, scope, held)?
        else {
            return Ok(Route::no("the line the checker recorded is not in hand"));
        };
        let Some(met) = met else {
            return Err(self.unreached(
                step.line,
                "the checker recorded no meeting of the line with the condition",
            ));
        };
        // Turned where the checker met the line turned, `0 = b(k)` for the
        // condition `b(k) = 0`.
        let turned =
            self.turned_as_met(&said, proof, slice::from_ref(met), scope, held)?;
        let Some(ProvedClaim { claim: said, proof }) = turned else {
            return Ok(Route::no(
                "the line is not turned where the checker met it turned",
            ));
        };
        // The condition as the define the step cites writes it, the step's
        // defines read out where the checker read them out
        // (`PassedCondition::meeting`).
        let spelt = self.sequences_spelt(label);
        let reads = Reads::Met {
            met,
            said_in: Tree::First,
            spelt: &spelt,
        };
        let across = take!(self.written_out_read(
            &self.to_term(&said),
            asked,
            reads,
            scope,
            held
        )?);
        Ok(Built(
            pf!(self.b; scope, said, wanted, proof, across, "mpbid"),
        ))
    }

    /// (value, ( scope -> one = value )) where `one` is a defined name or a
    /// defined function applied, read once and taken into the case the
    /// checker recorded (`CheckedTheorem::define_cases`): `passed` says of
    /// each condition passed, in order, whether it holds or fails, and the
    /// line that says so. A decline where a case is reached that the record
    /// names no condition for.
    pub(super) fn define_value(
        &mut self,
        cited: Option<DefineCited<'_>>,
        one: &Term,
        passed: &[PassedCondition],
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<(Term, Proof)>> {
        let letters = self.letters_bound(one);
        let kept = mem::replace(&mut self.binding, letters);
        let head = self.standard_step(one);
        self.binding = kept;
        let Some((how, value)) = head.filter(|(h, _)| {
            matches!(
                h,
                super::super::matcher::How::Defined
                    | super::super::matcher::How::Applied
            )
        }) else {
            return Ok(Route::no(NAMES_NO_DEFINE));
        };
        let proof = take!(self.standard_proof(one, &how, &value, scope, held)?);
        let (mut value, mut proof) =
            take!(self.recursion_value(one, &value, proof, scope, held)?);
        // Each case in turn: the condition held takes its value, the
        // condition refuted goes on to the rest.
        let mut passed = passed.iter();
        while value.label() == Some("cif") && value.children().len() == 3 {
            let (condition, first, rest) = (
                value.children()[0].clone(),
                value.children()[1].clone(),
                value.children()[2].clone(),
            );
            let Some(condition_passed) = passed.next() else {
                return Ok(Route::no("the checker recorded no case for the step"));
            };
            let holding = condition_passed.holds;
            let cond = self.rpn(&condition);
            let parts =
                binds! {"ph" => &cond, "A" => self.rpn(&first), "B" => self.rpn(&rest)};
            let asked = match holding {
                true => condition.clone(),
                false => self.to_term(&t!(cond, "wn")),
            };
            let settled = match (&condition_passed.said_by, cited) {
                (Some(at), Some(cited)) => self.condition_said(
                    cited,
                    at,
                    condition_passed.meeting.as_ref(),
                    &asked,
                    scope,
                    held,
                )?,
                _ => self.settle(&asked, scope, held, 3)?,
            };
            let (taken, lemma, why) = match settled {
                Built(h) if holding => (first, "iftrue", h),
                Built(f) => (rest, "iffalse", f),
                Declined(_) => {
                    return Ok(Route::no("no line the step cites says which case"));
                }
            };
            let said = t!(self.rpn(&value), self.rpn(&taken), "wceq");
            let asked = if lemma == "iftrue" {
                cond.clone()
            } else {
                t!(cond, "wn")
            };
            let law = self.b.ap(lemma, &parts, &[]);
            let stepped = pf!(self.b; scope, asked, said, why, law, "syl");
            proof = self.b.ap(
                "eqtrd",
                &binds! {"ph" => scope, "A" => self.rpn(one), "B" => self.rpn(&value), "C" => self.rpn(&taken)},
                &[&proof, &stepped],
            );
            value = taken;
        }
        Ok(Built((value, proof)))
    }

    /// (value, ( scope -> one = value )) taken one step further where `value`
    /// is a sequence's part of a recursion's value at 0 or at J + 1: at 0 the
    /// part of the start (`algr0`), at J + 1 the part of the step applied to
    /// the value at J (`algrp1`). Any other value is as it was.
    pub(super) fn recursion_value(
        &mut self,
        one: &Term,
        value: &Term,
        proof: Proof,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<(Term, Proof)>> {
        let mut path = Vec::new();
        let mut core = value.clone();
        while core.label() == Some("cfv")
            && matches!(core.children()[1].label(), Some("c1st") | Some("c2nd"))
        {
            path.push(core.children()[1].label().unwrap().to_string());
            core = core.children()[0].clone();
        }
        if core.label() != Some("cfv")
            || !self.recursions.contains_key(&self.rpn(&core.children()[1]))
        {
            return Ok(Built((value.clone(), proof)));
        }
        let (at, made) = (core.children()[0].clone(), core.children()[1].clone());
        // At 1 the value is the step's at 0, 1 being 0 + 1 with its 0
        // dropped (`SYNTAX.md`, "An identity element goes without saying"),
        // as the checker reads F(1) by the rule at k + 1: the value is
        // restated at 0 + 1, carried across by `tidied`, and read there.
        if self.rpn(&at).alone() == Some("c1") {
            let padded_at = self.to_term(&t!("cc0", "c1", "caddc", "co"));
            let mut padded = t!(self.rpn(&padded_at), self.rpn(&made), "cfv");
            for part in path.iter().rev() {
                padded = t!(padded, part, "cfv");
            }
            let padded = self.to_term(&padded);
            let (said, want) = (
                t!(self.rpn(one), self.rpn(value), "wceq"),
                t!(self.rpn(one), self.rpn(&padded), "wceq"),
            );
            let Some(moved) = self.tidied(&proof, &said, &want, scope, held)? else {
                return Ok(Built((value.clone(), proof)));
            };
            return self.recursion_value(one, &padded, moved, scope, held);
        }
        let recursion = self.rpn(&made);
        let super::super::state::Recurrence {
            step,
            start,
            count,
            input,
        } = self.recursions[&recursion].clone();
        let where_ = self.rpn(&at);
        if let Some(input) = &input {
            let Some((state, moved)) = take!(
                self.indexed_value(&at, &recursion, &step, &start, input, scope, held)?
            ) else {
                return Ok(Built((value.clone(), proof)));
            };
            return self.part_of_state(
                one,
                value,
                proof,
                &path,
                state,
                moved,
                &where_,
                &recursion,
                count + 1,
                scope,
                held,
            );
        }
        let common = binds! {"ph" => scope, "A" => &start, "R" => &recursion, "S" => "cvv", "F" => &step, "M" => "cc0", "Z" => "cn0"};
        let start_set = take!(self.settle(
            &self.to_term(&t!(start, "cvv", "wcel")),
            scope,
            held,
            3
        )?);
        let asked = [
            self.step("nn0uz"),
            pf!(self.b; recursion, "eqid"),
            self.b.ap("0zd", &binds! {"ph" => scope}, &[]),
            start_set,
        ];
        let (state, moved);
        if where_.alone() == Some("cc0") {
            state = start.clone();
            moved = self
                .b
                .ap("algr0", &common, &asked.iter().collect::<Vec<_>>());
        } else if at.label() == Some("co")
            && at.children()[1].label() == Some("c1")
            && at.children()[2].label() == Some("caddc")
        {
            let before = self.rpn(&at.children()[0]);
            let index_in = take!(self.settle(
                &self.to_term(&t!(before, "cn0", "wcel")),
                scope,
                held,
                3
            )?);
            let map = self.to_term(&step);
            let (var, rule) = (map.children()[0].clone(), map.children()[2].clone());
            let x = self.rpn(&var);
            let a_set = take!(self.a_set_under(&x, &rule));
            let r = self.rpn(&rule);
            let into = self.b.ap(
                "fmpti",
                &binds! {"x" => &x, "A" => "cvv", "B" => "cvv", "C" => &r, "F" => &step},
                &[&pf!(self.b; step, "eqid"), &a_set],
            );
            let maps = pf!(self.b; t!("cvv", "cvv", step, "wf"), scope, into, "a1i");
            let prior = t!(before, recursion, "cfv");
            let mut with_k = common.clone();
            with_k.insert("K".to_string(), before.clone());
            let mut all: Vec<&Proof> = asked.iter().collect();
            all.push(&maps);
            let rp1 = self.b.ap("algrp1", &with_k, &all);
            let stepped = self.b.ap(
                "mpdan",
                &binds! {"ph" => scope, "ps" => t!(before, "cn0", "wcel"),
                "ch" => t!(t!(where_, recursion, "cfv"), t!(prior, step, "cfv"), "wceq")},
                &[&index_in, &rp1],
            );
            state = self.rpn(&self.restated(&rule, &t!(x, "cv"), &prior));
            // The step is taken at its value over a letter of its own.
            let y = self.spare_var()?;
            let fresh = self.rpn(&self.restated(&rule, &t!(x, "cv"), &t!(y, "cv")));
            let tie = self.to_term(&t!(
                t!(x, "cv", y, "cv", "wceq"),
                t!(r, fresh, "wceq"),
                "wi"
            ));
            let renaming =
                take!(self.prove_essential(&tie, &Rpn::default(), &Facts::new())?);
            let respelt = self.b.ap(
                "cbvmptv",
                &binds! {"x" => &x, "y" => &y, "A" => "cvv", "B" => &r, "C" => &fresh},
                &[&renaming],
            );
            let tie = self.to_term(&t!(
                t!(y, "cv", prior, "wceq"),
                t!(fresh, state, "wceq"),
                "wi"
            ));
            let instance =
                take!(self.prove_essential(&tie, &Rpn::default(), &Facts::new())?);
            let state_set = take!(self.settle(
                &self.to_term(&t!(state, "cvv", "wcel")),
                scope,
                held,
                3
            )?);
            let fvex =
                self.b
                    .ap("fvex", &binds! {"A" => &before, "F" => &recursion}, &[]);
            let prior_set = pf!(self.b; t!(prior, "cvv", "wcel"), scope, fvex, "a1i");
            let applied = self.b.ap(
                "fvmptd3",
                &binds! {"ph" => scope, "x" => &y, "A" => &prior, "B" => &fresh, "C" => &state, "D" => "cvv", "F" => &step, "V" => "cvv"},
                &[&respelt, &instance, &prior_set, &state_set],
            );
            moved = self.b.ap(
                "eqtrd",
                &binds! {"ph" => scope, "A" => t!(where_, recursion, "cfv"), "B" => t!(prior, step, "cfv"), "C" => &state},
                &[&stepped, &applied],
            );
        } else {
            return Ok(Built((value.clone(), proof)));
        }
        self.part_of_state(
            one, value, proof, &path, state, moved, &where_, &recursion, count, scope,
            held,
        )
    }

    /// (state, ( scope -> R(at) = state )) for a recursion whose rules name
    /// the index (`recursion_terms`), the state being ⟨at, the values⟩;
    /// None where `at` is neither 0 nor J + 1.
    ///
    /// At 0, `seq1` says R(0) is G(0), which is ⟨0, start⟩. At J + 1,
    /// `seqp1d` says R(J + 1) is F(R(J), G(J + 1)), and `ovmpog` takes F at
    /// the two over letters of its own (`cbvmpov`), since R(J) holds F and
    /// with it F's letters. What F gives names the index as 1st(G(J + 1)),
    /// and k as that less one, which `op1stg` and `pncand` make J + 1 and J.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn indexed_value(
        &mut self,
        at: &Term,
        recursion: &Rpn,
        step: &Rpn,
        start: &Rpn,
        input: &Rpn,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<Option<(Rpn, Proof)>>> {
        let where_ = self.rpn(at);
        let at_zero = where_.alone() == Some("cc0");
        let at_next = at.label() == Some("co")
            && at.children()[1].label() == Some("c1")
            && at.children()[2].label() == Some("caddc");
        if !at_zero && !at_next {
            return Ok(Built(None));
        }
        let index_in = if at_zero {
            pf!(self.b; t!("cc0", "cn0", "wcel"), scope, "0nn0", "a1i")
        } else {
            take!(self.settle(
                &self.to_term(&t!(where_, "cn0", "wcel")),
                scope,
                held,
                3
            )?)
        };
        // G at the index: ⟨index, start⟩ (`fvmptd3`).
        let g = self.to_term(input);
        let letter = self.rpn(&g.children()[0]);
        let body = self.rpn(&g.children()[2]);
        let given = t!(where_, start, "cop");
        let tie = self.to_term(&t!(
            t!(letter, "cv", where_, "wceq"),
            t!(body, given, "wceq"),
            "wi"
        ));
        let instance =
            take!(self.prove_essential(&tie, &Rpn::default(), &Facts::new())?);
        let given_set = pf!(self.b; t!(given, "cvv", "wcel"), scope,
            self.b.ap("opex", &binds! {"A" => &where_, "B" => start}, &[]), "a1i");
        let given_is = self.b.ap(
            "fvmptd3",
            &binds! {"ph" => scope, "x" => &letter, "A" => &where_, "B" => &body, "C" => &given, "D" => "cn0", "F" => input, "V" => "cvv"},
            &[&pf!(self.b; input, "eqid"), &instance, &index_in, &given_set],
        );
        let at_r = t!(where_, recursion, "cfv");
        let at_g = t!(where_, input, "cfv");
        if at_zero {
            let law = self.b.ap(
                "seq1",
                &binds! {"M" => "cc0", ".+" => step, "F" => input},
                &[],
            );
            let first = self.b.ap(
                "ax-mp",
                &binds! {"ph" => t!("cc0", "cz", "wcel"), "ps" => t!(at_r, at_g, "wceq")},
                &[&self.step("0z"), &law],
            );
            let first = pf!(self.b; t!(at_r, at_g, "wceq"), scope, first, "a1i");
            let moved = self.b.ap(
                "eqtrd",
                &binds! {"ph" => scope, "A" => &at_r, "B" => &at_g, "C" => &given},
                &[&first, &given_is],
            );
            return Ok(Built(Some((given, moved))));
        }
        let before = self.rpn(&at.children()[0]);
        let before_in = take!(self.settle(
            &self.to_term(&t!(before, "cn0", "wcel")),
            scope,
            held,
            3
        )?);
        let prior = t!(before, recursion, "cfv");
        let applied = t!(prior, given, step, "co");
        let stepped = self.b.ap(
            "seqp1d",
            &binds! {"ph" => scope, "Z" => "cn0", "M" => "cc0", "N" => &before, "K" => &where_,
            ".+" => step, "F" => input, "A" => &prior, "B" => &given},
            &[
                &self.step("nn0uz"),
                &before_in,
                &pf!(self.b; where_, "eqid"),
                &self.b.ap("eqidd", &binds! {"ph" => scope, "A" => &prior}, &[]),
                &given_is,
            ],
        );
        // F taken at R(J) and G(J + 1), over letters R(J) does not hold.
        let map = self.to_term(step);
        let (z, w) = (self.rpn(&map.children()[0]), self.rpn(&map.children()[1]));
        let rule = map.children()[4].clone();
        let (x, y) = (self.spare_var()?, self.spare_var()?);
        let (zc, wc, xc, yc) = (t!(z, "cv"), t!(w, "cv"), t!(x, "cv"), t!(y, "cv"));
        let r = self.rpn(&rule);
        let half = self.rpn(&self.restated(&rule, &zc, &xc));
        let fresh = self.rpn(&self.restated(&self.to_term(&half), &wc, &yc));
        let mut ties = Vec::new();
        for (from, to, was, now) in [(&zc, &xc, &r, &half), (&wc, &yc, &half, &fresh)] {
            let tie =
                self.to_term(&t!(t!(from, to, "wceq"), t!(was, now, "wceq"), "wi"));
            ties.push(take!(self.prove_essential(
                &tie,
                &Rpn::default(),
                &Facts::new()
            )?));
        }
        let respelt = self.b.ap(
            "cbvmpov",
            &binds! {"x" => &z, "y" => &w, "z" => &x, "w" => &y, "A" => "cvv", "B" => "cvv",
            "C" => &r, "E" => &half, "D" => &fresh},
            &[&ties[0], &ties[1]],
        );
        let once = self.rpn(&self.restated(&self.to_term(&fresh), &xc, &prior));
        let taken = self.rpn(&self.restated(&self.to_term(&once), &yc, &given));
        let mut ties = Vec::new();
        for (from, to, was, now) in
            [(&xc, &prior, &fresh, &once), (&yc, &given, &once, &taken)]
        {
            let tie =
                self.to_term(&t!(t!(from, to, "wceq"), t!(was, now, "wceq"), "wi"));
            ties.push(take!(self.prove_essential(
                &tie,
                &Rpn::default(),
                &Facts::new()
            )?));
        }
        let law = self.b.ap(
            "ovmpog",
            &binds! {"x" => &x, "y" => &y, "A" => &prior, "B" => &given, "C" => "cvv", "D" => "cvv",
            "R" => &fresh, "G" => &once, "S" => &taken, "F" => step, "H" => "cvv"},
            &[&ties[0], &ties[1], &respelt],
        );
        let pair = self.to_term(&taken);
        let mut sets = Vec::new();
        for (term, made) in [
            (&prior, self.b.ap("fvex", &binds! {"A" => &before, "F" => recursion}, &[])),
            (&given, self.b.ap("opex", &binds! {"A" => &where_, "B" => start}, &[])),
            (
                &taken,
                self.b.ap(
                    "opex",
                    &binds! {"A" => self.rpn(&pair.children()[0]), "B" => self.rpn(&pair.children()[1])},
                    &[],
                ),
            ),
        ] {
            sets.push(pf!(self.b; t!(term, "cvv", "wcel"), scope, made, "a1i"));
        }
        let evaluated = self.b.ap(
            "syl3anc",
            &binds! {"ph" => scope, "ps" => t!(prior, "cvv", "wcel"), "ch" => t!(given, "cvv", "wcel"),
            "th" => t!(taken, "cvv", "wcel"), "ta" => t!(applied, taken, "wceq")},
            &[&sets[0], &sets[1], &sets[2], &law],
        );
        // 1st(G(J + 1)) is J + 1 (`op1stg`), and that less one is J (`pncand`).
        let first_of = t!(given, "c1st", "cfv");
        let mut parts_set = Vec::new();
        for c in [&where_, start] {
            parts_set.push(take!(self.settle(
                &self.to_term(&t!(c, "cvv", "wcel")),
                scope,
                held,
                3
            )?));
        }
        let both = self.b.ap(
            "jca",
            &binds! {"ph" => scope, "ps" => t!(where_, "cvv", "wcel"), "ch" => t!(start, "cvv", "wcel")},
            &[&parts_set[0], &parts_set[1]],
        );
        let law = self.b.ap(
            "op1stg",
            &binds! {"A" => &where_, "B" => start, "V" => "cvv", "W" => "cvv"},
            &[],
        );
        let index_is = pf!(self.b; scope,
            t!(t!(where_, "cvv", "wcel"), t!(start, "cvv", "wcel"), "wa"),
            t!(first_of, where_, "wceq"), both, law, "syl");
        let less_one = t!(first_of, "c1", "cmin", "co");
        let shifted = self.b.ap(
            "oveq1d",
            &binds! {"ph" => scope, "A" => &first_of, "B" => &where_, "C" => "c1", "F" => "cmin"},
            &[&index_is],
        );
        let before_cc = self.b.ap(
            "nn0cnd",
            &binds! {"ph" => scope, "A" => &before},
            &[&before_in],
        );
        let one_cc = self.b.ap("1cnd", &binds! {"ph" => scope}, &[]);
        let cancelled = self.b.ap(
            "pncand",
            &binds! {"ph" => scope, "A" => &before, "B" => "c1"},
            &[&before_cc, &one_cc],
        );
        let k_is = self.b.ap(
            "eqtrd",
            &binds! {"ph" => scope, "A" => &less_one, "B" => t!(where_, "c1", "cmin", "co"), "C" => &before},
            &[&shifted, &cancelled],
        );
        let known = Facts::new();
        self.know(&known, t!(first_of, where_, "wceq"), index_is);
        self.know(&known, t!(less_one, before, "wceq"), k_is);
        let state = {
            let read = self.restated(&pair, &less_one, &before);
            self.rpn(&self.restated(&read, &first_of, &where_))
        };
        let tidied = take!(self.congruence(
            &pair,
            &self.to_term(&state),
            scope,
            &known,
            None,
            &Leaf::Rows(vec![super::super::tables::Row::Held])
        )?);
        let mut moved = self.b.ap(
            "eqtrd",
            &binds! {"ph" => scope, "A" => &at_r, "B" => &applied, "C" => &taken},
            &[&stepped, &evaluated],
        );
        moved = self.b.ap(
            "eqtrd",
            &binds! {"ph" => scope, "A" => &at_r, "B" => &taken, "C" => &state},
            &[&moved, &tidied],
        );
        Ok(Built(Some((state, moved))))
    }

    /// (part, ( scope -> one = part )) from ( scope -> R(where) = state ):
    /// the part `path` names, taken out of the state from the inside with
    /// `op1stg` and `op2ndg`. `parts` is how many components the state
    /// holds, so a state of one is never taken apart.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn part_of_state(
        &mut self,
        one: &Term,
        value: &Term,
        proof: Proof,
        path: &[String],
        mut state: Rpn,
        mut moved: Proof,
        where_: &Rpn,
        recursion: &Rpn,
        parts: usize,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<(Term, Proof)>> {
        let mut held_at = t!(where_, recursion, "cfv");
        for label in path.iter().rev() {
            let pair = self.to_term(&state);
            if pair.label() != Some("cop") || parts < 2 {
                return Ok(Route::no("the recursion's state is not a pair here"));
            }
            let (first, rest) =
                (self.rpn(&pair.children()[0]), self.rpn(&pair.children()[1]));
            let mut sets = Vec::new();
            for c in [&first, &rest] {
                sets.push(self.settle(
                    &self.to_term(&t!(c, "cvv", "wcel")),
                    scope,
                    held,
                    3,
                )?);
            }
            let mut set_proofs = Vec::new();
            for s in sets {
                set_proofs.push(take!(s));
            }
            let both = self.b.ap(
                "jca",
                &binds! {"ph" => scope, "ps" => t!(first, "cvv", "wcel"), "ch" => t!(rest, "cvv", "wcel")},
                &[&set_proofs[0], &set_proofs[1]],
            );
            let (lemma, part) = if label == "c1st" {
                ("op1stg", first.clone())
            } else {
                ("op2ndg", rest.clone())
            };
            let taken = t!(t!(first, "cvv", "wcel"), t!(rest, "cvv", "wcel"), "wa");
            let out = t!(t!(state, label, "cfv"), part, "wceq");
            let law = self.b.ap(
                lemma,
                &binds! {"A" => &first, "B" => &rest, "V" => "cvv", "W" => "cvv"},
                &[],
            );
            let parted = pf!(self.b; scope, taken, out, both, law, "syl");
            let lifted = self.b.ap(
                "fveq2d",
                &binds! {"ph" => scope, "A" => &held_at, "B" => &state, "F" => label},
                &[&moved],
            );
            moved = self.b.ap(
                "eqtrd",
                &binds! {"ph" => scope, "A" => t!(held_at, label, "cfv"), "B" => t!(state, label, "cfv"), "C" => &part},
                &[&lifted, &parted],
            );
            held_at = t!(held_at, label, "cfv");
            state = part;
        }
        let whole = self.b.ap(
            "eqtrd",
            &binds! {"ph" => scope, "A" => self.rpn(one), "B" => self.rpn(value), "C" => &state},
            &[&proof, &moved],
        );
        Ok(Built((self.to_term(&state), whole)))
    }

    /// ( x e. _V -> rule e. _V ): the state a step gives is a set with nothing
    /// assumed (`closed_set`), so it is one wherever x is.
    pub(super) fn a_set_under(&self, x: &Rpn, rule: &Term) -> Route<Proof> {
        let made = match self.closed_set(rule) {
            Built(p) => p,
            Declined(d) => return Declined(d),
        };
        Built(
            pf!(self.b; t!(self.rpn(rule), "cvv", "wcel"), t!(x, "cv", "cvv", "wcel"), made, "a1i"),
        )
    }

    /// |- term e. _V from the lemmas `rules::CLOSED_SETHOOD` names, each asked
    /// of the parts it asks for; a decline naming a head none covers.
    pub(super) fn closed_set(&self, term: &Term) -> Route<Proof> {
        let label = if term.variable().is_none() {
            term.label().and_then(|l| lookup(rules::CLOSED_SETHOOD, l))
        } else {
            None
        };
        let Some(label) = label else {
            return Route::no(format!(
                "nothing says a {} is a set",
                term.label().unwrap_or("None")
            ));
        };
        let sig = self.sig(label);
        let binds: Binds = sig
            .floats
            .iter()
            .zip(term.children())
            .map(|(float, child)| (float.variable.to_string(), self.rpn(child)))
            .collect();
        let mut asked = Vec::new();
        for said in &sig.essentials {
            match self.closed_set(&self.to_term(&binds[said[1].as_str()])) {
                Built(p) => asked.push(p),
                Declined(d) => return Declined(d),
            }
        }
        Built(self.b.ap(label, &binds, &asked.iter().collect::<Vec<_>>()))
    }

    /// Each part of every line `step` cites, known apart in `known`: "A. B"
    /// and "A and B" are one claim, and a cited line supplies each of its
    /// parts separately (`SYNTAX.md`, the conventions at every citation).
    pub(super) fn cited_parts(
        &mut self,
        step: &Step,
        scope: &Rpn,
        known: &Facts,
        lines: &Lines,
    ) -> Checked<()> {
        for r in &step.just.refs {
            let Some(line) = self.line_written(r, lines) else {
                continue;
            };
            let term = line.claim;
            if let Some(p) = self.held(known, &term, scope)? {
                self.unpack_all(&term, &p, scope, known);
            }
        }
        Ok(())
    }
}
