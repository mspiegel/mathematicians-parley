//! Defines, recursion values and indexed values.

use std::{mem, slice};

use crate::citing::Implication;
use crate::formula::page;

use super::*;
use crate::checker::record::{
    AppliedDomain, Applies, DefineAt, DefineSide, DomainSaid, Facing, FirstAt,
    MemberBound, PassedCondition, Weighed,
};
use crate::matching::{Meeting, Tree};
use crate::metamath::matcher::{binds_somewhere, bound_moved, Reads};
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
            // Each term as the record says the link reads it, with its
            // identity elements dropped, and arithmetic between the two.
            let (start, end) = (&claim.children()[0], &claim.children()[1]);
            let start_read =
                self.link_term_read(step, line.line, true, start, scope, facts)?;
            let end_read =
                self.link_term_read(step, line.line, false, end, scope, facts)?;
            let one = start_read.as_ref().map_or(start, |r| &r.to).clone();
            let other = end_read.as_ref().map_or(end, |r| &r.to).clone();
            // Terms that read alike once their identity elements are dropped,
            // F(1) and F(0 + 1), are equal as they stand; arithmetic has
            // nothing left to work out between them.
            let alike = self.rpn(&one);
            let made = if alike == self.rpn(&other) {
                self.b
                    .ap("eqidd", &binds! {"ph" => scope, "A" => &alike}, &[])
            } else {
                match self.congruence(&one, &other, scope, facts, Some(step), &leaf)? {
                    Built(p) => p,
                    Declined(d) => {
                        return Err(self.defect(
                            step.line,
                            format!(
                                "{written} changes more than numerals: {}",
                                self.say(&d)
                            ),
                        ));
                    }
                }
            };
            let mut links: Vec<ChainLink> = start_read.into_iter().collect();
            links.push(ChainLink {
                from: one,
                to: other,
                proof: made,
            });
            if let Some(r) = end_read {
                let (written_end, read_end) = (self.rpn(&r.from), self.rpn(&r.to));
                links.push(ChainLink {
                    from: r.to,
                    to: r.from,
                    proof: pf!(self.b; scope, written_end, read_end, r.proof, "eqcomd"),
                });
            }
            return Ok(self.chained(scope, &links));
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
            return match self.define_makes(
                step,
                &wanted,
                faces,
                &met,
                said_in,
                DefineAt {
                    line: link_line,
                    in_chain: None,
                },
                cite,
                scope,
                facts,
            )? {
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
    /// `drops_at` is the equation the record names what that meeting drops
    /// by (`DroppedIn::DefineEquation`): the calculation link's line, the
    /// step's reason line, or that and the link's place in its chain.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn define_makes(
        &mut self,
        step: &Step,
        wanted: &Rpn,
        faces: Option<Facing>,
        met: &Meeting,
        said_in: Tree,
        drops_at: DefineAt,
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
        // it out (`CheckedTheorem::define_links`), each first carried to
        // what the meeting read it as with its identity elements dropped,
        // where the record says it dropped one (`DroppedIn::DefineEquation`).
        let claim = self.to_term(wanted);
        let offered = facts.with(&known);
        let (left, right) = (&claim.children()[0], &claim.children()[1]);
        let left_read = take!(
            self.define_side_read(step, drops_at, said_in, left, met, scope, &offered)?
        );
        let right_read = take!(self.define_side_read(
            step,
            drops_at,
            said_in.other(),
            right,
            met,
            scope,
            &offered
        )?);
        if left_read.is_empty() && right_read.is_empty() {
            return self.written_out_read(
                left,
                right,
                Reads::Met { met, said_in },
                scope,
                &offered,
            );
        }
        let one = left_read.last().map_or(left, |l| &l.to).clone();
        let other = right_read.last().map_or(right, |l| &l.to).clone();
        let mut links = left_read;
        if self.rpn(&one) != self.rpn(&other) {
            let reads = Reads::Met { met, said_in };
            let proof =
                take!(self.written_out_read(&one, &other, reads, scope, &offered)?);
            links.push(ChainLink {
                from: one,
                to: other,
                proof,
            });
        }
        for link in right_read.into_iter().rev() {
            let proof = self.flipped(scope, &link.from, &link.to, &link.proof);
            links.push(ChainLink {
                from: link.to,
                to: link.from,
                proof,
            });
        }
        Ok(Built(self.chained(scope, &links)))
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

    /// ( scope -> at ∈ ( a ... b ) ) from the two bounds the record gives,
    /// `low` that a ≤ at and `high` that at ≤ b, each a combination of what
    /// memberships in hand imply (`DomainSaid::Between`), with at, a and b
    /// integers by their parts (`elfzd`). None where one is not shown.
    fn between_ends(
        &mut self,
        at: &Rpn,
        domain: &Rpn,
        [low, high]: [&Weighed<MemberBound>; 2],
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Option<Proof>> {
        let range = self.to_term(domain);
        let (Some("co"), [first, last, _]) = (range.label(), range.children()) else {
            return Ok(None);
        };
        let (first, last) = (self.rpn(first), self.rpn(last));
        let mut asked = Vec::new();
        for integer in [&first, &last, at] {
            let Built(p) = self.part(integer, &t!("cz"), scope, held)? else {
                return Ok(None);
            };
            asked.push(p);
        }
        for (bound, goal) in [
            (low, t!(&first, at, "cle", "wbr")),
            (high, t!(at, &last, "cle", "wbr")),
        ] {
            let Built(p) = self.bounded_by_members(bound, &goal, scope, held)? else {
                return Ok(None);
            };
            asked.push(p);
        }
        let refs: Vec<&Proof> = asked.iter().collect();
        Ok(Some(self.b.ap(
            "elfzd",
            &binds! {"ph" => scope, "M" => &first, "N" => &last, "K" => at},
            &refs,
        )))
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
        let Some(names) = self.name_letters(&entry.arg, at)? else {
            return Ok(None);
        };
        let mut added = LettersAdded {
            names,
            sets: Vec::new(),
        };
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

    /// Each letter of `arg` the scope has no kernel name for, a binder's of
    /// the page, named for the setvar `at` holds in its place, `arg` fitted
    /// to `at` with those letters open. The letters named, which the caller
    /// takes back out; None where `arg` does not fit `at` so, or no letter is
    /// left to hold a place with.
    pub(in crate::metamath) fn name_letters(
        &mut self,
        arg: &Node,
        at: &Rpn,
    ) -> Checked<Option<Vec<String>>> {
        let unnamed: Vec<String> = arg
            .names()
            .iter()
            .filter(|n| !self.names.contains_key(n.as_str()))
            .map(|n| n.to_string())
            .collect();
        if unnamed.is_empty() {
            return Ok(Some(Vec::new()));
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
        // The argument as the page writes it, r(y), or as a reading through
        // the defines has it, with r written out (`entry_proof`).
        let fitted = match fit(&pattern, &ground, &Binding::new(), &open) {
            Some(binding) => Some(binding),
            None => {
                let named = self.names_out(&pattern);
                fit(&named, &ground, &Binding::new(), &open)
            }
        };
        let Some(binding) = fitted else {
            return Ok(None);
        };
        let mut added = Vec::new();
        for (letter, place) in unnamed.iter().zip(&places) {
            let Some(found) = place.variable_symbol().and_then(|v| binding.get(&v))
            else {
                continue;
            };
            let found = t!(self.rpn(found), "cv");
            self.names.insert(letter.clone(), found);
            added.push(letter.clone());
        }
        Ok(Some(added))
    }

    /// ( scope -> at ∈ domain ) where `entry` places a letter a binder gives
    /// (`DomainSaid::Member`, `DomainSaid::SumRange`), and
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
        let Some(member) = self.held(held, &t!(at, &set, "wcel"), scope)? else {
            return Ok(None);
        };
        if set == *domain {
            return Ok(Some(member));
        }
        Ok(self
            .member_within(at, &set, domain, member, scope, held)?
            .built())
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
            DomainSaid::Between { low, high } => {
                self.between_ends(at, domain, [low, high], scope, held)
            }
            // The function's type as the step supplies it, and its own
            // argument placed by the record in turn (`ffvelcdmd`).
            DomainSaid::Valued {
                typed,
                by,
                at: inner,
            } => {
                let Some(step) = self.step_now.and_then(|i| self.thm.steps.get(i))
                else {
                    return Ok(None);
                };
                let step = step.clone();
                let typed = self.term(typed)?;
                let kind = self.to_term(&typed);
                let (Some("wf"), [from, into, function]) =
                    (kind.label(), kind.children())
                else {
                    return Ok(None);
                };
                let (from, into) = (self.rpn(from), self.rpn(into));
                let function = self.rpn(function);
                let argument = self.term(&inner.arg)?;
                if into != *domain || t!(&argument, &function, "cfv") != *at {
                    return Ok(None);
                }
                let Some(kept) =
                    self.supplied_proof(&step, by, None, &typed, scope, held)?
                else {
                    return Ok(None);
                };
                let placed = match self
                    .bound_in_domain(inner, &argument, &from, scope, held)?
                {
                    Some(p) => Some(p),
                    None => self.entry_proof(inner, &argument, &from, scope, held)?,
                };
                Ok(placed.map(|placed| {
                    self.b.ap(
                        "ffvelcdmd",
                        &binds! {"ph" => scope, "A" => &from, "B" => &into, "C" => &argument, "F" => &function},
                        &[&kept, &placed],
                    )
                }))
            }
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
        // k ∈ ℕ", or a sum's range the index is in, k ∈ {1, …, n}, which
        // lies in the system; and a term built from it is in a number
        // system by its parts, n + 1 ∈ ℕ₀ under "for all n ∈ ℕ₀".
        if let Some(proof) = self.held(held, &wanted, scope)? {
            return Ok(Built(proof));
        }
        if let Some(proof) = self.in_part_held(at, domain, scope, held)? {
            return Ok(Built(proof));
        }
        if domain.alone().and_then(System::of_label).is_some() {
            if let Some(proof) = self.index_in_system(&self.to_term(&wanted), scope)? {
                return Ok(Built(proof));
            }
            if let Built(proof) = self.part(at, domain, scope, held)? {
                return Ok(Built(proof));
            }
        }
        // No entry here: a hypothesis whose argument only a step's line puts
        // in the domain is read with the name at that step, not before.
        Ok(self.no("the record places no {} here", &[&wanted]))
    }

    /// ( scope -> at ∈ domain ) where the scope holds `at` in a set it holds
    /// to be a part of the domain, x ∈ Y under "for all Y ⊆ X" and the
    /// product over Y (`sseldd`). None where it holds no such set.
    fn in_part_held(
        &mut self,
        at: &Rpn,
        domain: &Rpn,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Option<Proof>> {
        for said in held.keys() {
            let node = self.to_term(&said);
            let part = match (node.label(), node.children()) {
                (Some("wss" | "wcel"), [part, _]) => self.rpn(part),
                _ => continue,
            };
            let member = t!(at, &part, "wcel");
            if !held.keys().contains(&member) {
                continue;
            }
            let Some(proof) = self.held(held, &said, scope)? else {
                continue;
            };
            let Some(subset) = self.subset_said(&said, &proof, scope) else {
                continue;
            };
            if subset.whole != *domain {
                continue;
            }
            let Some(member) = self.held(held, &member, scope)? else {
                continue;
            };
            return Ok(Some(self.b.ap(
                "sseldd",
                &binds! {"ph" => scope, "A" => &part, "B" => domain, "C" => at},
                &[&subset.inside, &member],
            )));
        }
        Ok(None)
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
                DefineAt {
                    line: step.just.line,
                    in_chain: None,
                },
                &label,
                scope,
                facts,
            );
        }
        let supplied = self.supplied(Some(step), scope, facts)?;
        let held = self.with_cited(Some(step), scope, &supplied, None)?;
        let turned = side == DefineSide::Right;
        self.equation_by_define(step, &a, &b, turned, scope, &held)
    }

    /// ( scope -> a = b ) where one side is a defined name, applied or not,
    /// and the other its value, as the define says it: the left side is the
    /// name, or the right where `turned`, as the checker recorded
    /// (`CheckedTheorem::define_sides`); a decline where the side's value is
    /// not the other.
    pub(super) fn equation_by_define(
        &mut self,
        step: &Step,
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
        let (value, mut proof) =
            take!(self.define_value(Some(step), one, &passed, scope, held)?);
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
            let reads = Reads::Met {
                met: &met,
                said_in: Tree::First,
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
    /// (`mptfng`, and `fnmpo` for a function on pairs), and the define's equation carries that to its name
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
        let map_rpn = self.rpn(&map);
        let itself = self.b.ap("eqid", &binds! {"A" => &map_rpn}, &[]);
        let parts: Vec<Rpn> = map.children().iter().map(|c| self.rpn(c)).collect();
        // Each value its rule gives a set, which makes the map a function on
        // the set `over`.
        let (over, every, on) = match (map.label(), parts.as_slice()) {
            (Some("cmpt"), [letter, over, rule]) => {
                let every = t!(t!(rule, "cvv", "wcel"), letter, over, "wral");
                let binds =
                    binds! {"F" => &map_rpn, "x" => letter, "A" => over, "B" => rule};
                (over.clone(), every, self.b.ap("mptfng", &binds, &[&itself]))
            }
            (Some("cmpo"), [x, y, first, second, rule]) => {
                let every = t!(
                    t!(t!(rule, "cvv", "wcel"), y, second, "wral"),
                    x,
                    first,
                    "wral"
                );
                let binds = binds! {"F" => &map_rpn, "x" => x, "y" => y, "A" => first,
                "B" => second, "C" => rule, "V" => "cvv"};
                let on = self.b.ap("fnmpo", &binds, &[&itself]);
                (t!(first, second, "cxp"), every, on)
            }
            _ => {
                return Ok(Route::no(
                    "what is claimed a function is no function a define gives",
                ))
            }
        };
        let sets = take!(self.settle(&self.to_term(&every), scope, held, 3)?);
        let map_on = t!(map_rpn, over, "wfn");
        // `mptfng` says it both ways and `fnmpo` the one.
        let step = if map.label() == Some("cmpt") {
            "sylib"
        } else {
            "syl"
        };
        let mapped = self.b.ap(
            step,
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
        step: &Step,
        at: &FirstAt,
        met: Option<&Meeting>,
        asked: &Term,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<Proof>> {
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
        let reads = Reads::Met {
            met,
            said_in: Tree::First,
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
        cited: Option<&Step>,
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
            let mut set_proofs = Vec::new();
            for c in [&first, &rest] {
                set_proofs.push(take!(self.set_hood(c, scope, held)?));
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

    /// |- term e. _V from the lemmas `rules::CLOSED_SETHOOD` names, each asked
    /// of the parts it asks for; a decline naming a head none covers.
    pub(super) fn closed_set(&mut self, term: &Term) -> Checked<Route<Proof>> {
        if let Some(apart) = self.map_domain_apart(term) {
            let same = take!(self.rebound_proof(term, &apart)?);
            let made = take!(self.closed_set(&apart)?);
            return Ok(Built(self.b.ap(
                "eqeltri",
                &binds! {"A" => self.rpn(term), "B" => self.rpn(&apart), "C" => "cvv"},
                &[&same, &made],
            )));
        }
        let label = if term.variable().is_none() {
            term.label().and_then(|l| lookup(rules::CLOSED_SETHOOD, l))
        } else {
            None
        };
        let Some(label) = label else {
            return Ok(Route::no(format!(
                "nothing says a {} is a set",
                term.label().unwrap_or("None")
            )));
        };
        let sig = self.sig(label).clone();
        let binds: Binds = sig
            .floats
            .iter()
            .zip(term.children())
            .map(|(float, child)| (float.variable.to_string(), self.rpn(child)))
            .collect();
        let mut asked = Vec::new();
        for said in &sig.essentials {
            let part = self.to_term(&binds[said[1].as_str()]);
            asked.push(take!(self.closed_set(&part)?));
        }
        Ok(Built(self.b.ap(
            label,
            &binds,
            &asked.iter().collect::<Vec<_>>(),
        )))
    }

    /// `term`, a map whose domain binds the map's own letter again, t of
    /// (t ∈ {t ∈ ℝ : P(t)} ↦ B) as (f′)′ is written out, with the domain's
    /// moved to a letter nothing holds: `mptex` keeps the letter out of the
    /// domain. None where the domain does not bind it.
    fn map_domain_apart(&self, term: &Term) -> Option<Term> {
        let (Some("cmpt"), [letter, domain, _]) = (term.label(), term.children())
        else {
            return None;
        };
        let own = letter.variable()?;
        if !binds_somewhere(domain, own) {
            return None;
        }
        let spare = self.unheld(&[term])?;
        let mut kids = term.children().to_vec();
        kids[1] = bound_moved(domain, own, &spare);
        Some(term.with_children(kids))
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
