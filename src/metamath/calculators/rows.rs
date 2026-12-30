//! Algebra rows, orders and memberships.

use std::mem;

use super::*;
use crate::checker::record::HeldByLines;
use crate::matching::Tree;
use crate::metamath::matcher::Reads;
use crate::metamath::tables::Holds;
use crate::methods::membership::Shown;
use crate::rules::System;

impl<'a> Elaborator<'a> {
    /// The setvars of the defined names the checker read the reason being
    /// built with written out (`reason_defines`), each a name a define of
    /// this theorem gives. A definition from outside the theorem is written
    /// out where its statement is read, and has none.
    pub(in crate::metamath) fn recorded_defines(&self) -> Vec<String> {
        self.reason_defines
            .iter()
            .flatten()
            .filter_map(|name| self.names.get(name))
            .filter_map(|named| self.setvar_named(&self.to_term(named)))
            .filter(|var| self.definitions.contains_key(var))
            .collect()
    }

    /// `term` with the defined names the checker read the reason being
    /// built with written out (`recorded_defines`), as the checker's record
    /// of the reason spells its terms.
    pub(in crate::metamath) fn recorded_out(&mut self, term: &Term) -> Term {
        let names = self.recorded_defines();
        self.defines_out(term, &names)
    }

    /// The setvar a class term `cv x` names, as `named_body` reads it; None
    /// for any other term.
    pub(in crate::metamath) fn setvar_named(&self, term: &Term) -> Option<String> {
        if term.variable().is_some() || term.label() != Some("cv") {
            return None;
        }
        let [var] = term.children() else {
            return None;
        };
        self.rpn(var).alone().map(str::to_string)
    }

    /// A term with each of the defined names `vars` written out as what it
    /// names, and each application of one written out at its argument
    /// (`applied_body`), parts first, and nothing else changed.
    fn defines_out(&mut self, term: &Term, vars: &[String]) -> Term {
        if term.variable().is_some() || term.children().is_empty() {
            return term.clone();
        }
        let recorded =
            |me: &Self, t: &Term| me.setvar_named(t).is_some_and(|v| vars.contains(&v));
        // The function stands last among an application's parts: `cfv`'s
        // of one argument, `co`'s of two.
        let applies_recorded = matches!(term.label(), Some("cfv") | Some("co"))
            && term.children().last().is_some_and(|f| recorded(self, f));
        if applies_recorded {
            if let Some(body) = self.applied_body(term) {
                return self.defines_out(&body, vars);
            }
        }
        if recorded(self, term) {
            if let Some(body) = self.named_body(term, &Vars::new()) {
                return self.defines_out(&body, vars);
            }
        }
        let kids: Vec<Term> = term
            .children()
            .iter()
            .map(|c| self.defines_out(c, vars))
            .collect();
        self.phrase_kept(term, kids)
    }

    /// A term with each map the page writes applied to a value read as its
    /// rule at the value (`applied_body`), parts first, as the checker reads
    /// a claim and its lines (`SYNTAX.md`, a map): (the function h on D with
    /// h(x) = C)(x) is C. A function a name stands for is left as written.
    pub(in crate::metamath) fn page_maps_read(&mut self, term: &Term) -> Term {
        if term.variable().is_some() || term.children().is_empty() {
            return term.clone();
        }
        let kids: Vec<Term> = term
            .children()
            .iter()
            .map(|c| self.page_maps_read(c))
            .collect();
        let parts = term.with_children(kids);
        if !self.applies_page_map(&parts) {
            return parts;
        }
        match self.applied_body(&parts) {
            Some(body) => self.page_maps_read(&body),
            None => parts,
        }
    }

    /// Whether `term` applies a map written as one, `( x ` ( y ∈ D ↦ e ) )`
    /// or `( a ( y ∈ A , z ∈ B ↦ e ) b )`, and not a name, nor a phrase
    /// that means one, f′ (`phrase_maps`).
    fn applies_page_map(&self, term: &Term) -> bool {
        let written =
            |f: &Term, map: &str| f.variable().is_none() && f.label() == Some(map);
        match (term.label(), term.children()) {
            (Some("cfv"), [_, f]) => written(f, "cmpt") && !self.is_phrase_map(f),
            (Some("co"), [_, _, f]) => written(f, "cmpo"),
            _ => false,
        }
    }

    /// A term with each finite sum and product, one holding neither inside
    /// it, written over `letter`: a sum a define names and the same sum a
    /// line writes are then one term, whatever letters the two were written
    /// over.
    pub(super) fn sums_over(&self, term: &Term, letter: &str) -> Term {
        if term.variable().is_some() {
            return term.clone();
        }
        let kids = term.children();
        if let (Some(run @ ("csu" | "cprod")), 3) = (term.label(), kids.len()) {
            let inner = self.rpn(&kids[1]);
            if !inner.has("csu") && !inner.has("cprod") {
                let from = self.rpn(&kids[2]);
                let summand =
                    self.restated(&kids[1], &t!(from, "cv"), &t!(letter, "cv"));
                return Term::apply(
                    run,
                    vec![kids[0].clone(), summand, self.var_of(letter)],
                );
            }
        }
        let parts: Vec<Term> = kids.iter().map(|k| self.sums_over(k, letter)).collect();
        term.with_children(parts)
    }

    /// The claim, the facts and the lines a step or a requires line cites,
    /// with the defined names the checker read the reason with written out
    /// (`reason_defines`): each cited line written otherwise is laid down
    /// written out, carried across by those definitions alone
    /// (`written_out_alike`).
    pub(super) fn names_written_out(
        &mut self,
        refs: &[String],
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<WrittenOut>> {
        let claim = self.to_term(term);
        let cited: Vec<ProvedClaim> = refs
            .iter()
            .filter_map(|r| self.line_written(r, lines))
            .collect();
        let labels: Vec<&String> = refs
            .iter()
            .filter(|r| self.line_written(r, lines).is_some())
            .collect();
        // Every sum and product is written over one letter nothing holds, so
        // that one a define names and the same one a line writes are one term.
        let mut seen: Vec<Term> = vec![claim.clone(), self.to_term(scope)];
        seen.extend(cited.iter().map(|l| self.to_term(&l.claim)));
        let refs: Vec<&Term> = seen.iter().collect();
        let letter = self.unheld(&refs).map(|v| self.rpn(&v).to_string());
        let as_written = WrittenOut {
            term: term.clone(),
            facts: facts.clone(),
            lines: lines.clone(),
            read: LinesRead {
                letter: letter.clone(),
                bare: false,
                ordered: false,
                respelt: None,
            },
        };
        // A distance's two points stand in no order, and the methods read a
        // term's atoms as they are spelt: where the checker found the
        // reason's claim and lines to write a pair both ways round
        // (`CheckedTheorem::commuted_by_lines`), every such pair is put in
        // order.
        let mut said = vec![term.clone()];
        said.extend(cited.iter().map(|l| l.claim.clone()));
        let wholes: Vec<Term> = said.iter().map(|s| self.to_term(s)).collect();
        let out_of_order = self
            .reason_line
            .and_then(|line| self.checked.commuted_by_lines.get(&line))
            .is_some_and(|ns| !ns.is_empty());
        let mut maps_applied = false;
        for (s, whole) in said.iter().zip(&wholes) {
            let read = self.page_maps_read(whole);
            maps_applied = maps_applied || self.rpn(&read) != *s;
        }
        let names = self.recorded_defines();
        if names.is_empty() && !out_of_order && !maps_applied {
            return Ok(Built(as_written));
        }
        let out = self.written_out(&claim, &names, letter.as_deref(), out_of_order);
        let term_out = self.rpn(&out);
        let (facts_out, lines_out) = (facts.copy(), lines.copy());
        for (r, line) in labels.into_iter().zip(&cited) {
            let said = self.to_term(&line.claim);
            let written =
                self.written_out(&said, &names, letter.as_deref(), out_of_order);
            let out_rpn = self.rpn(&written);
            if out_rpn == line.claim {
                continue;
            }
            let held = self.carried(r, facts, lines);
            // The line names the defines `written` writes out.
            let reads = Reads::Reason { side: Tree::First };
            let Built(alike) =
                self.written_out_read(&said, &written, reads, scope, facts)?
            else {
                return Ok(Route::no(
                    "a cited line is not carried to its names written out",
                ));
            };
            let proof = pf!(self.b; scope, line.claim, out_rpn, held, alike, "mpbid");
            self.know(&facts_out, out_rpn.clone(), proof.clone());
            let kept = lines.get(r).expect("a line cited");
            lines_out.set(r.clone(), kept.restated(out_rpn, proof));
        }
        Ok(Built(WrittenOut {
            term: term_out,
            facts: facts_out,
            lines: lines_out,
            read: LinesRead {
                letter,
                bare: false,
                ordered: out_of_order,
                respelt: None,
            },
        }))
    }

    /// Whether dropping identity elements changes an atom of `term`, a part
    /// `field` reads as a whole, F(0 + 1) for F(1): what is under +, −, ·, /,
    /// a power to a numeral or a negation is the field's to read, and an
    /// identity element there is one it reads already. A power to anything
    /// else is one atom (`field::Power::Atom`), (x − 0)ᵏ for xᵏ.
    pub(super) fn drops_inside_atom(&self, term: &Term) -> bool {
        if term.variable().is_some() || term.children().is_empty() {
            return false;
        }
        let arithmetic = field::Op::applied(term).is_some()
            || (term.label() == Some(field::NEG) && term.children().len() == 1);
        let power_whole = field::Op::applied(term) == Some(field::Op::Exp)
            && numerals::value(&term.children()[1]).is_none();
        if arithmetic && !power_whole {
            let operands = match field::Op::applied(term) {
                Some(_) => &term.children()[..2],
                None => term.children(),
            };
            return operands.iter().any(|c| self.drops_inside_atom(c));
        }
        if matches!(term.label(), Some("wceq") | Some("wne") | Some("wn")) {
            return term.children().iter().any(|c| self.drops_inside_atom(c));
        }
        self.rpn(&self.without_identities(term)) != self.rpn(term)
    }

    /// The claim and the lines a step cites with their identity elements
    /// dropped, as the checker reads them for `algebra` (`SYNTAX.md`, "An
    /// identity element goes without saying"): F(0 + 1) is F(1), one atom.
    /// Only where an atom changes: an identity element the field reads it
    /// reads already (`drops_inside_atom`).
    /// Each cited line written otherwise is laid down bare, carried across
    /// by `tidied`; a line that is not carried, or nothing to drop, is a
    /// decline.
    pub(super) fn identities_written_out(
        &mut self,
        refs: &[String],
        out: &WrittenOut,
        scope: &Rpn,
    ) -> Checked<Route<WrittenOut>> {
        let claim_changes = self.drops_inside_atom(&self.to_term(&out.term));
        let line_changes = refs.iter().any(|r| {
            self.line_written(r, &out.lines)
                .is_some_and(|l| self.drops_inside_atom(&self.to_term(&l.claim)))
        });
        if !claim_changes && !line_changes {
            return Ok(Route::no(
                "no atom changes once identity elements are dropped",
            ));
        }
        let term_out = self.rpn(&self.without_identities(&self.to_term(&out.term)));
        let (facts_out, lines_out) = (out.facts.copy(), out.lines.copy());
        let mut dropped = term_out != out.term;
        for r in refs {
            let Some(line) = self.line_written(r, &out.lines) else {
                continue;
            };
            let bare = self.rpn(&self.sentences_bare(&self.to_term(&line.claim)));
            if bare == line.claim {
                continue;
            }
            let held = self.carried(r, &out.facts, &out.lines);
            // A define's own line written out says a rule is itself, and is
            // that of the rule read bare: nothing is carried in it.
            let carried = match self.says_itself(&bare, scope) {
                Some(proof) => Some(proof),
                None => self.tidied(&held, &line.claim, &bare, scope, &out.facts)?,
            };
            let Some(proof) = carried else {
                return Ok(Route::no(
                    "a cited line is not carried to its identity elements dropped",
                ));
            };
            self.know(&facts_out, bare.clone(), proof.clone());
            let kept = out.lines.get(r).expect("a line cited");
            lines_out.set(r.clone(), kept.restated(bare, proof));
            dropped = true;
        }
        if !dropped {
            return Ok(Route::no("no identity element to drop"));
        }
        Ok(Built(WrittenOut {
            term: term_out,
            facts: facts_out,
            lines: lines_out,
            read: LinesRead {
                bare: true,
                ..out.read.clone()
            },
        }))
    }

    /// A cited line with the identity elements of its sentences dropped, a
    /// sentence said of every value of a letter left as it stands: the field
    /// reads equations and denials, and lim(x → ∞) v(x) = 0 beside v(0) = M,
    /// which writes |v(n) − 0| under its quantifiers, is no line of it.
    fn sentences_bare(&self, line: &Term) -> Term {
        match (line.label(), line.children()) {
            (Some("wa"), [one, other]) => line.with_children(vec![
                self.sentences_bare(one),
                self.sentences_bare(other),
            ]),
            (Some("wral" | "wrex" | "wal" | "wex"), _) => line.clone(),
            _ => self.without_identities(line),
        }
    }

    /// ( scope -> A = A ), where `claim` is that; None for any other claim.
    fn says_itself(&self, claim: &Rpn, scope: &Rpn) -> Option<Proof> {
        let said = self.to_term(claim);
        let (Some("wceq"), [one, other]) = (said.label(), said.children()) else {
            return None;
        };
        let (one, other) = (self.rpn(one), self.rpn(other));
        (one == other).then(|| {
            self.b
                .ap("eqidd", &binds! {"ph" => scope, "A" => &one}, &[])
        })
    }

    /// A term of the step read as its lines were (`WrittenOut::read`): its
    /// defined names written out, and its identity elements dropped where
    /// theirs are.
    pub(super) fn read_alike(&mut self, term: &Term, read: &LinesRead) -> Term {
        let names = self.recorded_defines();
        let out = self.written_out(term, &names, read.letter.as_deref(), read.ordered);
        let out = match &read.respelt {
            Some(respelt) => self.as_paired(&out, &respelt.pairs),
            None => out,
        };
        match read.bare {
            true => self.without_identities(&out),
            false => out,
        }
    }

    /// A term as `names_written_out` reads it: with the defined names
    /// `names` written out, its sums over `letter` where it writes one out
    /// and a letter is given, and its pairs in no order put in order where
    /// `ordered` says.
    pub(super) fn written_out(
        &mut self,
        term: &Term,
        names: &[String],
        letter: Option<&str>,
        ordered: bool,
    ) -> Term {
        let out = self.defines_out(term, names);
        let out = self.page_maps_read(&out);
        let read = match letter {
            Some(letter) if !names.is_empty() => self.sums_over(&out, letter),
            _ => out,
        };
        match ordered {
            true => self.pairs_in_order(&read),
            false => read,
        }
    }

    /// `membership`: a term in a number system because its parts are, down
    /// to atoms whose membership the step's lines say.
    pub fn by_membership(
        &mut self,
        step: &Step,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let claim = self.to_term(term);
        let supplied = self.supplied(Some(step), scope, facts)?;
        let cited = self.with_cited(Some(step), scope, &supplied, None)?;
        let known = self.cited_let_requires(step, scope, &facts.with(&cited))?;
        // A cited define that says its kind of number keeps its name: its
        // kind gives the value's membership, u(x) ∈ ℝ of `let u(x) = …, a
        // real number`, as the checker reads the step.
        let mut kinded = BTreeSet::new();
        for d in &self.thm.defines {
            if step.just.refs.contains(&d.label)
                && d.kinded(&self.thm.path, &self.g.members)?.is_some()
            {
                kinded.insert(d.label.clone());
            }
        }
        let kept = mem::replace(&mut self.kept_named, kinded);
        let made = self.member_of(&claim, scope, &known, Some(step));
        self.kept_named = kept;
        match made? {
            Built(p) => Ok(Built(p)),
            Declined(d) => Err(self.defect(
                step.line,
                format!(
                    "{} is not built from what {} cites: {}",
                    self.render(term),
                    step.called(),
                    self.say(&d)
                ),
            )),
        }
    }

    /// The proof of one membership by `membership`'s procedure, from the
    /// facts `known`, or a decline naming what it lacks.
    pub fn member_of(
        &mut self,
        claim: &Term,
        scope: &Rpn,
        known: &Facts,
        step: Option<&Step>,
    ) -> Checked<Route<Proof>> {
        // Said of every member: the member is fixed, what its membership says
        // is laid beside it, and the claim is generalised.
        if claim.variable().is_none() && claim.label() == Some("wral") {
            let (body, variable, over) = (
                claim.children()[0].clone(),
                claim.children()[1].clone(),
                claim.children()[2].clone(),
            );
            return self.for_every(
                scope,
                known,
                &body,
                &variable,
                &over,
                &mut |me, said, inner, lifted| me.member_of(said, inner, lifted, step),
                true,
            );
        }
        let term = self.rpn(claim);
        // The claim with its defined names and maps read as what they stand
        // for, and nothing else changed (`read_out`): a part is then the term
        // the page wrote, which the facts saying it are found by, and not a
        // respelling of it, ⌊c·10^n⌋ for ⌊10^n·c⌋, that only the parts' own
        // memberships would carry back.
        let read = self.read_out(claim);
        let (whole, system) = (read.children()[0].clone(), read.children()[1].clone());
        // The claim is read with its defined names written out, and so is
        // each membership the facts hold: a line saying a defined name is
        // real is then a line about what the claim, read, holds.
        let known = &self.read_memberships(scope, known, step)?;
        // A matrix in a set of matrices is the matrix engine's to hold; a
        // value of a function the page names is held by the function's type,
        // B(k) of `B : {0, …, n} → the n × n matrices over ℂ`, and otherwise
        // by the number procedure, which the engine asks of its words.
        let matrices = self.holds_matrices(&self.rpn(&system));
        let typed = match matrices && !self.engine_takes(&self.rpn(&whole)) {
            true => self.function_value(
                &self.rpn(&whole),
                &self.rpn(&system),
                scope,
                known,
            )?,
            false => None,
        };
        let element = match matrices {
            true => None,
            false => self.element_member(&whole, &self.rpn(&system), scope, known)?,
        };
        let made = if let Some(typed) = typed {
            Built(typed)
        } else if let Some(element) = element {
            element
        } else if matrices && self.engine_takes(&self.rpn(&whole)) {
            self.matrix_member(&self.rpn(&whole), &self.rpn(&system), scope, known)?
        } else if whole.variable().is_none() && whole.label() == Some("csu") {
            self.summed_as_recorded(&whole, &system, scope, known, step)?
        } else if let Some(beside) = self.recorded_beside(&whole, &system)? {
            self.beside_as_recorded(&whole, &beside, scope, known, step)?
        } else {
            self.part(&self.rpn(&whole), &self.rpn(&system), scope, known)?
        };
        if made.is_declined() || self.rpn(&read) == term {
            return Ok(made);
        }
        let made = take!(made);
        // The claim names the defines `read` writes out, as the checker read
        // the reason (`defines_read`).
        let reads = Reads::Reason { side: Tree::Second };
        let alike = take!(self.written_out_read(&read, claim, reads, scope, known)?);
        Ok(Built(
            pf!(self.b; scope, self.rpn(&read), term, made, alike, "mpbid"),
        ))
    }

    /// ( scope -> sum ∈ system ) for a sum the `membership` method claims,
    /// by the derivation the checker recorded for it (`held_by_lines`,
    /// `Shown::Summed`): its terms at every index by the line saying them,
    /// or by the term's own derivation. Declines where the record holds no
    /// such derivation of the sum.
    fn summed_as_recorded(
        &mut self,
        whole: &Term,
        system: &Term,
        scope: &Rpn,
        known: &Facts,
        step: Option<&Step>,
    ) -> Checked<Route<Proof>> {
        let (sum, set) = (self.rpn(whole), self.rpn(system));
        let Some(within) = set.alone().and_then(System::of_label) else {
            return Ok(self.no("{} is no number system", &[&set]));
        };
        let recorded = self.recorded_hold(&sum, within, Holds::Any)?;
        let Some(held) = recorded.filter(|h| matches!(h.shown, Shown::Summed { .. }))
        else {
            return Ok(
                self.no("the record derives {} in no system by its terms", &[&sum])
            );
        };
        let made =
            self.derived_membership_as(step, &sum, within, &held.shown, scope, known)?;
        Ok(match made {
            Some(p) => Built(p),
            None => self.no("{} is not built from its recorded terms", &[&sum]),
        })
    }

    /// The record's derivation of `whole` in `system` where it is by a cited
    /// equation (`Shown::Beside`): (t·P − Q)(x, τ(x)) ∈ ℂ beside t·P(x,
    /// τ(x)) − Q(x, τ(x)), which no closure lemma holds as it stands. None
    /// where the record derives it otherwise, or not at all.
    fn recorded_beside(
        &mut self,
        whole: &Term,
        system: &Term,
    ) -> Checked<Option<HeldByLines>> {
        let set = self.rpn(system);
        let Some(within) = set.alone().and_then(System::of_label) else {
            return Ok(None);
        };
        let recorded = self.recorded_hold(&self.rpn(whole), within, Holds::Any)?;
        Ok(recorded.filter(|h| matches!(h.shown, Shown::Beside { .. })))
    }

    /// ( scope -> whole ∈ system ) by the equation the record names
    /// (`recorded_beside`).
    fn beside_as_recorded(
        &mut self,
        whole: &Term,
        held: &HeldByLines,
        scope: &Rpn,
        known: &Facts,
        step: Option<&Step>,
    ) -> Checked<Route<Proof>> {
        let term = self.rpn(whole);
        let made = self.derived_membership_as(
            step,
            &term,
            held.system,
            &held.shown,
            scope,
            known,
        )?;
        Ok(match made {
            Some(p) => Built(p),
            None => self.no("{} is not built from its recorded equation", &[&term]),
        })
    }

    /// `known`, with each fact `part` builds from — a membership in a number
    /// system, a term's not being 0, and a term above 0 or below it — laid
    /// down beside itself in its standard form, where that differs.
    pub(crate) fn read_memberships(
        &mut self,
        scope: &Rpn,
        known: &Facts,
        step: Option<&Step>,
    ) -> Checked<Facts> {
        let kept = mem::replace(&mut self.reading_facts, true);
        let out = self.memberships_read(scope, known, step);
        self.reading_facts = kept;
        out
    }

    pub(super) fn memberships_read(
        &mut self,
        scope: &Rpn,
        known: &Facts,
        step: Option<&Step>,
    ) -> Checked<Facts> {
        let out = known.copy();
        // The side conditions the step wrote are facts here as well, read
        // as the rest are.
        let mut offered = known.entries();
        for (said, w) in self.written.entries() {
            if let Some(lifted) = self.lifted_to(&said, &w.proof, &w.at, scope) {
                offered.push((said, lifted));
            }
        }
        for (said, held) in offered {
            let fact = self.to_term(&said);
            let member = fact.label() == Some("wcel")
                && lookup(
                    rules::SYSTEMS,
                    self.rpn(&fact.children()[1]).alone().unwrap_or_default(),
                )
                .is_some();
            let nonzero = fact.label() == Some("wn")
                && fact.children()[0].label() == Some("wceq")
                && self.rpn(&fact.children()[0].children()[1]).alone() == Some("cc0");
            // A term above zero or below it, which says it is not zero.
            let signed = fact.label() == Some("wbr")
                && self.rpn(&fact.children()[2]).alone() == Some("clt")
                && (self.rpn(&fact.children()[0]).alone() == Some("cc0")
                    || self.rpn(&fact.children()[1]).alone() == Some("cc0"));
            if fact.variable().is_some() || !(member || nonzero || signed) {
                continue;
            }
            let read = self.standard(&fact);
            let read_rpn = self.rpn(&read);
            if read_rpn == said || self.holds(&out, &read_rpn) {
                continue;
            }
            if let Built(alike) = self.same(&fact, &read, scope, known, step)? {
                let proof = pf!(self.b; scope, said, read_rpn, held, alike, "mpbid");
                self.know(&out, read_rpn.clone(), proof);
            }
        }
        Ok(out)
    }
}
