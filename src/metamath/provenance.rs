//! The proof rules: what a step's proof may rest on.
//!
//! This is the sixth of the elaborator's six parts (`METAMATH.md`, "How
//! the elaborator is built"). Given a finished step's proof and what the step
//! names, it refuses a proof the build made that rests on anything the step
//! does not name (R1), and a `requires` line whose proof does not come from
//! its reason (R2). Whether the step uses everything it names is the
//! checker's to say.
//!
//! A proof carries its `origin`, the page items it rests on. `seal` makes a
//! proof stand for one item from then on.

use std::collections::BTreeSet;
use std::{iter, mem};

use crate::metamath::matcher::Held;

use super::cited::{Line, Subset};
use super::state::{Elaborator, RequiresMade};
use super::tables::TypedAt;
use super::{Facts, Lines};
use crate::checker::record::{FirstAt, Restated, Resting, SuppliedBy};
use crate::checker::CheckedTheorem;
use crate::citing::Implication;
use crate::corpus::proof::Requires;
use crate::corpus::{Head, Item, Step};
use crate::formula::Node;
use crate::metamath::spell::Proof;
use crate::outcome::{Built, Checked, Declined, Route};
use crate::rules::{self, lookup};
use crate::term::Rpn;
use crate::term::{same, Term};
use crate::{pf, t, take, targets};

use crate::checker::record::requires_label;
pub use crate::checker::record::REQUIRES_PREFIX as REQUIRES;

/// What a letter's membership in a number system is called as the origin of
/// a proof (`Elaborator::introduced_membership`): the page says it once, on
/// the line introducing the letter, and a step rests on it without naming
/// that line.
pub const MEMBERSHIP: &str = "membership@";

/// Whether a proof resting on `origin` may be offered where a proof may rest
/// on `resting`: what it names, and a membership the page says once.
pub fn may_rest_on(resting: &BTreeSet<String>, origin: &str) -> bool {
    resting.contains(origin) || origin.starts_with(MEMBERSHIP)
}

/// Whether `proof` rests only on what `allowed` lets a proof rest on: the
/// lines a step or a requires line names (`named`, `reason_allows`), and a
/// membership said once.
pub fn rests_within(allowed: &BTreeSet<String>, proof: &Proof) -> bool {
    proof.origin.iter().all(|o| may_rest_on(allowed, o))
}

/// The facts whose proofs rest only on what `allowed` lets them, as a table
/// of their own.
pub fn within(facts: &Facts, allowed: &BTreeSet<String>) -> Facts {
    facts.filtered(|_, p| rests_within(allowed, p))
}

/// What a `requires` line is called as the origin of a proof and among the
/// lines in scope: the name the record gives it (`requires_label`).
pub fn requirement(line: usize) -> String {
    requires_label(line)
}

/// The name a proof's origin holds for what the checker recorded a line may
/// rest on (`Resting`): a line by its number or label, a requires line by
/// `requirement`, what a block assumes, and an import no label names, held
/// under a key no line can cite (`outside_label`).
fn resting_name(resting: &Resting) -> String {
    match resting {
        Resting::Named(name) => name.clone(),
        Resting::Requires(line) => requirement(*line),
        Resting::Assumes(number) => format!("{number} assumes"),
        Resting::Unlabelled(name) => format!("the define of {name}"),
    }
}

/// Whether a `requires` line made this proof.
pub fn from_requires(proof: &Proof) -> bool {
    proof.origin.iter().any(|o| o.starts_with(REQUIRES))
}

/// What a requires line may not rest on: what any requires line of its
/// step made, itself included, which a pass made before this one may hold.
/// A line rests only on what its reason names (R2), and its own earlier
/// proof would hide the line it names.
fn step_requires(step: &Step) -> BTreeSet<String> {
    step.requires.iter().map(|o| requirement(o.line)).collect()
}

/// What a line's "for all" body has in the place of its letter, `mark`,
/// where the body or a sentence of it is `term` with something in that
/// place: `F(k) ∈ ℝ` against `F(m + 1) ∈ ℝ` gives m + 1. None where no
/// sentence of the body is `term` so, or the letter's places differ.
fn member_giving(body: &Term, mark: &Term, term: &Term) -> Option<Term> {
    fn fits(p: &Term, g: &Term, mark: &Term, found: &mut Option<Term>) -> bool {
        if same(p, mark) {
            return match found {
                Some(f) => same(f, g),
                None => {
                    *found = Some(g.clone());
                    true
                }
            };
        }
        if p.variable().is_some() || g.variable().is_some() {
            return p.variable() == g.variable();
        }
        p.label() == g.label()
            && p.children().len() == g.children().len()
            && p.children()
                .iter()
                .zip(g.children())
                .all(|(a, b)| fits(a, b, mark, found))
    }
    let mut sentences = vec![body.clone()];
    let mut at = 0;
    while at < sentences.len() {
        let s = sentences[at].clone();
        if s.variable().is_none() && matches!(s.label(), Some("wa" | "w3a")) {
            sentences.extend(s.children().iter().cloned());
        }
        at += 1;
    }
    sentences.iter().find_map(|s| {
        let mut found = None;
        (fits(s, term, mark, &mut found)).then_some(found).flatten()
    })
}

pub fn rests_on_only(proof: &Proof, item: &str) -> bool {
    proof.origin.len() == 1
        && proof.origin.iter().next().map(String::as_str) == Some(item)
}

impl<'a> Elaborator<'a> {
    /// What a step names, which is everything its proof may rest on, as the
    /// checker recorded it (`CheckedTheorem::rests_on`): what the step alone
    /// may rest on, or with `block`, what the block it opens may; and the
    /// sorts in scope, which the kernel holds of every line. A step the
    /// record has no entry for names only the sorts, and a proof resting on
    /// anything is refused (`rests_on_named`).
    pub fn named(&self, step: &Step, block: bool) -> BTreeSet<String> {
        let recorded =
            CheckedTheorem::index_of(self.thm, step).and_then(|i| match block {
                true => self.checked.rests_on.blocks.get(i),
                false => self.checked.rests_on.steps.get(i),
            });
        let mut out: BTreeSet<String> =
            recorded.into_iter().flatten().map(resting_name).collect();
        out.extend(self.sorts.iter().cloned());
        out
    }

    /// What the lines `refs` name say, held as those lines proved it where
    /// the proof held rests on something outside `resting`: a step or a
    /// requires line rests only on what it names (`rests_on_named`), so a
    /// claim another line said too is found as the line named gave it. A
    /// proof it may rest on, a sort's among them, stays.
    pub fn named_first(
        &mut self,
        refs: &[String],
        resting: &BTreeSet<String>,
        facts: &Facts,
    ) {
        for r in refs {
            for (claim, proof) in facts.of_line(r) {
                let usable = facts
                    .proof(&claim)
                    .is_some_and(|held| rests_within(resting, &held));
                if !usable {
                    self.know(facts, claim, proof);
                }
            }
        }
    }

    /// A requires line's proof, checked against its reason and sealed: it
    /// rests only on the lines its reason cites, the step's requires lines
    /// above it, and the sorts in scope.
    pub fn discharged_by(&mut self, made: Proof, req: &Requires) -> Checked<Proof> {
        let allowed = self.reason_allows(req);
        self.rests_on_named(&made, &allowed, req.line, "the requires line")?;
        Ok(self.seal(made, &requirement(req.line)))
    }

    /// What the requires line `req` may rest on (R2), as the checker
    /// recorded it (`RestsOn::requires`): what its reason cites, the defines
    /// it reads with, the requires lines above it, and itself, as a line
    /// already proved and found again is sealed with its own name; and the
    /// sorts in scope.
    pub fn reason_allows(&self, req: &Requires) -> BTreeSet<String> {
        let recorded = self.checked.rests_on.requires.get(&req.line);
        let mut out: BTreeSet<String> =
            recorded.into_iter().flatten().map(resting_name).collect();
        out.extend(self.sorts.iter().cloned());
        out
    }

    /// A proof resting on nothing its line does not name, or a defect.
    ///
    /// `GOALS.md` decision 9: the kernel proof is derived from the text, so
    /// what it rests on is what the text says it rests on. A proof that
    /// verifies while resting on something else says nothing is wrong, and
    /// this is where that is said.
    pub fn rests_on_named(
        &self,
        proof: &Proof,
        allowed: &BTreeSet<String>,
        line: usize,
        what: &str,
    ) -> Checked<()> {
        // A letter's membership is said where the letter is introduced, and
        // every line rests on it unnamed (`introduced_membership`).
        let extra: Vec<&String> = proof
            .origin
            .iter()
            .filter(|o| !allowed.contains(*o) && !o.starts_with(MEMBERSHIP))
            .collect();
        if extra.is_empty() {
            return Ok(());
        }
        let shown: Vec<String> = extra
            .iter()
            .map(|e| match e.strip_prefix(REQUIRES) {
                Some(at) => format!("the requires line at {at}"),
                None => e.to_string(),
            })
            .collect();
        Err(self.defect(
            line,
            format!(
                "{what} rests on {}, which it does not name",
                shown.join(", ")
            ),
        ))
    }

    /// The proof, standing from here on for one thing on the page.
    pub fn seal(&mut self, proof: Proof, item: &str) -> Proof {
        Proof {
            items: proof.items,
            origin: iter::once(item.to_string()).collect(),
        }
    }

    /// The letter a step's claim says "for all" of, as the page writes it,
    /// and the kernel name it is bound to; None for any other claim. A step
    /// said of every member is proved at one, and its requires lines speak
    /// of that member by this letter.
    pub fn member_letter(&mut self, step: &Step) -> Checked<Option<(String, Rpn)>> {
        let said = step.claim.sentences();
        let [sentence] = said.as_slice() else {
            return Ok(None);
        };
        let node = self.read(sentence)?;
        let universals = &self.item_library().ctx.universals;
        if !universals.contains(&node.notation()) || !node.children()[0].is_name() {
            return Ok(None);
        }
        let said = self.term(&node)?;
        let term = self.to_term(&said);
        if term.variable().is_some() || term.label() != Some("wral") {
            return Ok(None);
        }
        let kernel = t!(self.rpn(&term.children()[1]), "cv");
        Ok(Some((node.children()[0].text().to_string(), kernel)))
    }

    /// A step's finished proof, sealed: it rests on nothing the step does
    /// not name (R1), and from here on the proof stands for the step's
    /// number.
    pub fn check_step(
        &mut self,
        proof: Proof,
        step: &Step,
        number: &str,
        block: bool,
    ) -> Checked<Proof> {
        let allowed = self.named(step, block);
        self.rests_on_named(&proof, &allowed, step.line, &format!("step {number}"))?;
        Ok(self.seal(proof, number))
    }

    /// Run `f` with the search offered only facts resting on `allowed`.
    ///
    /// The scope holds more, and a side condition answered from a line the
    /// step does not name is one R1 refuses afterwards.
    pub fn resting_on<T>(
        &mut self,
        allowed: Option<BTreeSet<String>>,
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        if self.whole_scope {
            return f(self);
        }
        let kept = mem::replace(&mut self.resting, allowed);
        let out = f(self);
        self.resting = kept;
        out
    }

    /// The page items a scope is the conjunction of.
    pub fn scope_origin(
        &mut self,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<BTreeSet<String>> {
        let mut out = BTreeSet::new();
        let mut todo = vec![scope.clone()];
        while let Some(one) = todo.pop() {
            if let Some(held) = self.held(facts, &one, scope)? {
                if !held.origin.is_empty() {
                    out.extend(held.origin.iter().cloned());
                    continue;
                }
            }
            let node = self.to_term(&one);
            if node.variable().is_none()
                && node.label() == Some("wa")
                && node.children().len() == 2
            {
                todo.extend(node.children().iter().map(|c| self.rpn(c)));
            }
        }
        Ok(out)
    }

    /// The facts a step's own `requires` lines put within reach, proved once
    /// in the order the step writes them and offered alongside what the scope
    /// holds.
    ///
    /// A requires line rests only on what its reason names (`SYNTAX.md`),
    /// and is offered only that (`reason_allows`). A line naming an item is that item
    /// cited, and citing it asks the step for its requires lines; asked while
    /// one is being proved, the answer is what that line was given, so no
    /// line below it is proved first.
    pub fn supplied(
        &mut self,
        step: Option<&Step>,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Facts> {
        let known = facts.copy();
        let Some(step) = step else {
            return Ok(known);
        };
        if !self.supplying.is_empty() {
            return Ok(known);
        }
        for r in &step.requires {
            let want = self.read_one(&r.fact)?;
            let term = self.term(&want)?;
            // A claim the scope already holds is taken as it stands only
            // where this line's own reason made that proof.
            let mut given = known.clone();
            if let Some(held) = self.held(&known, &term, scope)? {
                if held.origin.contains(&requirement(r.line)) {
                    continue;
                }
                if !self.rests_on_lines(r) {
                    // The claim however it is spelt: each fact with its
                    // standard form is the claim. A line the reason cites
                    // that says it is still that line, as the scope carries
                    // it (`filtered_claims`).
                    let key = self.fact_key(&term);
                    let same = known.under(&key);
                    given = known.filtered_claims(|k, _| !same.iter().any(|s| s == k));
                }
            }
            let others = step_requires(step);
            let apart = |v: &Proof| !v.origin.iter().any(|o| others.contains(o));
            let resting = self.reason_allows(r);
            // Only what the line may rest on is offered (R2): a claim the
            // scope holds otherwise, as H9's "not (C is on line AB)" is "not
            // (A is on line CB)" with its points reordered, would be found
            // before the reason and then refused for resting on H9.
            let given = given.filtered(|_, v| apart(v) && rests_within(&resting, v));
            self.named_first(r.refs(), &resting, &given);
            let written = self.written.clone();
            self.written = self.written.filtered(apart);
            self.supplying.insert(term.clone());
            let made = self.side(&want, r, scope, &given, Some(step));
            self.supplying.shift_remove(&term);
            self.written = written;
            let made = match made? {
                Built(p) => self.discharged_by(p, r)?,
                Declined(d) => panic!(
                    "the requires line at {} declined where it is proved: {}",
                    r.line,
                    self.say(&d)
                ),
            };
            self.made_under(requirement(r.line), scope, &term, &made);
            // Turned as well: a line of the scope saying it held it both
            // ways round, and the step takes this line's proof either way.
            self.know_turned(&known, &term, &made, scope);
            // What the line's membership implies is the line's too, proved
            // last, so that the step takes it over a line of the scope that
            // says the same: |A| ∈ ℂ from `requires |A| ∈ ℝ`, not from a
            // line saying |A| ∈ ℕ that the step does not name.
            let implied = self.implied(&term, &made, scope, &known)?;
            for (said, proof) in implied.entries() {
                self.know(&known, said, proof);
            }
            // A line saying several sentences says each of them, as a line
            // the step cites does.
            self.know_conjuncts(&known, &term, &made, scope);
            // A line in scope under the record's name for it, where the
            // record places a fact the step's citation takes.
            let line = Line::new(term.clone(), made.clone(), vec![want.clone()]);
            self.lines.set(requirement(r.line), line);
            self.know(&known, term, made);
        }
        Ok(known)
    }

    /// Keeps the proof of the requires line `name` under `scope`, replacing
    /// one made under the same scope before.
    fn made_under(&mut self, name: String, scope: &Rpn, claim: &Rpn, proof: &Proof) {
        let made = RequiresMade {
            scope: scope.clone(),
            claim: claim.clone(),
            proof: proof.clone(),
        };
        let kept = self.requires_made.entry(name).or_default();
        kept.retain(|m| m.scope != *scope);
        kept.push(made);
    }

    /// `proof` of `claim` under `scope`, with every requires line of `step`
    /// it does not rest on put into it: the line proved beside the claim
    /// (`jca`) and set aside again (`simprd`). The kernel then checks each
    /// line the page writes, where the step's lemma needs no such fact, as
    /// `breqtrrd` takes `a ≤ b` and `c = b` to `a ≤ c` with no membership.
    pub fn tied(
        &mut self,
        proof: Proof,
        claim: &Rpn,
        scope: &Rpn,
        step: &Step,
    ) -> Proof {
        let mut out = proof;
        for r in &step.requires {
            let name = requirement(r.line);
            if out.origin.contains(&name) {
                continue;
            }
            let Some(made) = self
                .requires_made
                .get(&name)
                .and_then(|all| all.iter().find(|m| m.scope == *scope))
                .cloned()
            else {
                continue;
            };
            let both = pf!(self.b; scope, made.claim, claim, made.proof, out, "jca");
            out = pf!(self.b; scope, made.claim, claim, both, "simprd");
        }
        out
    }

    /// Whether a `requires` line's reason is the lines it cites: `from H1`
    /// is, and so is a definition the database gives no target for, which the
    /// notation folds into the line it is unfolded at.
    pub fn rests_on_lines(&self, req: &Requires) -> bool {
        if req.is_lines() {
            return true;
        }
        let Ok(Head::Item { cited, .. }) = req.by().map(|by| &by.head) else {
            return false;
        };
        let full = self.thm.names.full(cited);
        // A definition with no lemma, or whose lemma is `biid`, says one
        // formula two ways: its notations' targets make the sides the same,
        // so it is unfolded where a line says it.
        match self.items.get(&full) {
            Some(Item::Record(r)) => {
                let clauses = targets::clauses(r);
                r.kind.unfolds() && (clauses.is_empty() || clauses == ["biid"])
            }
            _ => false,
        }
    }

    /// What a line said of every member of a set says at a member the facts
    /// place in that set, taken apart as the line itself is: `requires s(x) ∈
    /// ℕ₀: from 5`, where line 5 says for all x ∈ ℚ, s(x) ∈ ℕ₀ and more, at x
    /// ∈ ℚ. None where no member gives `term`.
    fn part_at_a_member(
        &mut self,
        said: &Rpn,
        whole: &Proof,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let line = self.to_term(said);
        let (body, letter, domain) = (
            line.children()[0].clone(),
            self.rpn(&line.children()[1]),
            self.rpn(&line.children()[2]),
        );
        let mark = t!(letter, "cv");
        for (member, inside) in facts.entries() {
            let m = self.to_term(&member);
            if m.variable().is_some()
                || m.label() != Some("wcel")
                || self.rpn(&m.children()[1]) != domain
            {
                continue;
            }
            let at = self.rpn(&m.children()[0]);
            // A membership the page says once is taken from where it says
            // it, so the line rests on no let it does not name.
            let inside = match self.said_once_proof(&m, scope, facts)? {
                Built(p) => p,
                Declined(_) => inside,
            };
            let taken = (said, whole, &body, &mark);
            if let Some(found) = self.taken_at(taken, &at, inside, term, scope)? {
                return Ok(Some(found));
            }
        }
        // A member no fact puts in the line's set as written, which is in it
        // by the table or by closure: m ∈ ℕ is in ℕ₀, and so is m + 1
        // (`within`); or a membership the page says once, x ∈ ℝ of a block
        // letting x ∈ [0, 1]. The member is what the line's body, matched
        // against `term`, has in the letter's place, as the checker reads it.
        let Some(at) = member_giving(&body, &self.to_term(&mark), &self.to_term(term))
        else {
            return Ok(None);
        };
        let at = self.rpn(&at);
        let inside = match self.within(&at, &domain, scope, facts, 3)? {
            Built(p) => p,
            Declined(_) => {
                let member = self.to_term(&t!(&at, &domain, "wcel"));
                match self.said_once_proof(&member, scope, facts)? {
                    Built(p) => p,
                    Declined(_) => return Ok(None),
                }
            }
        };
        self.taken_at((said, whole, &body, &mark), &at, inside, term, scope)
    }

    /// `term` from the line `said`, proved by `whole`, taken at the member
    /// `at`, which `inside` puts in its set: the line's body with `at` for
    /// the letter `mark`, taken apart. None where `term` is no part of it.
    fn taken_at(
        &mut self,
        (said, whole, body, mark): (&Rpn, &Proof, &Term, &Rpn),
        at: &Rpn,
        inside: Proof,
        term: &Rpn,
        scope: &Rpn,
    ) -> Checked<Option<Proof>> {
        let line = self.to_term(said);
        let member = t!(at, self.rpn(&line.children()[2]), "wcel");
        let instance = self.rpn(&self.restated(body, mark, at));
        let held = Facts::new();
        self.know(&held, said.clone(), whole.clone());
        self.know(&held, member.clone(), inside.clone());
        // The line read at the member, `rspcv`: the one line and the one
        // membership, nothing looked for.
        let line = Held { said, proof: whole };
        let at = Held {
            said: &member,
            proof: &inside,
        };
        let Some(p) = self.read_at_member(line, at, &instance, scope, &held)? else {
            return Ok(None);
        };
        let parts = Facts::new();
        self.know(&parts, instance.clone(), p.clone());
        self.unpack_all(&instance, &p, scope, &parts);
        self.held(&parts, term, scope)
    }

    /// A "for all" over a set inside the one a line's "for all" is over: a
    /// line said of every member of a set says it of every member of a set
    /// inside that one (`SYNTAX.md`). Each member of the claim's set is
    /// fixed, shown a member of the line's (`within`, by the table the
    /// checker reads), and the line taken at it (`part_at_a_member`).
    fn narrowed(
        &mut self,
        said: &Rpn,
        whole: &Proof,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let want = self.to_term(term);
        if want.label() != Some("wral") {
            return Ok(Route::no("the claim is not \"for all\""));
        }
        let domain = self.rpn(&self.to_term(said).children()[2]);
        let over = want.children()[2].clone();
        if self.rpn(&over) == domain {
            return Ok(Route::no("the claim is over the line's own set"));
        }
        let held = facts.copy();
        self.know(&held, said.clone(), whole.clone());
        let (body, variable) = (want.children()[0].clone(), want.children()[1].clone());
        let over_rpn = self.rpn(&over);
        self.for_every(
            scope,
            &held,
            &body,
            &variable,
            &over,
            &mut |me, claim, inner, lifted| {
                // The member `for_every` fixed, under whatever letter it chose.
                let fixed = lifted.entries().into_iter().find_map(|(k, _)| {
                    let m = me.to_term(&k);
                    (m.label() == Some("wcel")
                        && m.children()[0].label() == Some("cv")
                        && me.rpn(&m.children()[1]) == over_rpn)
                        .then(|| me.rpn(&m.children()[0]))
                });
                let Some(at) = fixed else {
                    return Ok(Route::no("no member of the claim's set is fixed"));
                };
                let inside = take!(me.within(&at, &domain, inner, lifted, 3)?);
                let Some(line) = me.held(lifted, said, inner)? else {
                    return Ok(Route::no(
                        "the line does not hold where the member is fixed",
                    ));
                };
                let there = lifted.copy();
                me.know(&there, t!(at, domain, "wcel"), inside);
                let claim = me.rpn(claim);
                match me.part_at_a_member(said, &line, &claim, inner, &there)? {
                    Some(p) => Ok(Built(p)),
                    None => {
                        Ok(Route::no("the line taken at the member is not the claim"))
                    }
                }
            },
            false,
        )
    }

    /// What the lines a `requires` line on `line` names give it, as the
    /// checker recorded (`recorded_requires`); a decline where the record
    /// names nothing that does, which the routes after it are asked.
    pub fn unfolded_at(
        &mut self,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        line: usize,
    ) -> Checked<Route<Proof>> {
        Ok(self
            .recorded_requires(line, term, scope, facts)?
            .unwrap_or_else(|| Route::no("the record names no line that gives it")))
    }

    /// What the record says of the requires line on `line`
    /// (`CheckedTheorem::restated`) made the proof of `term`: the line that
    /// states it, read there (`placed_proof`), or its "for all" read at the
    /// member or over a set inside its own (`line_for_all`); a membership
    /// said once, built as one; or a function's value in a number system
    /// from the function's type and its argument's membership, each on its
    /// line (`SuppliedBy::Through`), by `function_value` over those two.
    /// None where the record names none of these, or it does not give it.
    fn recorded_requires(
        &mut self,
        line: usize,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Route<Proof>>> {
        let lines = self.lines.clone();
        let by = match self.checked.restated.get(&line).cloned() {
            None => return Ok(None),
            Some(
                Restated::Stated { at, meeting }
                | Restated::UnderClaim { at, meeting, .. },
            ) => {
                // What the line says, and what rests on it alone: the domain
                // an obtain on it put in the scope.
                let held = self.line_supplies(&at.line, scope, facts, &lines)?;
                for (said, proof) in facts.entries() {
                    if rests_on_only(&proof, &at.line) {
                        self.know_default(&held, said, proof);
                    }
                }
                if let Some(p) =
                    self.placed_proof(&at, meeting.as_ref(), term, &held, scope, facts)?
                {
                    return Ok(Some(Built(p)));
                }
                return self.line_for_all(&at, term, false, scope, facts);
            }
            // A "for all" a line says over a set holding the requires line's.
            Some(Restated::Narrowed { at, .. }) => {
                return self.line_for_all(&at, term, true, scope, facts);
            }
            Some(Restated::Lines(by)) => by,
        };
        // A membership the page says once, on a `let` line or by the walk
        // from one (`SuppliedBy::SaidOnce`, `Walked`): `k + 1 ∈ ℕ₀` of a k
        // in ℕ₀, built as any membership said once is.
        if let SuppliedBy::SaidOnce(_) | SuppliedBy::Walked(_) = &by {
            return Ok(
                match self.said_once_proof(&self.to_term(term), scope, facts)? {
                    Built(p) => Some(Built(p)),
                    Declined(_) => None,
                },
            );
        }
        let SuppliedBy::Through { carrier, member } = by else {
            return Ok(None);
        };
        self.through_proof(&carrier, &member, term, scope, facts)
    }

    /// ( scope -> term ) for a membership a function's type or a subset
    /// carries (`SuppliedBy::Through`), from the two facts the record names:
    /// the carrier and the member's membership; None where the record's
    /// facts do not give it.
    pub(in crate::metamath) fn through_proof(
        &mut self,
        carrier: &SuppliedBy,
        member: &SuppliedBy,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Route<Proof>>> {
        let wanted = self.to_term(term);
        if wanted.label() == Some("wcel") && wanted.children().len() == 2 {
            let typed = self.through_type(carrier, member, &wanted, scope, facts)?;
            if typed.is_some() {
                return Ok(typed);
            }
        }
        // A "for all" the carrier's line says of each member: `for all k ∈
        // ℕ₀, F(k) ∈ ℝ` at m, or `for all x ∈ ℝ, 1 + x² > 0` at x.
        match carrier {
            SuppliedBy::Line(at) => self.line_for_all(at, term, false, scope, facts),
            _ => Ok(None),
        }
    }

    /// `through_proof` for a membership `wanted`, by a function's type or a
    /// subset the record names; None where neither gives it.
    fn through_type(
        &mut self,
        carrier: &SuppliedBy,
        member: &SuppliedBy,
        wanted: &Term,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Route<Proof>>> {
        let lines = self.lines.clone();
        let (value, system) = (
            self.rpn(&wanted.children()[0]),
            self.rpn(&wanted.children()[1]),
        );
        // The two facts the record names: a line's as the line says it; a
        // membership the page says once, or walks to from one, built as a
        // said-once membership is, which a requires line may rest on without
        // naming the `let` line. The carrier is a function's type, read at
        // the member's point (`value_by_type`), or a subset, which puts the
        // member in the larger set (`sseldd`).
        // The record names the two facts without saying which is the type:
        // each is tried as the carrier.
        let carried = self.through_fact(carrier, scope, facts, &lines)?;
        let placed = self.through_fact(member, scope, facts, &lines)?;
        if let (Some(first), Some(second)) = (carried, placed) {
            for (typed, inside) in [(&first, &second), (&second, &first)] {
                let (typed_said, typed_proof) = self.as_function_type(typed, scope);
                let given = TypedAt {
                    typed: Held {
                        said: &typed_said,
                        proof: &typed_proof,
                    },
                    inside: Held {
                        said: &inside.0,
                        proof: &inside.1,
                    },
                };
                if let Some(p) =
                    self.value_by_type(&value, given, &system, scope, facts)?
                {
                    return Ok(Some(Built(p)));
                }
                if let Some(p) =
                    self.member_through_subset(&value, given, &system, scope)?
                {
                    return Ok(Some(Built(p)));
                }
            }
        }
        Ok(None)
    }

    /// ( scope -> fact ) for one of the two facts a `Through` names: a line's
    /// as the line says it (`line_fact`), a membership the page says once,
    /// as a hypothesis's is (`said_once_supplied`), one it walks to
    /// (`said_once_proof`), or the member a claim's "for all" gives. None for
    /// another kind of place, or where it does not build.
    fn through_fact(
        &mut self,
        by: &SuppliedBy,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Option<(Rpn, Proof)>> {
        match by {
            // A function's type a line writes is kept among the step's facts,
            // as each step types its functions, and not in the line's claim
            // (`supplied_proof`); one the line gives a narrower codomain is
            // that type widened (`type_widened`), g : ℝ → ℝ of g : ℝ → ℤ.
            SuppliedBy::Line(at) => {
                let said = self.recorded_statement(at)?;
                if self.to_term(&said).label() == Some("wf") {
                    let proof = match at.implied {
                        Some(Implication::WiderCodomain) => {
                            self.type_widened(&said, facts, scope)
                        }
                        _ => self.held(facts, &said, scope)?,
                    };
                    return Ok(proof.map(|p| (said, p)));
                }
                self.line_fact(at, scope, facts, lines)
            }
            SuppliedBy::SaidOnce(at) => {
                let said = self.term(&at.written)?;
                Ok(self
                    .said_once_supplied(&said, scope, facts)?
                    .map(|p| (said, p)))
            }
            SuppliedBy::Walked(walked) => {
                let said = self.term(&walked.fact)?;
                Ok(self
                    .said_once_proof(&self.to_term(&said), scope, facts)?
                    .built()
                    .map(|proof| (said, proof)))
            }
            // The member the claim's "for all" gives, held where the claim
            // is read at it.
            SuppliedBy::Bound { .. } => {
                let Some(member) = self.member.clone() else {
                    return Ok(None);
                };
                Ok(self.held(facts, &member, scope)?.map(|p| (member, p)))
            }
            _ => Ok(None),
        }
    }

    /// A fact read as the function's type it writes: `F : A -1-1-> B`,
    /// `F : A -onto-> B` and `F : A -1-1-onto-> B` as `F : A --> B`, by the
    /// lemma `rules::TYPED_BY` names; any other fact as it stands.
    pub(in crate::metamath) fn as_function_type(
        &mut self,
        fact: &(Rpn, Proof),
        scope: &Rpn,
    ) -> (Rpn, Proof) {
        let (said, proof) = fact;
        let term = self.to_term(said);
        let lemma = match term.label() {
            Some("wf1") => "f1f",
            Some("wfo") => "fof",
            Some("wf1o") => "f1of",
            _ => return fact.clone(),
        };
        let [domain, codomain, f] = term.children() else {
            return fact.clone();
        };
        let (domain, codomain, f) = (self.rpn(domain), self.rpn(codomain), self.rpn(f));
        let typed = t!(&domain, &codomain, &f, "wf");
        let law = self.b.ap(
            lemma,
            &crate::binds! {"F" => &f, "A" => &domain, "B" => &codomain},
            &[],
        );
        let made = pf!(self.b; scope, said, typed, proof, law, "syl");
        (typed, made)
    }

    /// ( scope -> value ∈ system ) from `given` read as a subset and a member
    /// of it: A ⊆ B, or A ∈ 𝒫B (`subset_said`), and value ∈ A, by `sseldd`,
    /// carried to `system` (`value_carried`). None where the carrier is no
    /// subset or the member is of another set or term.
    fn member_through_subset(
        &mut self,
        value: &Rpn,
        given: TypedAt<'_>,
        system: &Rpn,
        scope: &Rpn,
    ) -> Checked<Option<Proof>> {
        let Some(Subset {
            part,
            whole,
            inside,
        }) = self.subset_said(given.typed.said, given.typed.proof, scope)
        else {
            return Ok(None);
        };
        if *given.inside.said != t!(value, &part, "wcel") {
            return Ok(None);
        }
        let made = pf!(self.b; scope, part, whole, value, inside, given.inside.proof, "sseldd");
        self.value_carried(value, &whole, system, made, scope)
    }

    /// ( scope -> term ) from the "for all" the checker placed in a line
    /// (`at`), read at the member `term` is of (`part_at_a_member`), or,
    /// where the checker met it over a set inside its own (`narrowed`, as
    /// `Supplied::narrowed` and `Restated::Narrowed` record), over that set;
    /// None where the line says no "for all" there or the reading does not
    /// give it.
    pub(in crate::metamath) fn line_for_all(
        &mut self,
        at: &FirstAt,
        term: &Rpn,
        narrowed: bool,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Route<Proof>>> {
        let lines = self.lines.clone();
        let Some((said, whole)) = self.line_fact(at, scope, facts, &lines)? else {
            return Ok(None);
        };
        if self.to_term(&said).label() != Some("wral") {
            return Ok(None);
        }
        if !narrowed {
            return Ok(self
                .part_at_a_member(&said, &whole, term, scope, facts)?
                .map(Built));
        }
        Ok(self
            .narrowed(&said, &whole, term, scope, facts)?
            .built()
            .map(Built))
    }

    /// A proof of what one `requires` line asks for.
    ///
    /// While the line is proved, what it cites is what may be carried without
    /// a search, and what the search is offered is what the line may rest on.
    pub fn side(
        &mut self,
        want: &Node,
        req: &Requires,
        scope: &Rpn,
        facts: &Facts,
        step: Option<&Step>,
    ) -> Checked<Route<Proof>> {
        let allowed = step.map(|_| self.reason_allows(req));
        self.resting_on(allowed, |me| {
            let named = me.in_hand(facts);
            me.by_its_reason(want, Some(req), scope, &named, step)
        })
    }

    /// `F : A --> C` where the facts give F a number system inside C for its
    /// codomain, F : A --> B: by `fssd` and the inclusion `rules::INSIDE`
    /// says of B and C.
    fn wider_type(
        &mut self,
        typed: &Term,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let kids = typed.children();
        let (domain, codomain, f) =
            (self.rpn(&kids[0]), self.rpn(&kids[1]), self.rpn(&kids[2]));
        let Some(big) = codomain.alone() else {
            return Ok(self.no("a codomain that is no number system", &[&codomain]));
        };
        for inside in rules::INSIDE.iter().filter(|i| i.big == big) {
            let small = t!(inside.small);
            let narrower = t!(&domain, &small, &f, "wf");
            let Some(held) = self.held(facts, &narrower, scope)? else {
                continue;
            };
            let closed = self.b.ap(inside.lemma, &crate::binds! {}, &[]);
            let within =
                pf!(self.b; t!(&small, &codomain, "wss"), scope, closed, "a1i");
            let wider = self.b.ap(
                rules::WIDER_TYPE,
                &crate::binds! {"ph" => scope, "A" => &domain, "B" => &small, "C" => &codomain, "F" => &f},
                &[&held, &within],
            );
            return Ok(Built(wider));
        }
        Ok(self.no("no line giving a narrower codomain", &[&self.rpn(typed)]))
    }

    /// `side`, with what the line cites in hand, and the parts its lines
    /// hold and it divides by as the checker recorded them for the line's
    /// own reason (`reason_held`, `reason_divided`), not the step's, which
    /// counts the line among its facts.
    fn by_its_reason(
        &mut self,
        want: &Node,
        req: Option<&Requires>,
        scope: &Rpn,
        facts: &Facts,
        step: Option<&Step>,
    ) -> Checked<Route<Proof>> {
        let Some(Ok(by)) = req.map(|r| &r.by) else {
            return self.by_its_reason_held(want, req, scope, facts, step);
        };
        self.holding_reason(by.line, |me| {
            me.by_its_reason_held(want, req, scope, facts, step)
        })
    }

    /// `by_its_reason`, with the line's held parts held.
    fn by_its_reason_held(
        &mut self,
        want: &Node,
        req: Option<&Requires>,
        scope: &Rpn,
        facts: &Facts,
        step: Option<&Step>,
    ) -> Checked<Route<Proof>> {
        let how = req.map_or("", |r| r.how.as_str());
        let term = self.term(want)?;
        let refs: Vec<String> = req.map_or(Vec::new(), |r| r.refs().to_vec());
        // A define gives its function on the domain it names, which is proved
        // as it is for a step citing the define.
        let whole = self.to_term(&term);
        // The theorem's own defines, and those above it in its file or
        // imported, by the label each is held under (`outside_label`).
        let outside: Vec<String> = self
            .visible_outside()
            .into_iter()
            .map(|v| self.outside_label(&v.name, &v.define, v.scope))
            .collect();
        let defines = || {
            refs.iter().all(|r| {
                self.thm.defines.iter().any(|d| &d.label == r) || outside.contains(r)
            })
        };
        if whole.label() == Some("wfn") && refs.len() == 1 && defines() {
            return match self.define_on(&whole, scope, facts)? {
                Built(p) => Ok(Built(p)),
                Declined(d) => Err(self.defect(
                    self.at,
                    format!(
                        "{} does not give {}: {}",
                        str::trim(how),
                        self.render(&term),
                        self.say(&d)
                    ),
                )),
            };
        }
        // Read from the lines it cites before the scope is asked, since the
        // scope may hold the same claim for another reason.
        if req.is_some_and(|r| self.rests_on_lines(r)) {
            // The line, or the lines together, the checker recorded as giving
            // the fact (`unfolded_at`).
            if let Some(r) = req {
                if let Built(p) = self.unfolded_at(&term, scope, facts, r.line)? {
                    return Ok(Built(p));
                }
            }
            // A membership the lines give together is built from them as
            // `membership` builds one, which the checker reads a bare `from`
            // as giving: (k + 1)! ∈ ℝ from k! ∈ ℕ and (k + 1)! = k!·(k + 1),
            // c·gcd(a, b) ∈ ℤ from gcd(a, b) ∈ ℕ. What it may rest on is
            // the line's reason, as `side` offers it.
            //
            // A function's type is given with every wider codomain
            // (`SYNTAX.md`): h : X → ℝ from a line saying h : X → ℕ.
            if whole.variable().is_none() && whole.label() == Some("wf") {
                if let Built(p) = self.wider_type(&whole, scope, facts)? {
                    return Ok(Built(p));
                }
            }
            let in_system = whole.variable().is_none()
                && whole.label() == Some("wcel")
                && lookup(
                    rules::SYSTEMS,
                    self.rpn(&whole.children()[1]).alone().unwrap_or_default(),
                )
                .is_some();
            let built = match in_system {
                true => self.member_of(&whole, scope, facts, step)?,
                false => self.no("not a membership in a number system", &[]),
            };
            return match built {
                Built(p) => Ok(Built(p)),
                Declined(_) => Err(self.defect(
                    self.at,
                    format!(
                        "{} does not reach {}, which this line claims it supplies",
                        str::trim(how),
                        self.render(&term)
                    ),
                )),
            };
        }
        if let Some(p) = self.held(facts, &term, scope)? {
            return Ok(Built(p));
        }
        // A reason that is a method or an item is proved as the step it would
        // be, by the route a numbered step takes (`as_a_step`): a requires
        // line and a step have one way of being proved.
        if let (Some(step), Some(req)) = (step, req) {
            let what = format!(
                "the requires line {} of {}",
                str::trim(req.fact.text()),
                step.called()
            );
            if let Built(p) = self.as_a_step(step, req, &what, scope, facts)? {
                return Ok(Built(p));
            }
        }
        // What no route reaches is a defect naming the line; nothing is taken
        // in its place.
        Err(self.defect(
            self.at,
            format!(
                "{} does not reach {}, which this line claims it supplies",
                str::trim(how),
                self.render(&term)
            ),
        ))
    }

    /// The `requires` line that supplies one side condition.
    ///
    /// A lemma can ask for more than the text writes: only the side a reader
    /// could doubt is written down, and what no line supplies is settled from
    /// the term.
    pub fn required(
        &mut self,
        step: &Step,
        goal: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Proof> {
        let mut written: BTreeSet<Rpn> = BTreeSet::new();
        for r in &step.requires {
            let node = self.read_one(&r.fact)?;
            written.insert(self.term(&node)?);
        }
        // The scope's copy of a claim is taken only where no line of the step
        // writes it, and a membership the page says once is taken from where
        // it says it.
        if !written.contains(goal) {
            if let Built(p) = self.said_once_proof(&self.to_term(goal), scope, facts)? {
                return Ok(p);
            }
            if let Some(p) = self.held(facts, goal, scope)? {
                return Ok(p);
            }
        }
        // A lemma may ask its side conditions as one conjunction where the
        // text writes a line each, and a conjunction the lines do name
        // between them is answered a part at a time.
        let whole = self.to_term(goal);
        if whole
            .children()
            .iter()
            .any(|one| written.contains(&self.rpn(one)))
        {
            let joined = self.conjoined(&whole, scope, &mut |me, one| {
                let part = me.rpn(one);
                me.required(step, &part, scope, facts).map(Built)
            })?;
            match joined {
                Some(Declined(d)) => return Err(self.defect(self.at, self.say(&d))),
                Some(Built(p)) => return Ok(p),
                None => {}
            }
        }
        for r in &step.requires {
            let node = self.read_one(&r.fact)?;
            if self.term(&node)? == *goal {
                // The line proved once already, by its own reason, where the
                // step's requires lines were supplied: that proof is the line.
                let origin = requirement(r.line);
                if let Some(p) = self.requirement_proved(goal, &origin, scope, facts)? {
                    return Ok(p);
                }
                // `side` is where a line is discharged by what it names, so
                // it is given `how` as well as the claim.
                let resting = self.reason_allows(r);
                let named = within(facts, &resting);
                self.named_first(r.refs(), &resting, &named);
                return match self.side(&node, r, scope, &named, Some(step))? {
                    Built(made) => self.discharged_by(made, r),
                    Declined(d) => Err(self.defect(
                        self.at,
                        format!(
                            "the requires line for {} is justified by {}, which does not reach it: {}",
                            self.render(goal),
                            r.how,
                            self.say(&d)
                        ),
                    )),
                };
            }
        }
        // A `requires` line that is not there is the text's to fix, so this
        // one is a defect.
        match self.settle(&self.to_term(goal), scope, facts, 3)? {
            Built(p) => Ok(p),
            Declined(_) => Err(self.defect(
                self.at,
                format!("no requires line for {}", self.render(goal)),
            )),
        }
    }
}
