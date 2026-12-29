//! Introduced memberships, intervals and function values.

use super::*;
use crate::checker::record::{HeldByLines, IntervalEnds, Shown};
use crate::citing;
use crate::metamath::matcher::Held;
use crate::metamath::state::LetSet;
use crate::rules::System;

/// A function's type and its point's membership of the domain, each with
/// its proof (`Elaborator::value_by_type`): F : A --> B and x ∈ A.
#[derive(Clone, Copy)]
pub(in crate::metamath) struct TypedAt<'a> {
    pub typed: Held<'a>,
    pub inside: Held<'a>,
}

/// A letter's membership of a range, as `Elaborator::range_member` finds
/// it held.
pub(in crate::metamath) struct RangeMember {
    /// `k e. ( M ... N )`.
    pub member: Rpn,
    /// M, the range's start.
    pub start: Rpn,
    /// Its proof under the scope.
    pub proof: Proof,
}

/// What the checker recorded of a page letter in scope
/// (`Elaborator::recorded_letter`).
#[derive(Clone, Copy)]
pub(in crate::metamath) enum RecordedLetter {
    /// Introduced in this number system, or the narrower a later line puts
    /// it in.
    Number(System),
    /// Introduced as a point, which set.mm encodes as a complex number.
    Point,
}

/// Which of the record's entries the said-once walk takes a part it does
/// not take apart by (`Elaborator::recorded_hold`), as the checker's walk
/// takes them in turn (`membership::shown`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::metamath) enum Holds {
    /// A line stating it.
    Stated,
    /// A line stating it, a cited equation putting it beside a term that is
    /// in the system, or a row of the closure.
    Any,
}

impl<'a> Elaborator<'a> {
    /// `said ∈ system` as the page says it once (`READERS.md`, membership said
    /// once), or a decline. Whether and why is `citing::reason`'s, the rule
    /// the checker reads too: a line the step names stating it; a numeral; a
    /// letter in the number system its introducing line names, carried up
    /// `WITHIN`; a sum said once; a distance between two points, in ℝ or ℂ;
    /// an angle at three points, in ℝ or ℂ, from the lines in scope saying
    /// they differ (`angle_within`); a sine, cosine or exponential of a real
    /// argument, in ℝ or ℂ; or a term built from those by +, −, ·,
    /// negation, a power to a numeral or to a letter in ℕ or ℕ₀, and a
    /// quotient whose divisor's `≠ 0` the step writes. What is built here is
    /// the proof of the reason it gives. A letter's membership is sealed as
    /// `membership@<letter>`, which a step rests on without naming it, as it
    /// does a sort; nothing but a membership in a number system is ever proved
    /// from it, since only this route reads it.
    pub fn introduced_membership(
        &mut self,
        said: &Rpn,
        system: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let Some(within) = system.alone().and_then(System::of_label) else {
            return Ok(Route::no("not a number system"));
        };
        if self.beyond_once > 0 {
            return Ok(Route::no("a part of a fact the page writes"));
        }
        // Whether and why is the rule both tools read (`citing::reason`);
        // what is built here is the proof of the reason it gives.
        let term = self.to_term(said);
        // As the checker derives it (`membership::shown`): the walk with
        // only stated lines for the parts it takes as they stand, then with
        // cited equations as well.
        let mut found = None;
        for holds in [Holds::Stated, Holds::Any] {
            let mut ask = BuildOnce {
                me: self,
                scope,
                facts,
                holds,
                problem: None,
            };
            let reason = citing::reason(&mut ask, &term, within);
            if let Some(problem) = ask.problem {
                return Err(problem);
            }
            if let Some(reason) = reason {
                found = Some((reason, holds));
                break;
            }
        }
        let Some((reason, holds)) = found else {
            return Ok(Route::no(
                "not a numeral, an introduced letter, or built from them",
            ));
        };
        match reason {
            OnceReason::Numeral => {
                let goal = self.to_term(&t!(said, system, "wcel"));
                self.numeral_within(&goal, scope, facts)
            }
            OnceReason::Letter => {
                let (letter, let_set) = self
                    .introduced_in(said)
                    .expect("a letter the walk found introduced");
                self.letter_within(said, &letter, &let_set.set, system, scope, facts)
            }
            OnceReason::Real => self.real_within(&term, system, scope, facts),
            OnceReason::Distance => self.distance_within(&term, system, scope, facts),
            OnceReason::Angle => self.angle_within(&term, system, scope, facts),
            // The argument is real by the reason given, and the sine, cosine
            // or exponential of a real number is real.
            OnceReason::Applied(_) => {
                let argument = self.rpn(&term.children()[0]);
                let real = take!(self.introduced_membership(
                    &argument,
                    &t!("cr"),
                    scope,
                    facts
                )?);
                self.applied_within(&term, &real, system, scope)
            }
            // N − k of a k held in {M, …, N} is in ℕ₀ (`fznn0sub`), carried
            // to `system`.
            OnceReason::RangeEnd => {
                let (n, k) =
                    (self.rpn(&term.children()[0]), self.rpn(&term.children()[1]));
                let Some(range) = self.range_member(&k, &n, scope, facts)? else {
                    return Ok(Route::no("no line holds the letter in the range"));
                };
                let law = self.b.ap(
                    "fznn0sub",
                    &binds! {"K" => &k, "M" => &range.start, "N" => &n},
                    &[],
                );
                let whole = t!(said, "cn0", "wcel");
                let made =
                    pf!(self.b; scope, range.member, whole, range.proof, law, "syl");
                self.carried_within(said, "cn0", system, made, scope)
            }
            // n! of an n in ℕ₀ is in ℕ (`faccld`), carried to `system`.
            OnceReason::Factorial(_) => {
                let n = self.rpn(&term.children()[0]);
                let whole =
                    take!(self.introduced_membership(&n, &t!("cn0"), scope, facts)?);
                let made =
                    self.b
                        .ap("faccld", &binds! {"ph" => scope, "N" => &n}, &[&whole]);
                self.carried_within(said, "cn", system, made, scope)
            }
            // |x| of an integer is in ℕ₀ (`nn0abscl`), and of a complex
            // number in ℝ (`abscld`), carried to `system`.
            OnceReason::Absolute { within, .. } => {
                let x = self.rpn(&term.children()[0]);
                if within == System::Z {
                    let integer = take!(self.introduced_membership(
                        &x,
                        &t!("cz"),
                        scope,
                        facts
                    )?);
                    let law = self.b.ap("nn0abscl", &binds! {"A" => &x}, &[]);
                    let made = self.b.ap(
                        "syl",
                        &binds! {"ph" => scope, "ps" => t!(&x, "cz", "wcel"),
                        "ch" => t!(said, "cn0", "wcel")},
                        &[&integer, &law],
                    );
                    self.carried_within(said, "cn0", system, made, scope)
                } else {
                    let complex = take!(self.introduced_membership(
                        &x,
                        &t!("cc"),
                        scope,
                        facts
                    )?);
                    let made = self.b.ap(
                        "abscld",
                        &binds! {"ph" => scope, "A" => &x},
                        &[&complex],
                    );
                    self.carried_within(said, "cr", system, made, scope)
                }
            }
            // conj(z) of a complex z is complex (`cjcld`).
            OnceReason::Conjugate(_) => {
                let z = self.rpn(&term.children()[0]);
                let complex =
                    take!(self.introduced_membership(&z, &t!("cc"), scope, facts)?);
                let made =
                    self.b
                        .ap("cjcld", &binds! {"ph" => scope, "A" => &z}, &[&complex]);
                self.carried_within(said, "cc", system, made, scope)
            }
            // A part that a line the step names puts in a number system is
            // a number there, carried up to `system`: N(n) + 1 ∈ ℝ where a
            // line says N(n) ∈ ℝ.
            OnceReason::Stated => {
                let found = match self.reads_record(&term) {
                    true => {
                        self.recorded_within(said, within, holds, system, scope, facts)?
                    }
                    false => self.stated_within(said, system, scope, facts)?,
                };
                match found {
                    Some(found) => Ok(Built(found)),
                    None => Ok(Route::no("no line the step names states it")),
                }
            }
            // A sum said once by its terms is in ℝ or ℂ by the sum's lemma,
            // its terms read from the scope at each index.
            OnceReason::Sum => self.summed(&term, system, scope, facts, None),
            // A divisor's `≠ 0` is the page's, from what the step names.
            OnceReason::Built(_) => {
                let named = facts.clone();
                self.built(
                    said,
                    system,
                    scope,
                    &mut |me, part, into| {
                        me.introduced_membership(part, into, scope, facts)
                    },
                    Some(&mut |me, divisor| me.divisor_written(divisor, scope, &named)),
                )
            }
        }
    }

    /// Keep, for each letter let into a set and not yet kept, its membership
    /// as `facts` hold it under `scope`, the scope its line opens: what
    /// `introduced_held` carries to any scope inside it.
    pub fn note_introduced(&mut self, scope: &Rpn, facts: &Facts) -> Checked<()> {
        // A point is a complex number in set.mm, which its `let` line says;
        // a distance between two points is real by that (`distance_within`).
        let points = self
            .sorts_now
            .iter()
            .filter(|(_, sort)| sort.is("point"))
            .map(|(letter, _)| (letter.to_string(), t!("cc")));
        let letters: Vec<(String, Rpn)> = self
            .sets
            .iter()
            .map(|(letter, let_set)| (letter.clone(), let_set.set.clone()))
            .chain(points)
            .collect();
        for (letter, set) in letters {
            let Some(kernel) = self.names.get(&letter).cloned() else {
                continue;
            };
            let claim = t!(kernel, set, "wcel");
            let kept = self.introduced.get(&letter).is_some_and(|all| {
                all.iter().any(|(c, _, at)| *c == claim && at == scope)
            });
            if kept {
                continue;
            }
            if let Some(proof) = self.held(facts, &claim, scope)? {
                self.introduced.entry(letter).or_default().push((
                    claim,
                    proof,
                    scope.clone(),
                ));
            }
        }
        Ok(())
    }

    /// `wanted` where it is a membership the page says once, or several
    /// joined by "and", as a lemma may ask its side conditions together; a
    /// decline for anything else.
    pub fn said_once_proof(
        &mut self,
        wanted: &Term,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        if wanted.label() == Some("wcel") && wanted.children().len() == 2 {
            let (said, system) = (
                self.rpn(&wanted.children()[0]),
                self.rpn(&wanted.children()[1]),
            );
            return self.introduced_membership(&said, &system, scope, facts);
        }
        if wanted.label() == Some("wf") && wanted.children().len() == 3 {
            return self.declared_type(wanted, scope, facts);
        }
        let joined = self.conjoined(wanted, scope, &mut |me, one| {
            me.said_once_proof(one, scope, facts)
        })?;
        Ok(joined.unwrap_or_else(|| Route::no("not a membership")))
    }

    /// `F : A --> C` for a function a `let` declares F : A --> B, by the
    /// reason `citing::codomain_reason` gives the checker too: B is C, a
    /// number system inside C (`rules::INSIDE`), or a set a `let` puts
    /// inside C, the type widened by `fssd`. The declaration says the type
    /// once, so the step need not name its line.
    pub(super) fn declared_type(
        &mut self,
        wanted: &Term,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let [domain, codomain, f] = wanted.children() else {
            return Ok(Route::no("not a function's type"));
        };
        let (domain, codomain, f) = (self.rpn(domain), self.rpn(codomain), self.rpn(f));
        let Some(letter) = self
            .names
            .iter()
            .find(|(_, kernel)| **kernel == f)
            .map(|(name, _)| name.clone())
        else {
            return Ok(Route::no("not a declared function"));
        };
        // The type and the parts are what `let` lines say, and nothing else
        // in scope (`said_by_lets`), as the checker reads them.
        let facts = &self.said_by_lets(facts);
        let mut declared: Vec<Rpn> = Vec::new();
        let mut parts: Vec<PartStated> = Vec::new();
        for (claim, _) in facts.entries() {
            let said = self.to_term(&claim);
            match (said.label(), said.children()) {
                (Some("wf"), [a, b, g])
                    if self.rpn(a) == domain && self.rpn(g) == f =>
                {
                    declared.push(self.rpn(b));
                }
                // A line states a part as it is written: `assume X ⊆ Y` as
                // wss, `let X ⊆ Y` as X ∈ 𝒫Y.
                (Some("wss"), [small, big]) => parts.push(PartStated {
                    small: self.rpn(small),
                    big: self.rpn(big),
                    said: claim.clone(),
                }),
                (Some("wcel"), [small, power]) if power.label() == Some("cpw") => {
                    if let [big] = power.children() {
                        parts.push(PartStated {
                            small: self.rpn(small),
                            big: self.rpn(big),
                            said: claim.clone(),
                        });
                    }
                }
                _ => {}
            }
        }
        for given in declared {
            let ask = KernelCodomains { parts: &parts };
            let Some(reason) = citing::codomain_reason(&ask, &given, &codomain) else {
                continue;
            };
            let Some(typed) =
                self.held(facts, &t!(&domain, &given, &f, "wf"), scope)?
            else {
                continue;
            };
            let within = match reason {
                CodomainReason::Same => {
                    return Ok(Built(
                        self.seal(typed, &format!("{MEMBERSHIP}{letter}")),
                    ));
                }
                CodomainReason::Systems { small, big } => {
                    let Some(inside) = rules::INSIDE
                        .iter()
                        .find(|i| i.small == small.label() && i.big == big.label())
                    else {
                        continue;
                    };
                    let closed = self.b.ap(inside.lemma, &binds! {}, &[]);
                    pf!(self.b; t!(&given, &codomain, "wss"), scope, closed, "a1i")
                }
                // The line that states the part, in its own spelling, read
                // as the subset Metamath widens by (`subset_said`).
                CodomainReason::Part => {
                    let Some(part) =
                        parts.iter().find(|p| p.small == given && p.big == codomain)
                    else {
                        continue;
                    };
                    let said = part.said.clone();
                    let Some(p) = self.held(facts, &said, scope)? else {
                        continue;
                    };
                    let Some(subset) = self.subset_said(&said, &p, scope) else {
                        continue;
                    };
                    subset.inside
                }
                // ( RR ^m D ) C_ ( CC ^m D ), D the entries' indices.
                CodomainReason::RealMatrices => {
                    let indices = self.to_term(&given).children()[1].clone();
                    let closed = self.b.ap(
                        "gmrcmapss",
                        &binds! {"A" => self.rpn(&indices)},
                        &[],
                    );
                    pf!(self.b; t!(&given, &codomain, "wss"), scope, closed, "a1i")
                }
            };
            let wider = self.b.ap(
                rules::WIDER_TYPE,
                &binds! {"ph" => scope, "A" => &domain, "B" => &given, "C" => &codomain, "F" => &f},
                &[&typed, &within],
            );
            return Ok(Built(self.seal(wider, &format!("{MEMBERSHIP}{letter}"))));
        }
        Ok(Route::no("no declared type whose codomain lies inside"))
    }

    /// `said ∈ system` from a line the step names saying `said` is in a
    /// number system inside `system`, carried up `WITHIN`; None where no
    /// such line says it.
    pub(super) fn stated_within(
        &mut self,
        said: &Rpn,
        system: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        // The end of the range a sum's index runs over, less the index,
        // (m + 1) − a of a ∈ {0, …, m + 1}: what the sum's frame says.
        if let Some(whole) = self.end_less_index(said, scope)? {
            if let Built(proof) =
                self.carried_within(said, "cn0", system, whole, scope)?
            {
                return Ok(Some(proof));
            }
        }
        for (_, set) in rules::SYSTEM_OF {
            let Some(held) = self.held(facts, &t!(said, set, "wcel"), scope)? else {
                continue;
            };
            if let Built(proof) = self.carried_within(said, set, system, held, scope)? {
                return Ok(Some(proof));
            }
        }
        Ok(None)
    }

    /// How the reason being built holds `said` in `system`, as the checker
    /// derived it for that system (`CheckedTheorem::held_by_lines`), where
    /// it is of a kind `holds` takes: a line stating it, of that system or
    /// one inside it, or, for that system, a cited equation putting it
    /// beside a term in the system or a row of the closure as well. `said`
    /// in the normaliser's spelling meets the page's term as a fact is found
    /// (`fact_key`), f(a)¹ asked of f(a). None where the record holds it so
    /// in no such way.
    pub(in crate::metamath) fn recorded_hold(
        &mut self,
        said: &Rpn,
        system: System,
        holds: Holds,
    ) -> Checked<Option<HeldByLines>> {
        let key = self.fact_key(said);
        let held = self.reason_held.clone().unwrap_or_default();
        for h in held {
            // A line stating it in a system inside the one asked says it is
            // there too; an equation or a row of the closure is the check's
            // derivation for its own system alone.
            let taken = match (&h.shown, holds) {
                (Shown::Stated { .. }, _) => h.system.within(system),
                (_, Holds::Any) => h.system == system,
                (_, Holds::Stated) => false,
            };
            // A part of a line under a binder of its own, ε of "for all
            // ε > 0, …", speaks of no letter in scope, and is no term asked.
            if !taken || !self.in_scope_here(&h.term, &mut Vec::new()) {
                continue;
            }
            let term = self.term(&h.term)?;
            if self.fact_key(&term) == key {
                return Ok(Some(h));
            }
        }
        Ok(None)
    }

    /// Whether a part the said-once walk asks of is held as the checker
    /// recorded the reason being built (`reason_held`). Not outside a
    /// reason, nor of a term speaking of a letter the build fixed itself: a
    /// sum's term at its index (`summed`, `in_family`), or a variable free in
    /// the term that no page name stands for, the letter of a "for all" the
    /// build proves for a cited item. What the build put in hand with such a
    /// letter holds it.
    pub(in crate::metamath) fn reads_record(&self, term: &Term) -> bool {
        if self.reason_held.is_none() || self.in_family > 0 {
            return false;
        }
        let page: BTreeSet<String> = self
            .names
            .values()
            .filter_map(|t| {
                let t = self.to_term(t);
                (t.label() == Some("cv"))
                    .then(|| t.children().first()?.variable().map(String::from))
                    .flatten()
            })
            .collect();
        free_variables(term, &mut Vec::new())
            .iter()
            .all(|v| page.contains(v))
    }

    /// Whether every name `node` writes is bound inside it or is a name the
    /// build reads here, as `term` reads it: a name it has a kernel term
    /// for or a definition from outside, and a library function applied by
    /// its arguments (`library_application`); `bound` holds the letters the
    /// binders around the part being read hold.
    pub(in crate::metamath) fn in_scope_here(
        &self,
        node: &Node,
        bound: &mut Vec<String>,
    ) -> bool {
        if node.is_name() {
            let name = node.text().to_string();
            return bound.contains(&name)
                || self.names.contains_key(&name)
                || self.from_outside.contains_key(name.as_str());
        }
        if let Some((_, arguments)) = self.library_application(node) {
            return arguments.iter().all(|a| self.in_scope_here(a, bound));
        }
        let held = self.bound_holes(node);
        let depth = bound.len();
        for &at in &held {
            if let Some(h) = node.children().get(at).filter(|h| h.is_name()) {
                bound.push(h.text().to_string());
            }
        }
        let all = node
            .children()
            .iter()
            .enumerate()
            .filter(|(at, _)| !held.contains(at))
            .all(|(_, child)| self.in_scope_here(child, bound));
        bound.truncate(depth);
        all
    }

    /// ( scope -> said ∈ system ) as the checker recorded the reason holds
    /// it (`recorded_hold`): by the line stating it, held among the facts or
    /// what the step wrote, read as `said` in its own system and carried up
    /// to `system`; or by its derivation otherwise (`derived_membership`), a
    /// cited equation or a row of the closure. None where what the record
    /// names is not held.
    fn recorded_within(
        &mut self,
        said: &Rpn,
        within: System,
        holds: Holds,
        system: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let Some(hold) = self.recorded_hold(said, within, holds)? else {
            return Ok(None);
        };
        let line = match hold.shown {
            Shown::Stated { ref line } => self.stated_as_read(line)?,
            shown => {
                // A reason's requires lines are among its facts already.
                let Some(proof) = self.derived_membership(
                    None,
                    &hold.term,
                    hold.system,
                    &shown,
                    scope,
                    facts,
                )?
                else {
                    return Ok(None);
                };
                // The page's term as the derivation proves it, read as
                // `said` in the same system and carried up to `system`.
                let label = hold.system.label();
                let derived = t!(self.term(&hold.term)?, label, "wcel");
                let wanted = t!(said, label, "wcel");
                // An identity element the two differ by, 1·s(x) for s(x),
                // is dropped by what the facts show of the term it leaves.
                let one = match derived == wanted {
                    true => Facts::new(),
                    false => facts.copy(),
                };
                self.know(&one, derived, proof);
                let Some(held) = self.held(&one, &wanted, scope)? else {
                    return Ok(None);
                };
                return Ok(self
                    .carried_within(said, label, system, held, scope)?
                    .built());
            }
        };
        let Some(proof) = self.line_in_hand(&line, scope, facts)? else {
            return Ok(None);
        };
        self.held_as_stated(said, line, proof, system, scope, facts)
    }

    /// ( scope -> said ∈ system ) from `proof` of `line`, a line stating the
    /// term in a set (`Shown::Stated`): a number system, one token, the line
    /// read as `said` there and carried up to `system`; or a range, which
    /// puts its member in the least number system it lies in and every one
    /// holding that, as the line says them (`implied`,
    /// `rules::RANGE_WITHIN`). None where the line does not give it.
    pub(in crate::metamath) fn held_as_stated(
        &mut self,
        said: &Rpn,
        line: Rpn,
        proof: Proof,
        system: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let set = self.rpn(&self.to_term(&line).children()[1]);
        // A member of S ∖ {c} is a member of S (`membership::stated_system`),
        // carried by `eldifi` into S and on into the system asked; one of a
        // listed set is a member of what holds each element (`elements_within`).
        if self.taken_from(&set).is_some() || listed_parts(&self.to_term(&set)) {
            let one = Facts::new();
            self.know(&one, line, proof);
            let Some(held) = self.held(&one, &t!(said, &set, "wcel"), scope)? else {
                return Ok(None);
            };
            return Ok(self
                .member_within(said, &set, system, held, scope, facts)?
                .built());
        }
        let Some(label) = set.alone().map(String::from) else {
            let more = self.implied(&line, &proof, scope, facts)?;
            return self.held(&more, &t!(said, system, "wcel"), scope);
        };
        let one = Facts::new();
        self.know(&one, line, proof);
        let Some(held) = self.held(&one, &t!(said, set, "wcel"), scope)? else {
            return Ok(None);
        };
        Ok(self
            .carried_within(said, &label, system, held, scope)?
            .built())
    }

    /// ( scope -> line ) for a line the record names: held among `facts`,
    /// or among what the step's lines wrote, or one part of an "and" a line
    /// in hand says, t ∈ ℝ of `t ∈ ℝ and x ≤ t`, held whole. None where it
    /// is none of these.
    pub(in crate::metamath) fn line_in_hand(
        &mut self,
        line: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        if let Some(proof) = self.held(facts, line, scope)? {
            return Ok(Some(proof));
        }
        if let Some(w) = self.written_held(line)? {
            if let Some(proof) = self.lifted_to(line, &w.proof, &w.at, scope) {
                return Ok(Some(proof));
            }
        }
        let parts = facts.copy();
        for (fact, p) in facts.entries() {
            if fact.ends_with(&["wa"]) {
                self.unpack_all(&fact, &p, scope, &parts);
            }
        }
        self.held(&parts, line, scope)
    }

    /// Keep the sums the step now being elaborated writes that the page
    /// says are numbers once (`CheckedTheorem::said_sums`), as kernel terms.
    pub fn note_said_sums(&mut self) -> Checked<()> {
        let nodes = self
            .step_now
            .and_then(|i| self.checked.said_sums.get(i))
            .cloned()
            .unwrap_or_default();
        let mut sums = BTreeSet::new();
        for node in &nodes {
            sums.insert(self.term(node)?);
        }
        self.said_sums = sums;
        Ok(())
    }

    /// What the checker recorded of the page letter `name` in scope at the
    /// step being built (`CheckedTheorem::introduced`, `points_at`): its
    /// number system, or that it is a point; None for a letter no line in
    /// scope introduces, one the term being built binds itself, a sum's
    /// index or an `obtain`'s own name.
    pub(in crate::metamath) fn recorded_letter(
        &self,
        name: &str,
    ) -> Option<RecordedLetter> {
        let i = self.step_now?;
        if self.checked.points_at.get(i)?.contains(name) {
            return Some(RecordedLetter::Point);
        }
        self.checked
            .introduced
            .get(i)?
            .get(name)
            .copied()
            .map(RecordedLetter::Number)
    }

    /// The membership `k e. ( M ... N )` held for the letter `k` in a range
    /// ending at `n`, among `facts` or as the scope holds it, with its
    /// proof: what makes N − k a number in ℕ₀ (`OnceReason::RangeEnd`).
    /// None where none is held.
    pub(in crate::metamath) fn range_member(
        &mut self,
        k: &Rpn,
        n: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<RangeMember>> {
        for said in facts.keys() {
            let member = self.to_term(&said);
            let (Some("wcel"), [x, range]) = (member.label(), member.children()) else {
                continue;
            };
            let (Some("co"), [start, end, op]) = (range.label(), range.children())
            else {
                continue;
            };
            if self.rpn(op).alone() != Some("cfz")
                || self.rpn(x) != *k
                || self.rpn(end) != *n
            {
                continue;
            }
            let start = self.rpn(start);
            if let Some(proof) = self.held(facts, &said, scope)? {
                return Ok(Some(RangeMember {
                    member: said,
                    start,
                    proof,
                }));
            }
        }
        Ok(None)
    }

    /// The letter whose kernel term is `said`, and the set the line
    /// introducing it put it in, with that set's number system; None for
    /// anything else, a letter let into a set no system holds included. A
    /// point is a complex number in set.mm, which its `let` line says
    /// (`note_introduced` keeps it so), as a lemma's side condition asks of
    /// a distance's ends.
    pub(in crate::metamath) fn introduced_in(
        &self,
        said: &Rpn,
    ) -> Option<(String, LetSet)> {
        let point = self.names.iter().find(|(name, kernel)| {
            *kernel == said
                && self
                    .sorts_now
                    .get(name.as_str())
                    .is_some_and(|s| s.is("point"))
        });
        if let Some((letter, _)) = point {
            let set = LetSet {
                set: t!("cc"),
                system: Some(System::C),
            };
            return Some((letter.clone(), set));
        }
        self.sets.iter().find_map(|(letter, let_set)| {
            let ours = self.names.get(letter).is_some_and(|k| k == said);
            (ours && let_set.system.is_some())
                .then(|| (letter.clone(), let_set.clone()))
        })
    }

    /// Let `letter` into `set`, with the number system its members are in
    /// (`set_system`), worked out here once for every lookup of the letter.
    pub(in crate::metamath) fn let_into(
        &mut self,
        letter: String,
        set: Rpn,
    ) -> Checked<()> {
        let system = self.set_system(&set)?;
        self.sets.insert(letter, LetSet { set, system });
        Ok(())
    }

    /// The number system a member of `set` is in, as the checker reads it
    /// (`citing::set_system`): the set read back as the page writes it
    /// where a set is wanted (`page_set`), so that a member of ℝ ∖ {2} is
    /// in ℝ and one of (0, 1) in ℝ. None for any other set.
    pub(in crate::metamath) fn set_system(&self, set: &Rpn) -> Checked<Option<System>> {
        let letters: citing::Introduced = self
            .sets
            .iter()
            .filter_map(|(letter, held)| Some((letter.clone(), held.system?)))
            .collect();
        Ok(self
            .page_set(&self.to_term(set))?
            .as_ref()
            .and_then(|page| citing::set_system(page, &letters)))
    }

    /// The row of `rules::INTERVAL_WITHIN` for an interval (a, b) or
    /// [a, b], or one with points taken out, (a, b) ∖ {c}, which the
    /// checker reads as well; None for a set that is no interval.
    pub(super) fn interval_within(
        &self,
        set: &Rpn,
    ) -> Option<&'static rules::IntervalWithin> {
        if let Some(from) = self.taken_from(set) {
            return self.interval_within(&from);
        }
        let interval = self.to_term(set);
        if interval.variable().is_some()
            || interval.label() != Some("co")
            || interval.children().len() != 3
        {
            return None;
        }
        let operation = self.rpn(&interval.children()[2]);
        rules::INTERVAL_WITHIN
            .iter()
            .find(|i| operation.alone() == Some(i.operation))
    }

    /// The set a difference A ∖ B takes from, A; None for a set that is no
    /// difference.
    pub(super) fn taken_from(&self, set: &Rpn) -> Option<Rpn> {
        let difference = self.to_term(set);
        if difference.variable().is_some()
            || difference.label() != Some("cdif")
            || difference.children().len() != 2
        {
            return None;
        }
        Some(self.rpn(&difference.children()[0]))
    }

    /// The row of `rules::RANGE_WITHIN`, which the checker reads as well,
    /// for the number system a range {a, …, b} puts its members in and the
    /// lemma saying so: ℕ from 1, ℕ₀ from 0, ℤ from anywhere. None for a set
    /// that is no range.
    pub(crate) fn range_system(
        &self,
        set: &Rpn,
    ) -> Option<&'static rules::RangeWithin> {
        let range = self.to_term(set);
        if range.variable().is_some()
            || range.label() != Some("co")
            || range.children().len() != 3
            || self.rpn(&range.children()[2]).alone() != Some("cfz")
        {
            return None;
        }
        let start = self.rpn(&range.children()[0]);
        rules::RANGE_WITHIN
            .iter()
            .find(|row| row.first.is_none() || row.first == start.alone())
    }

    /// `said ∈ set` for the letter a `let` introduced in `set`, from the
    /// scope's copy of its introducing line, sealed as `membership@<letter>`:
    /// the `let` says it once, so a step need not name the line. None where
    /// the introducing line is not in scope.
    pub(crate) fn introduced_held(
        &mut self,
        said: &Rpn,
        letter: &str,
        set: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let claim = t!(said, set, "wcel");
        let mut held = self.held(facts, &claim, scope)?;
        if held.is_none() {
            let all = self.introduced.get(letter).cloned().unwrap_or_default();
            held = all
                .iter()
                .rev()
                .filter(|(kept, _, _)| *kept == claim)
                .find_map(|(_, proof, at)| self.lifted_to(&claim, proof, at, scope));
        }
        Ok(held.map(|h| self.seal(h, &format!("{MEMBERSHIP}{letter}"))))
    }

    /// `said ∈ system` for a letter introduced in `set`, from the scope's
    /// copy of its introducing line (`introduced_held`), carried up `WITHIN`
    /// one lemma at a time.
    pub(in crate::metamath) fn letter_within(
        &mut self,
        said: &Rpn,
        letter: &str,
        set: &Rpn,
        system: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let Some(proof) = self.introduced_held(said, letter, set, scope, facts)? else {
            return Ok(Route::no("the introducing line is not in scope"));
        };
        self.member_within(said, set, system, proof, scope, facts)
    }

    /// ( scope -> said e. system ) from `proof`, ( scope -> said e. set ):
    /// a member of S ∖ {c} a member of S first, a range's or an interval's
    /// member in the system the set lies in, and that carried up `WITHIN`
    /// one lemma at a time. A decline where `set` does not lie inside
    /// `system`.
    pub(in crate::metamath) fn member_within(
        &mut self,
        said: &Rpn,
        set: &Rpn,
        system: &Rpn,
        mut proof: Proof,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let base = self.set_system(set)?.map(System::label).unwrap_or_default();
        if rules::within_path(Some(base), system.alone()).is_none() {
            return Ok(Route::no(format!("{set} is not inside {system}")));
        }
        // A member of S ∖ {c} is a member of S first, where S is a number
        // system or a range; an interval's points taken out are the
        // interval's own (`out_of_interval`).
        let mut set = set.clone();
        while let Some(from) = self.taken_from(&set) {
            if self.interval_within(&from).is_some() {
                break;
            }
            let removed = self.rpn(&self.to_term(&set).children()[1]);
            let law = self.b.ap(
                "eldifi",
                &binds! {"A" => said, "B" => &from, "C" => &removed},
                &[],
            );
            proof = self.b.ap(
                "syl",
                &binds! {"ph" => scope, "ps" => t!(said, &set, "wcel"), "ch" => t!(said, &from, "wcel")},
                &[&proof, &law],
            );
            set = from;
        }
        let set = &set;
        let claim = t!(said, set, "wcel");
        // A range's or an interval's member is in the system the set lies
        // in first; any other set a letter is let into is a number system's
        // label.
        let range = self.range_system(set);
        let interval = self.interval_within(set);
        if let Some(&rules::RangeWithin {
            system: inside,
            lemma,
            ..
        }) = range
        {
            let says = self.statement(lemma);
            let Some(binding) = fit(
                &says.children()[0],
                &self.to_term(&claim),
                &Binding::new(),
                &names_of(&says),
            ) else {
                return Ok(Route::no(format!("{lemma} does not take {claim}")));
            };
            let law = self.b.ap(lemma, &self.spelt(&binding), &[]);
            proof = self.b.ap(
                "syl",
                &binds! {"ph" => scope, "ps" => &claim, "ch" => t!(said, inside, "wcel")},
                &[&proof, &law],
            );
        }
        if let Some(interval) = interval {
            proof =
                take!(self.out_of_interval(said, set, interval, proof, scope, facts)?);
        }
        if listed_parts(&self.to_term(set)) {
            let inside = t!(base);
            let within = take!(self.elements_within(
                &self.to_term(set),
                &inside,
                scope,
                facts
            )?);
            proof = pf!(self.b; scope, set, &inside, said, within, proof, "sseldd");
        }
        self.carried_within(said, base, system, proof, scope)
    }

    /// ( scope -> set C_ system ) for a listed set, each element in the
    /// system by the membership the page says once of it, as the checker
    /// read the set (`citing::listed_system`): set.mm's singleton, pair and
    /// triple, and a longer list as the triple joined with a singleton for
    /// each further element. A decline where an element is not.
    fn elements_within(
        &mut self,
        set: &Term,
        system: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let parts: Vec<Rpn> = set.children().iter().map(|c| self.rpn(c)).collect();
        if set.label() == Some("cun") {
            let mut inside = Vec::new();
            for part in set.children() {
                inside.push(take!(self.elements_within(part, system, scope, facts)?));
            }
            return Ok(Built(self.b.ap(
                "unssd",
                &binds! {"ph" => scope, "A" => &parts[0], "B" => &parts[1], "C" => system},
                &inside.iter().collect::<Vec<_>>(),
            )));
        }
        let mut held = Vec::new();
        for part in &parts {
            held.push(take!(self.part(part, system, scope, facts)?));
        }
        let held: Vec<&Proof> = held.iter().collect();
        Ok(match (set.label(), parts.as_slice()) {
            (Some("csn"), [a]) => Built(self.b.ap(
                "snssd",
                &binds! {"ph" => scope, "A" => a, "B" => system},
                &held,
            )),
            (Some("cpr"), [a, b]) => Built(self.b.ap(
                "prssd",
                &binds! {"ph" => scope, "A" => a, "B" => b, "C" => system},
                &held,
            )),
            (Some("ctp"), [a, b, c]) => {
                let law = self.b.ap(
                    "tpssi",
                    &binds! {"A" => a, "B" => b, "C" => c, "D" => system},
                    &[],
                );
                Built(self.b.ap(
                    "syl3anc",
                    &binds! {"ph" => scope, "ps" => t!(a, system, "wcel"),
                    "ch" => t!(b, system, "wcel"), "th" => t!(c, system, "wcel"),
                    "ta" => t!(self.rpn(set), system, "wss")},
                    &[held[0], held[1], held[2], &law],
                ))
            }
            _ => Route::no(format!("{} is no listed set", self.rpn(set))),
        })
    }

    /// ( scope -> said e. system ) from `held`, ( scope -> said e. set ),
    /// where `set` is an interval and `system` the one `interval` puts it
    /// in. The lemma takes the membership alone, or the interval's two ends
    /// in the system it asks and then the membership; each end is a
    /// membership said once, as a lemma's side condition is
    /// (`introduced_membership`), and a decline where one is not.
    pub(super) fn out_of_interval(
        &mut self,
        said: &Rpn,
        set: &Rpn,
        interval: &rules::IntervalWithin,
        held: Proof,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let claim = t!(said, set, "wcel");
        // A member of (a, b) ∖ {c} is a member of (a, b) first.
        if let Some(from) = self.taken_from(set) {
            let removed = self.rpn(&self.to_term(set).children()[1]);
            let law = self.b.ap(
                "eldifi",
                &binds! {"A" => said, "B" => &from, "C" => &removed},
                &[],
            );
            let held = self.b.ap(
                "syl",
                &binds! {"ph" => scope, "ps" => &claim, "ch" => t!(said, &from, "wcel")},
                &[&held, &law],
            );
            return self.out_of_interval(said, &from, interval, held, scope, facts);
        }
        let gives = t!(said, interval.system, "wcel");
        let says = self.statement(interval.lemma);
        let Some(ends) = interval.ends else {
            let Some(binding) = fit(
                &says.children()[0],
                &self.to_term(&claim),
                &Binding::new(),
                &names_of(&says),
            ) else {
                return Ok(Route::no(format!(
                    "{} does not take {claim}",
                    interval.lemma
                )));
            };
            let law = self.b.ap(interval.lemma, &self.spelt(&binding), &[]);
            return Ok(Built(self.b.ap(
                "syl",
                &binds! {"ph" => scope, "ps" => &claim, "ch" => &gives},
                &[&held, &law],
            )));
        };
        // ( ( a e. ends /\ b e. ends /\ said e. set ) -> said e. system ),
        // its antecedent a three-way conjunction, the membership last.
        let given = &says.children()[0];
        let Some(binding) = given.children().get(2).and_then(|member| {
            fit(
                member,
                &self.to_term(&claim),
                &Binding::new(),
                &names_of(&says),
            )
        }) else {
            return Ok(Route::no(format!(
                "{} does not take {claim}",
                interval.lemma
            )));
        };
        let bounds = self.to_term(set);
        let [low, high, _] = bounds.children() else {
            return Ok(Route::no(format!("{set} has no two ends")));
        };
        let (low, high) = (self.rpn(low), self.rpn(high));
        let Some(system) = System::of_label(ends) else {
            return Ok(Route::no(format!("{ends} is no number system")));
        };
        let Some([low_in, high_in]) = self.ends_proved(set, system, scope, facts)?
        else {
            return Err(self.defect(
                self.thm.line,
                format!(
                    "the build does not reach the ends of the interval {set} in {ends} as the checker recorded them"
                ),
            ));
        };
        let law = self.b.ap(interval.lemma, &self.spelt(&binding), &[]);
        Ok(Built(self.b.ap(
            "syl3anc",
            &binds! {"ph" => scope, "ps" => t!(low, ends, "wcel"),
            "ch" => t!(high, ends, "wcel"), "th" => &claim, "ta" => &gives},
            &[&low_in, &high_in, &held, &law],
        )))
    }

    /// ( scope -> end e. system ) for each end of the closed interval `set`,
    /// as the checker recorded it (`CheckedTheorem::interval_ends`); None
    /// where no interval recorded is `set` with its ends so reached. An
    /// interval a "for all" or "there is" writes over letters it binds,
    /// [u, v], has no kernel name for them outside it, and is `set` where
    /// `set` holds setvars in their places (`name_letters`); an interval the
    /// scope names whole is looked for before any such.
    fn ends_proved(
        &mut self,
        set: &Rpn,
        system: System,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<[Proof; 2]>> {
        let (named, bound): (Vec<IntervalEnds>, Vec<IntervalEnds>) =
            self.checked.interval_ends.iter().cloned().partition(|e| {
                let letters = e.interval.names();
                letters.iter().all(|n| self.names.contains_key(n.as_str()))
            });
        for entry in named.into_iter().chain(bound) {
            let Some(letters) = self.name_letters(&entry.interval, set)? else {
                continue;
            };
            let proved = self.ends_of(&entry, set, system, scope, facts);
            for letter in &letters {
                self.names.shift_remove(letter);
            }
            if let Some(proved) = proved? {
                return Ok(Some(proved));
            }
        }
        Ok(None)
    }

    /// ( scope -> end e. system ) for each end of `entry`'s interval, every
    /// letter of it named here; None where it is not `set`, or an end is not
    /// reached as recorded.
    fn ends_of(
        &mut self,
        entry: &IntervalEnds,
        set: &Rpn,
        system: System,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<[Proof; 2]>> {
        let [low, high] = entry.interval.children() else {
            return Ok(None);
        };
        if self.term(&entry.interval)? != *set {
            return Ok(None);
        }
        let low =
            self.derived_membership(None, low, system, &entry.low, scope, facts)?;
        let high =
            self.derived_membership(None, high, system, &entry.high, scope, facts)?;
        Ok(low.zip(high).map(|(low, high)| [low, high]))
    }

    /// ( scope -> said e. system ) from ( scope -> said e. set ), along the
    /// sets `rules::WITHIN` says lie one inside the next, a lemma for each.
    pub(crate) fn carried_within(
        &mut self,
        said: &Rpn,
        set: &str,
        system: &Rpn,
        mut proof: Proof,
        scope: &Rpn,
    ) -> Checked<Route<Proof>> {
        // `WITHIN` is keyed by a number system's label; a class of more than
        // one token is none of them.
        let target = system.alone().unwrap_or_default();
        let mut at: &str = set;
        while at != target {
            let row = lookup(rules::WITHIN, at).unwrap_or(&[]);
            let next = row
                .iter()
                .find(|(to, _)| *to == target)
                .or_else(|| {
                    row.iter().find(|(to, _)| {
                        rules::within_path(Some(to), Some(target)).is_some()
                    })
                })
                .copied();
            let Some((to, lemma)) = next else {
                return Ok(Route::no(format!("{at} is not inside {system}")));
            };
            let push = self.sig(lemma).push()[0].to_string();
            let law = self.b.ap(lemma, &binds! {push => said}, &[]);
            proof = self.b.ap(
                "syl",
                &binds! {"ph" => scope, "ps" => t!(said, at, "wcel"),
                "ch" => t!(said, to, "wcel")},
                &[&proof, &law],
            );
            at = to;
        }
        Ok(Built(proof))
    }

    /// One part of a compound, in a number system, or a decline, as the
    /// checker derived it for the reason being built: by the said-once walk,
    /// whose parts taken as they stand, the term itself among them, are
    /// held as the record says (`introduced_membership`, `recorded_hold`);
    /// else built from its parts, each a part in turn. A term the record
    /// cannot name, one speaking of a letter the build fixed itself
    /// (`reads_record`), is `part_unrecorded`'s.
    pub fn part(
        &mut self,
        said: &Rpn,
        system: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        if !self.reads_record(&self.to_term(said)) {
            return self.part_unrecorded(said, system, scope, facts);
        }
        if let Built(said_once) =
            self.introduced_membership(said, system, scope, facts)?
        {
            return Ok(Built(said_once));
        }
        if let Some(entry) = self.entry_of_value(said, system, scope, facts)? {
            return Ok(Built(entry));
        }
        let made = self.built(
            said,
            system,
            scope,
            &mut |me, term, into| me.part(term, into, scope, facts),
            Some(&mut |me, divisor| me.divisor_written(divisor, scope, facts)),
        )?;
        // A term the walk took apart names the part nothing says, as the
        // checker names the first part not said; an atom names itself.
        match &made {
            Declined(d) if d.reason() == NOT_BUILT => {
                Ok(self.no("nothing written says {}", &[&t!(said, system, "wcel")]))
            }
            _ => Ok(made),
        }
    }

    /// `part` of a term the record cannot name (`reads_record`): a sum's
    /// term at its index, or a term speaking of a letter the build fixed.
    /// By the said-once walk; else, as a sum's term is a number at every
    /// index by the function types in scope (`READERS.md`), a function's
    /// value by its type (`function_value`); else built from its parts, each
    /// a part in turn.
    fn part_unrecorded(
        &mut self,
        said: &Rpn,
        system: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        if let Built(said_once) =
            self.introduced_membership(said, system, scope, facts)?
        {
            return Ok(Built(said_once));
        }
        if let Some(valued) = self.function_value(said, system, scope, facts)? {
            return Ok(Built(valued));
        }
        if let Some(entry) = self.entry_of_value(said, system, scope, facts)? {
            return Ok(Built(entry));
        }
        let made = self.built(
            said,
            system,
            scope,
            &mut |me, term, into| me.part(term, into, scope, facts),
            Some(&mut |me, divisor| me.divisor_written(divisor, scope, facts)),
        )?;
        match &made {
            Declined(d) if d.reason() == NOT_BUILT => {
                Ok(self.no("nothing written says {}", &[&t!(said, system, "wcel")]))
            }
            _ => Ok(made),
        }
    }

    /// `( F ` x ) ∈ system` where a fact in hand gives F's type, F : A → B,
    /// and x is in A: a function's value at a point of its domain is in its
    /// codomain (`ffvelcdm`), carried to the system wanted by one of the
    /// lemmas `bridged` carries by.
    ///
    /// A function's type is a `let` line, a sort, and is cited for its values
    /// (`READERS.md`): a step or requires line that needs a(k) ∈ ℝ names the
    /// type. A family's values are the exception, a sum's terms or what an
    /// item asks of every member, where a(k) for a : {1, …, n} → ℝ is a
    /// number wherever k is in the range, as the summand's atoms are.
    pub(crate) fn function_value(
        &mut self,
        said: &Rpn,
        system: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        self.function_value_from(said, system, scope, facts, false)
    }

    /// `function_value` into a set that is no number system, by a define's
    /// map only: f(x) ∈ U from g : L → U, g the map x ∈ L ↦ f(x), where no
    /// line says f(x) ∈ U itself. A value of a function typed into the set
    /// is the lemma search's to find, as it always was.
    pub(crate) fn function_value_by_map(
        &mut self,
        said: &Rpn,
        set: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        self.function_value_from(said, set, scope, facts, true)
    }

    /// `function_value`, by a define's map only where `maps_only`.
    pub(super) fn function_value_from(
        &mut self,
        said: &Rpn,
        system: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        maps_only: bool,
    ) -> Checked<Option<Proof>> {
        let term = self.to_term(said);
        if term.variable().is_some() || term.label() != Some("cfv") {
            return Ok(None);
        }
        let (point, function) =
            (self.rpn(&term.children()[0]), self.rpn(&term.children()[1]));
        // The function types the reason has in reach, as the checker records
        // them (`CheckedTheorem::function_types`), each held.
        let recorded = self
            .reason_line
            .and_then(|l| self.checked.function_types.get(&l))
            .cloned()
            .unwrap_or_default();
        for node in &recorded {
            let typed = self.term(node)?;
            let t = self.to_term(&typed);
            if t.variable().is_some() || t.label() != Some("wf") {
                continue;
            }
            let Some(held) = self.type_held(&t, facts, scope)? else {
                continue;
            };
            let (domain, typed_function) =
                (self.rpn(&t.children()[0]), self.rpn(&t.children()[2]));
            // A define's map whose rule at the point is the value: g, f on
            // L, typed g : L → U, puts f(x) in U at x ∈ L, since g(x) is
            // f(x) there (`applied_proof`).
            let fits = match typed_function == function {
                true => !maps_only,
                false => self.map_read_as(&point, &typed_function, said).is_some(),
            };
            if !fits {
                continue;
            }
            let inside = t!(&point, &domain, "wcel");
            let Some(at) =
                self.point_in_domain(&point, &domain, &function, scope, facts)?
            else {
                continue;
            };
            let given = TypedAt {
                typed: Held {
                    said: &typed,
                    proof: &held,
                },
                inside: Held {
                    said: &inside,
                    proof: &at,
                },
            };
            if let Some(made) = self.value_by_type(said, given, system, scope, facts)? {
                return Ok(Some(made));
            }
        }
        match maps_only {
            true => Ok(None),
            false => self.value_by_every(said, &point, &function, system, scope, facts),
        }
    }

    /// ( scope -> ( F ` x ) e. system ) by a line in hand saying where every
    /// value is, A. y e. D ( F ` y ) e. system, read at x once x is in D
    /// (`read_at_member`): F(k − 1) of `for all k ∈ ℤ, F(k) ∈ the n × n
    /// matrices over ℂ`, the other form of a function's type the checker
    /// reads (`matrix_membership::typed_into`). None where no such line is
    /// in hand, or x is not shown in its domain.
    fn value_by_every(
        &mut self,
        said: &Rpn,
        point: &Rpn,
        function: &Rpn,
        system: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let wanted = t!(said, system, "wcel");
        for (line, proof) in facts.entries() {
            let every = self.to_term(&line);
            let (Some("wral"), [body, letter, domain]) =
                (every.label(), every.children())
            else {
                continue;
            };
            let (Some("wcel"), [value, into]) = (body.label(), body.children()) else {
                continue;
            };
            let (Some("cfv"), [at, of]) = (value.label(), value.children()) else {
                continue;
            };
            if self.rpn(of) != *function
                || self.rpn(at) != t!(self.rpn(letter), "cv")
                || self.rpn(into) != *system
            {
                continue;
            }
            let domain = self.rpn(domain);
            let Some(inside) =
                self.point_in_domain(point, &domain, function, scope, facts)?
            else {
                continue;
            };
            let member = t!(point, &domain, "wcel");
            let read = self.read_at_member(
                Held {
                    said: &line,
                    proof: &proof,
                },
                Held {
                    said: &member,
                    proof: &inside,
                },
                &wanted,
                scope,
                facts,
            )?;
            if read.is_some() {
                return Ok(read);
            }
        }
        Ok(None)
    }

    /// ( scope -> F : A --> B ) for a function's type `typed`: held as it
    /// stands; held as the membership `obtain` writes a function it gives
    /// as, F ∈ ( B ^m A ), and made a type by `elmapi`; or declared by a
    /// `let`, which the step need not name (`declared_type`).
    fn type_held(
        &mut self,
        typed: &Term,
        facts: &Facts,
        scope: &Rpn,
    ) -> Checked<Option<Proof>> {
        let typed_rpn = self.rpn(typed);
        if let Some(held) = self.held(facts, &typed_rpn, scope)? {
            return Ok(Some(held));
        }
        let [domain, codomain, function] = typed.children() else {
            return Ok(None);
        };
        let (domain, codomain, function) =
            (self.rpn(domain), self.rpn(codomain), self.rpn(function));
        let member = t!(&function, t!(&codomain, &domain, "cmap", "co"), "wcel");
        let Some(held) = self.held(facts, &member, scope)? else {
            return Ok(self.declared_type(typed, scope, facts)?.built());
        };
        let law = self.b.ap(
            "elmapi",
            &binds! {"A" => &function, "B" => &codomain, "C" => &domain},
            &[],
        );
        Ok(Some(self.b.ap(
            "syl",
            &binds! {"ph" => scope, "ps" => &member, "ch" => &typed_rpn},
            &[&held, &law],
        )))
    }

    /// ( scope -> point ∈ domain ) for the point of a function's value: held,
    /// as a binder's letter is where the walk lays it down; as the record
    /// places it (`domain_membership`); or said once, a letter a `ranges
    /// over` line puts in the domain (`said_once_proof`). None where none of
    /// these gives it, which nothing searches for. `function` is the
    /// function applied at the point, as the value writes it.
    fn point_in_domain(
        &mut self,
        point: &Rpn,
        domain: &Rpn,
        function: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let inside = t!(point, domain, "wcel");
        let known = facts.with(&self.scope_facts(scope));
        if let Some(p) = self.held(&known, &inside, scope)? {
            return Ok(Some(p));
        }
        if let Built(p) =
            self.domain_membership(point, domain, function, scope, facts)?
        {
            return Ok(Some(p));
        }
        Ok(self
            .said_once_proof(&self.to_term(&inside), scope, facts)?
            .built())
    }

    /// ( scope -> said ∈ system ) for a value `said`, ( F ` x ), from
    /// `given`: F's type, F : A --> B, and x ∈ A, each with its proof. The
    /// value is in B by `ffvelcdm`, carried to `system` (`value_carried`).
    /// Where F is a define's map whose rule at x is `said`, g : L → U for
    /// f(x), g(x) is read as f(x) there (`applied_proof`). None where the
    /// type is of another function, or x is not its point.
    pub(in crate::metamath) fn value_by_type(
        &mut self,
        said: &Rpn,
        given: TypedAt<'_>,
        system: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let term = self.to_term(said);
        let typed = self.to_term(given.typed.said);
        let inside = self.to_term(given.inside.said);
        let (Some("cfv"), [point, function]) = (term.label(), term.children()) else {
            return Ok(None);
        };
        let (Some("wf"), [domain, codomain, typed_function]) =
            (typed.label(), typed.children())
        else {
            return Ok(None);
        };
        let (Some("wcel"), [at, set]) = (inside.label(), inside.children()) else {
            return Ok(None);
        };
        let (point, function) = (self.rpn(point), self.rpn(function));
        let (domain, codomain, typed_function) = (
            self.rpn(domain),
            self.rpn(codomain),
            self.rpn(typed_function),
        );
        if self.rpn(at) != point || self.rpn(set) != domain {
            return Ok(None);
        }
        let through = match typed_function == function {
            true => None,
            false => match self.map_read_as(&point, &typed_function, said) {
                Some(at_map) => Some(at_map),
                None => return Ok(None),
            },
        };
        let shown = through.clone().unwrap_or_else(|| said.clone());
        let law = self.b.ap(
            "ffvelcdm",
            &binds! {"F" => &typed_function, "A" => &domain, "B" => &codomain, "C" => &point},
            &[],
        );
        let mut made = self.b.ap(
            "syl2anc",
            &binds! {"ph" => scope, "ps" => given.typed.said, "ch" => given.inside.said, "th" => t!(&shown, &codomain, "wcel")},
            &[given.typed.proof, given.inside.proof, &law],
        );
        // The map read at the point, which `given` puts in the map's domain,
        // the type's.
        if let Some(at_map) = &through {
            let Built(equal) = self.applied_proof(
                &self.to_term(at_map),
                &term,
                scope,
                facts,
                Some(given.inside),
            )?
            else {
                return Ok(None);
            };
            made = self.b.ap(
                "eqeltrrd",
                &binds! {"ph" => scope, "A" => at_map, "B" => said, "C" => &codomain},
                &[&equal, &made],
            );
        }
        self.value_carried(said, &codomain, system, made, scope)
    }

    /// ( scope -> said ∈ system ) from `made`, ( scope -> said ∈ codomain ):
    /// a codomain that is the system is it; one that is a range puts the
    /// value in the system the range lies in, as a letter let into the range
    /// is (`SYNTAX.md`, a function's type and a point of its domain); a
    /// number system is carried by one bridging lemma, and a set of real
    /// matrices into the complex ones of its size by `gmcress`. None for any
    /// other.
    pub(in crate::metamath) fn value_carried(
        &mut self,
        said: &Rpn,
        codomain: &Rpn,
        system: &Rpn,
        made: Proof,
        scope: &Rpn,
    ) -> Checked<Option<Proof>> {
        if codomain == system {
            return Ok(Some(made));
        }
        if (KernelCodomains { parts: &[] }).real_in_complex(codomain, system) {
            let indices = self.to_term(codomain).children()[1].clone();
            return Ok(Some(self.b.ap(
                "gmcress",
                &binds! {"ph" => scope, "X" => said, "A" => self.rpn(&indices)},
                &[&made],
            )));
        }
        if let Some(&rules::RangeWithin {
            system: inside,
            lemma,
            ..
        }) = self.range_system(codomain)
        {
            return Ok(self
                .out_of_range(said, codomain, inside, lemma, made, system, scope)?
                .built());
        }
        let (Some(from), Some(to)) = (codomain.alone(), system.alone()) else {
            return Ok(None);
        };
        let Some(label) = self
            .bridge_labels()
            .get(&(from.to_string(), to.to_string()))
            .cloned()
        else {
            return Ok(None);
        };
        let push = self.sig(&label).push()[0].to_string();
        let law = self.b.ap(&label, &binds! {push => said}, &[]);
        Ok(Some(self.b.ap(
            "syl",
            &binds! {"ph" => scope, "ps" => t!(said, codomain, "wcel"), "ch" => t!(said, system, "wcel")},
            &[&made, &law],
        )))
    }

    /// The map `named` applied at `point`, where `named` is a define's map
    /// and its rule there is `said`: g(x) for f(x), g the map x ∈ L ↦ f(x).
    /// None where `named` is no map or its rule at the point is something
    /// else.
    pub(super) fn map_read_as(
        &mut self,
        point: &Rpn,
        named: &Rpn,
        said: &Rpn,
    ) -> Option<Rpn> {
        let at = t!(point, named, "cfv");
        let at_term = self.to_term(&at);
        self.applied_map(&at_term)?;
        let body = self.applied_body(&at_term)?;
        (self.rpn(&body) == *said).then_some(at)
    }

    /// ( scope -> said e. system ) from `held`, ( scope -> said e. range ):
    /// the range's lemma (`rules::RANGE_WITHIN`) puts its member in the
    /// system the range lies in, `inside`, and `carried_within` takes it on.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::metamath) fn out_of_range(
        &mut self,
        said: &Rpn,
        range: &Rpn,
        inside: &str,
        lemma: &str,
        held: Proof,
        system: &Rpn,
        scope: &Rpn,
    ) -> Checked<Route<Proof>> {
        let claim = t!(said, range, "wcel");
        let says = self.statement(lemma);
        let Some(binding) = fit(
            &says.children()[0],
            &self.to_term(&claim),
            &Binding::new(),
            &names_of(&says),
        ) else {
            return Ok(Route::no(format!("{lemma} does not take {claim}")));
        };
        let law = self.b.ap(lemma, &self.spelt(&binding), &[]);
        let proof = self.b.ap(
            "syl",
            &binds! {"ph" => scope, "ps" => &claim, "ch" => t!(said, inside, "wcel")},
            &[&held, &law],
        );
        self.carried_within(said, inside, system, proof, scope)
    }

    /// The lemmas `rules::CARRIERS` names, which take a thing in one number
    /// system to another, by the two systems.
    pub(super) fn bridge_labels(&mut self) -> IndexMap<(String, String), String> {
        if self.bridges.is_none() {
            let mut bridges = IndexMap::new();
            for label in rules::CARRIERS.iter().map(|l| l.to_string()) {
                let whole = self.statement(&label);
                let (given, gives) = (&whole.children()[0], &whole.children()[1]);
                // Keyed by the two systems' labels: a carrier takes a thing in
                // one number system, a constant, to another.
                let (Some(from), Some(to)) = (
                    self.rpn(&given.children()[1]).alone(),
                    self.rpn(&gives.children()[1]).alone(),
                ) else {
                    continue;
                };
                bridges
                    .entry((from.to_string(), to.to_string()))
                    .or_insert(label);
            }
            self.bridges = Some(bridges);
        }
        self.bridges.clone().unwrap_or_default()
    }

    /// What a line states, sentence by sentence: its own sentences, and
    /// where it obtained names, their memberships, which the scope holds
    /// with the line as their origin.
    pub fn stated_claims(&self, r: &str, facts: &Facts, lines: &Lines) -> Vec<Rpn> {
        let mut out = self.line_writes(r, lines);
        for (said, proof) in facts.entries() {
            if rests_on_only(&proof, r) && !out.contains(&said) {
                out.push(said);
            }
        }
        out
    }

    /// What a line states (`stated_claims`), with each proof under `scope`
    /// where `facts` holds one.
    pub fn stated_by(
        &mut self,
        r: &str,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<IndexMap<Rpn, Option<Proof>>> {
        let mut out: IndexMap<Rpn, Option<Proof>> = IndexMap::new();
        for said in self.stated_claims(r, facts, lines) {
            let held = self.held(facts, &said, scope)?;
            out.insert(said, held);
        }
        Ok(out)
    }
}

/// The variables `term` uses free: each under a `cv` no part around it
/// binds, a part binding a variable being one that holds it as an operand of
/// its own, as set.mm writes a sum's index or a class's letter
/// (`free_moved`); `bound` holds those the parts around it bind.
fn free_variables(term: &Term, bound: &mut Vec<String>) -> BTreeSet<String> {
    if term.label() == Some("cv") {
        return term
            .children()
            .first()
            .and_then(|v| v.variable())
            .filter(|v| !bound.iter().any(|b| b == v))
            .map(|v| BTreeSet::from([v.to_string()]))
            .unwrap_or_default();
    }
    let depth = bound.len();
    bound.extend(
        term.children()
            .iter()
            .filter_map(|c| c.variable().map(String::from)),
    );
    let mut out = BTreeSet::new();
    for child in term.children() {
        out.extend(free_variables(child, bound));
    }
    bound.truncate(depth);
    out
}

/// Whether a kernel term is a set the page lists, as set.mm builds one: a
/// singleton, a pair, a triple, or one of these joined with a singleton.
fn listed_parts(set: &Term) -> bool {
    match (set.label(), set.children()) {
        (Some("csn" | "cpr" | "ctp"), _) => true,
        (Some("cun"), [from, last]) => {
            listed_parts(from) && last.label() == Some("csn")
        }
        _ => false,
    }
}
