//! An order step proved as the checker decided it (`CheckedTheorem::orders`):
//! a plain step from the combination it recorded, each fact at its multiple,
//! and a step with rows, or a requires line naming one manipulation, a row
//! at a time by the manipulation each row names.

use std::cell::RefCell;

use super::*;
use crate::checker::record::{
    Added, MemberBound, Multiple, OrderFact, OrderPart, Weighed,
};
use crate::corpus::proof::Manipulation;

/// A fact a recorded combination adds, as the build proves it: the line it
/// is cited from and the fact as that line says it, with the step's defined
/// names written out as its lines are (`LinesRead`).
#[derive(Clone)]
struct Stands {
    cited: String,
    said: Term,
}

/// The two terms a disequality says differ, in the order it writes them.
struct Apart {
    /// The term written left of ≠.
    left: Rpn,
    /// The term written right of ≠.
    right: Rpn,
}

impl<'a> Elaborator<'a> {
    /// ( scope -> term ) for a plain order step, `term` its claim with its
    /// defined names written out as `lines` are (`read`): each part of the
    /// claim joined by "and", left to right, by the part the checker
    /// recorded for it (`order_part_proof`). A decline where the record holds
    /// no entry for the step, or other parts than the claim.
    pub(super) fn recorded_order(
        &mut self,
        step: &Step,
        term: &Rpn,
        read: &LinesRead,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        let Some(order) = self.checked.orders.get(&step.just.line).cloned() else {
            return Err(self.unreached(
                step.line,
                "the checker recorded no combination for a step adding its facts",
            ));
        };
        let parts: Vec<OrderPart> = order.sentences.into_iter().flatten().collect();
        let mut left = parts.iter();
        let goal = self.to_term(term);
        let made =
            take!(self
                .recorded_joined(step, &goal, &mut left, read, scope, facts, lines)?);
        if left.next().is_some() {
            return Err(self.unreached(
                step.line,
                "the checker recorded more parts than the step's claim has",
            ));
        }
        Ok(Built(made))
    }

    /// ( scope -> goal ), its parts joined by "and" each taken from `parts`
    /// in turn, joined by `jca`.
    #[allow(clippy::too_many_arguments)]
    fn recorded_joined<'p>(
        &mut self,
        step: &Step,
        goal: &Term,
        parts: &mut impl Iterator<Item = &'p OrderPart>,
        read: &LinesRead,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        if let (Some("wa"), [one, other]) = (goal.label(), goal.children()) {
            let first = take!(
                self.recorded_joined(step, one, parts, read, scope, facts, lines)?
            );
            let second =
                take!(self
                    .recorded_joined(step, other, parts, read, scope, facts, lines)?);
            let (a, b) = (self.rpn(one), self.rpn(other));
            return Ok(Built(pf!(self.b; scope, a, b, first, second, "jca")));
        }
        let Some(part) = parts.next() else {
            return Err(self.unreached(
                step.line,
                "the checker recorded fewer parts than the step's claim has",
            ));
        };
        self.order_part_proof(step, part, goal, read, scope, facts, lines)
    }

    /// ( scope -> goal ) for one part of a plain step's claim, as the checker
    /// recorded it: the fact that says a disequality, turned by `necom`
    /// where it says it the other way round; otherwise the facts its
    /// combination adds, each at its multiple (`weighed_proof`).
    #[allow(clippy::too_many_arguments)]
    fn order_part_proof(
        &mut self,
        step: &Step,
        part: &OrderPart,
        goal: &Term,
        read: &LinesRead,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        if let Some(restated) = &part.restates {
            let Some(stands) = self.fact_stands(step, &restated.by, read, lines)?
            else {
                return Ok(Route::no(
                    "the disequality the checker recorded stands nowhere",
                ));
            };
            // A disequality between other terms with the same difference,
            // a − b ≠ 0 of a ≠ b, is the fact taken both ways, each side's
            // bound putting the claim's terms in order (`apart_by_sum`).
            let (theirs, ours) = (self.apart_pair(&stands.said), self.apart_pair(goal));
            let same_terms = match (&theirs, &ours) {
                (
                    Some(Apart { left: a, right: b }),
                    Some(Apart { left: l, right: r }),
                ) => (a == l && b == r) || (a == r && b == l),
                _ => false,
            };
            if !same_terms {
                let each = Weighed::Sum(vec![
                    Multiple {
                        added: Added::Fact(stands.clone()),
                        times: q(1),
                    },
                    Multiple {
                        added: Added::Denied,
                        times: q(1),
                    },
                ]);
                return self
                    .split_proof(&stands, &each, &each, goal, scope, facts, lines);
            }
            let given = take!(self.cited_fact(
                &stands.cited,
                &stands.said,
                scope,
                facts,
                lines
            )?);
            let said = self.rpn(&stands.said);
            let made = match restated.turned {
                false => (said, given),
                true => {
                    let Some(turned) = self.turned_apart(&said, given, scope) else {
                        return Ok(Route::no(
                            "the disequality is no disequality to turn",
                        ));
                    };
                    turned
                }
            };
            return self.carried_to_goal(made, goal, scope, facts);
        }
        let Some(combination) = &part.combination else {
            return Err(self.unreached(
                step.line,
                "the checker recorded no combination for a part of a plain step",
            ));
        };
        let weighed = take!(self.resolved_weighed(step, combination, read, lines)?);
        self.weighed_proof(&weighed, goal, scope, facts, lines)
    }

    /// ( scope -> goal ) by the combination `weighed` of bounds memberships
    /// in hand imply (`DomainSaid::Between`): each membership is a line of
    /// its own, whose bound the combination adds. A decline where one is not
    /// in hand.
    pub(in crate::metamath) fn bounded_by_members(
        &mut self,
        weighed: &Weighed<MemberBound>,
        goal: &Rpn,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<Proof>> {
        let lines = Lines::new();
        let mut stands = Vec::new();
        for bound in weighed.facts() {
            let member = self.term(&bound.member)?;
            let Some(proof) = self.held(held, &member, scope)? else {
                return Ok(self.no("{} is not in hand", &[&member]));
            };
            let cited = format!("member {}", stands.len());
            lines.set(cited.clone(), Line::new(member, proof, Vec::new()));
            let said = self.term(&bound.bound)?;
            stands.push(Stands {
                cited,
                said: self.to_term(&said),
            });
        }
        // `named` meets the facts in the order `facts` lists them.
        let next = RefCell::new(stands.into_iter());
        let Some(weighed) = weighed.named(&|_| next.borrow_mut().next()) else {
            return Ok(Route::no("a bound of the combination has no line"));
        };
        self.weighed_proof(&weighed, &self.to_term(goal), scope, held, &lines)
    }

    /// `found` with each fact the record names resolved to where the build
    /// proves it (`fact_stands`); a decline where one stands nowhere.
    fn resolved_weighed(
        &mut self,
        step: &Step,
        found: &Weighed<OrderFact>,
        read: &LinesRead,
        lines: &Lines,
    ) -> Checked<Route<Weighed<Stands>>> {
        Ok(Built(match found {
            Weighed::Sum(sum) => {
                let mut out = Vec::new();
                for m in sum {
                    out.push(Multiple {
                        added: take!(self.resolved_added(step, &m.added, read, lines)?),
                        times: m.times.clone(),
                    });
                }
                Weighed::Sum(out)
            }
            Weighed::Split { at, below, above } => Weighed::Split {
                at: take!(self.resolved_added(step, at, read, lines)?),
                below: Box::new(
                    take!(self.resolved_weighed(step, below, read, lines)?),
                ),
                above: Box::new(
                    take!(self.resolved_weighed(step, above, read, lines)?),
                ),
            },
        }))
    }

    /// `added` resolved as `resolved_weighed` resolves each fact.
    fn resolved_added(
        &mut self,
        step: &Step,
        added: &Added<OrderFact>,
        read: &LinesRead,
        lines: &Lines,
    ) -> Checked<Route<Added<Stands>>> {
        Ok(match added {
            Added::Denied => Built(Added::Denied),
            Added::Fact(f) => match self.fact_stands(step, f, read, lines)? {
                Some(s) => Built(Added::Fact(s)),
                None => Route::no(
                    "a fact the checker combined stands nowhere the build holds",
                ),
            },
        })
    }

    /// Where the build proves the fact `fact` of `step` from: the line it is
    /// cited from and what that line says, read as the step's lines are
    /// (`read_alike`). None where the step has no such requires line.
    fn fact_stands(
        &mut self,
        step: &Step,
        fact: &OrderFact,
        read: &LinesRead,
        lines: &Lines,
    ) -> Checked<Option<Stands>> {
        let (cited, written) = match fact {
            OrderFact::Line(at) => (
                at.line.clone(),
                self.cited_as_read(step, &at.line, &at.written)?,
            ),
            OrderFact::Define(label) => {
                let Some(said) = self.line_writes(label, lines).into_iter().next()
                else {
                    return Ok(None);
                };
                return Ok(Some(Stands {
                    cited: label.clone(),
                    said: self.to_term(&said),
                }));
            }
            OrderFact::Kind {
                define, written, ..
            } => (define.clone(), self.term(written)?),
            OrderFact::Member { written, .. } => {
                (step.number.to_string(), self.term(written)?)
            }
        };
        let said = self.read_alike(&self.to_term(&written), read);
        Ok(Some(Stands { cited, said }))
    }

    /// ( scope -> b ≠ a ) from `proof` of `said`, ( scope -> a ≠ b ), in
    /// either spelling of ≠ (`necomd`, `neqcomd`), with the statement made.
    /// None where `said` is no disequality.
    fn turned_apart(
        &mut self,
        said: &Rpn,
        proof: Proof,
        scope: &Rpn,
    ) -> Option<(Rpn, Proof)> {
        let term = self.to_term(said);
        match (term.label(), term.children()) {
            (Some("wne"), [a, b]) => {
                let (a, b) = (self.rpn(a), self.rpn(b));
                let made = pf!(self.b; scope, a, b, proof, "necomd");
                Some((t!(b, a, "wne"), made))
            }
            (Some("wn"), [inner]) if inner.label() == Some("wceq") => {
                let (a, b) = (
                    self.rpn(&inner.children()[0]),
                    self.rpn(&inner.children()[1]),
                );
                let made = pf!(self.b; scope, a, b, proof, "neqcomd");
                Some((t!(t!(b, a, "wceq"), "wn"), made))
            }
            _ => None,
        }
    }

    /// The two terms a disequality says differ, in either spelling of ≠;
    /// None for anything else.
    fn apart_pair(&self, term: &Term) -> Option<Apart> {
        match (term.label(), term.children()) {
            (Some("wne"), [a, b]) => Some(Apart {
                left: self.rpn(a),
                right: self.rpn(b),
            }),
            (Some("wn"), [inner]) if inner.label() == Some("wceq") => Some(Apart {
                left: self.rpn(&inner.children()[0]),
                right: self.rpn(&inner.children()[1]),
            }),
            _ => None,
        }
    }

    /// ( scope -> goal ) from `made`, a proof of what it says, carried to the
    /// goal as one claim but for the build's spelling (`written_out_alike`).
    fn carried_to_goal(
        &mut self,
        made: (Rpn, Proof),
        goal: &Term,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let (said, proof) = made;
        let want = self.rpn(goal);
        if said == want {
            return Ok(Built(proof));
        }
        let alike =
            take!(self.written_out_alike(&self.to_term(&said), goal, scope, facts)?);
        Ok(Built(pf!(self.b; scope, said, want, proof, alike, "mpbid")))
    }

    /// ( scope -> goal ) by the combination `weighed`: a sum of facts at
    /// their multiples with the goal denied (`sum_proof`); one without it,
    /// the facts refuting each other (`refuted`); a disequality taken both
    /// ways, the goal shown on each side (`split_proof`); or, for an
    /// equation goal, the goal denied taken both ways, each bound shown and
    /// joined by `letri3` (`joined_bounds`).
    fn weighed_proof(
        &mut self,
        weighed: &Weighed<Stands>,
        goal: &Term,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        match weighed {
            Weighed::Sum(sum) => {
                let denied = sum.iter().any(|m| matches!(m.added, Added::Denied));
                let parts: Vec<Part> = sum
                    .iter()
                    .filter_map(|m| match &m.added {
                        Added::Fact(s) => Some(Part {
                            cited: s.cited.clone(),
                            said: s.said.clone(),
                            times: m.times.clone(),
                        }),
                        Added::Denied => None,
                    })
                    .collect();
                match denied {
                    true => self.sum_proof(&parts, goal, scope, facts, lines),
                    false => self.refuted(&parts, goal, scope, facts, lines),
                }
            }
            Weighed::Split {
                at: Added::Fact(at),
                below,
                above,
            } => self.split_proof(at, below, above, goal, scope, facts, lines),
            Weighed::Split {
                at: Added::Denied,
                below,
                above,
            } => {
                let Some((a, b, "=")) = order_sides(goal) else {
                    return Ok(Route::no(
                        "the claim denied splits, and it is no equation",
                    ));
                };
                let (a, b) = (self.rpn(&a), self.rpn(&b));
                // Below, a < b is the claim denied's reading, so the facts
                // refute it: b ≤ a. Above, b < a, so a ≤ b.
                let down = self.to_term(&t!(b, a, "cle", "wbr"));
                let up = self.to_term(&t!(a, b, "cle", "wbr"));
                let pd = take!(self.weighed_proof(below, &down, scope, facts, lines)?);
                let pu = take!(self.weighed_proof(above, &up, scope, facts, lines)?);
                self.joined_bounds(&a, &b, pu, pd, goal, scope, facts)
                    .map(Built)
            }
        }
    }

    /// The number `spare` is; None where it holds an atom. Atoms that are
    /// products are read as polynomials, so that (−c)·(1/n) and c·(1/n),
    /// two atoms of a linear expression, add to nothing.
    fn constant_left(&self, spare: &linear::Linear) -> Option<Q> {
        let labels = &self.b.flabel;
        let whole = spare
            .weight
            .iter()
            .map(|(atom, weight)| {
                field::read(&self.to_term(atom), labels)
                    .times(&field::Quotient::whole(field::constant(weight.clone())))
            })
            .fold(
                field::Quotient::whole(field::constant(spare.constant.clone())),
                |sum, one| sum.plus(&one),
            );
        field::exactly(&whole.over, &whole.under)?.constant_value()
    }

    /// ( scope -> goal ) from `parts`, each at its multiple, with the goal
    /// denied taken once: `combination` of an order, what is left over a
    /// constant; one equation at a whole multiple, `one_equation_scaled`;
    /// a denied order, the order that holds instead turned round by `ltnle`
    /// or `lenlt`.
    fn sum_proof(
        &mut self,
        parts: &[Part],
        goal: &Term,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        if let (Some("wn"), [inner]) = (goal.label(), goal.children()) {
            if inner.label() == Some("wceq") {
                return self.apart_by_sum(parts, inner, scope, facts, lines);
            }
            let Some((a, b, how)) = order_sides(inner).filter(|s| s.2 != "=") else {
                return Ok(Route::no("what is denied states no order"));
            };
            let (a, b) = (self.rpn(&a), self.rpn(&b));
            let (turns, rel) = match how {
                "<=" => ("ltnle", "clt"),
                _ => ("lenlt", "cle"),
            };
            let instead = t!(b, a, rel, "wbr");
            let held = take!(self.sum_proof(
                parts,
                &self.to_term(&instead),
                scope,
                facts,
                lines
            )?);
            let term = self.rpn(goal);
            return Ok(Built(
                self.turned_order(&a, &b, turns, instead, term, held, scope, facts)?,
            ));
        }
        let Some((left, right, how)) = order_sides(goal) else {
            return Ok(Route::no("the claim states no relation"));
        };
        if how == "=" {
            return Ok(Route::no("an equation is shown as its two bounds"));
        }
        let labels = self.b.flabel.clone();
        let Some(claim) = linear::fact(goal, &labels) else {
            return Ok(Route::no("the claim is not linear"));
        };
        let mut spare = claim.side.clone();
        for part in parts {
            let Some(one) = linear::fact(&part.said, &labels) else {
                return Ok(Route::no("a combined fact is not linear"));
            };
            spare = spare.minus(&one.side.scaled(&part.times));
        }
        let Some(spare) = self.constant_left(&spare) else {
            return Ok(Route::no("what is left over is not a constant"));
        };
        let (left, right) = (self.rpn(&left), self.rpn(&right));
        if let [only] = parts {
            let equation =
                linear::fact(&only.said, &labels).is_some_and(|f| f.how == How::Eq);
            if equation && spare.is_zero() && only.times.is_integer() {
                let at = (only.cited.clone(), only.said.clone());
                return self.one_equation_scaled(
                    &at,
                    &only.times,
                    &left,
                    &right,
                    how,
                    scope,
                    facts,
                    lines,
                );
            }
        }
        self.combination(parts, &left, &right, how, &spare, scope, facts, lines)
    }

    /// ( scope -> ¬ l = r ), `equation` being l = r, from `parts`, each at
    /// its multiple, whose sum is a strict order between l and r: l < r
    /// where it leaves l − r over with a constant, r < l where it leaves
    /// r − l, by `ltned` or `gtned`, then `neneqd`.
    fn apart_by_sum(
        &mut self,
        parts: &[Part],
        equation: &Term,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        let labels = self.b.flabel.clone();
        let Some(claim) = linear::fact(equation, &labels) else {
            return Ok(Route::no("the equation denied is not linear"));
        };
        let mut sum = linear::Linear::default();
        for part in parts {
            let Some(one) = linear::fact(&part.said, &labels) else {
                return Ok(Route::no("a combined fact is not linear"));
            };
            sum = sum.plus(&one.side.scaled(&part.times));
        }
        let (l, r) = (
            self.rpn(&equation.children()[0]),
            self.rpn(&equation.children()[1]),
        );
        let (lo, hi, turn) = match (
            claim.side.minus(&sum).constant_only(),
            claim.side.plus(&sum).constant_only(),
        ) {
            (true, _) => (l.clone(), r.clone(), "ltned"),
            (_, true) => (r.clone(), l.clone(), "gtned"),
            _ => return Ok(Route::no("the facts set neither side below the other")),
        };
        let strict = self.to_term(&t!(&lo, &hi, "clt", "wbr"));
        let below = take!(self.sum_proof(parts, &strict, scope, facts, lines)?);
        let real = self.membership(&lo, "cr", scope, facts)?;
        let apart = self.b.ap(
            turn,
            &binds! {"ph" => scope, "A" => &lo, "B" => &hi},
            &[&real, &below],
        );
        Ok(Built(self.b.ap(
            "neneqd",
            &binds! {"ph" => scope, "A" => &l, "B" => &r},
            &[&apart],
        )))
    }

    /// ( scope -> term ) from `held`, ( scope -> instead ), where `instead`,
    /// the order b `rel` a, denies what `term` denies: by `turns`.
    #[allow(clippy::too_many_arguments)]
    fn turned_order(
        &mut self,
        a: &Rpn,
        b: &Rpn,
        turns: &str,
        instead: Rpn,
        term: Rpn,
        held: Proof,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Proof> {
        let rb = self.membership(b, "cr", scope, facts)?;
        let ra = self.membership(a, "cr", scope, facts)?;
        let law = self.b.ap(turns, &binds! {"A" => b, "B" => a}, &[]);
        let turn = self.b.ap(
            "syl2anc",
            &binds! {"ph" => scope, "ps" => t!(b, "cr", "wcel"), "ch" => t!(a, "cr", "wcel"), "th" => t!(instead, term, "wb")},
            &[&rb, &ra, &law],
        );
        Ok(self.b.ap(
            "mpbid",
            &binds! {"ph" => scope, "ps" => &instead, "ch" => &term},
            &[&held, &turn],
        ))
    }

    /// ( scope -> goal ) where `parts` refute each other without the goal:
    /// the first order among them is denied by the rest, each at its
    /// multiple over that order's, and the two give the goal (`pm2.21dd`).
    fn refuted(
        &mut self,
        parts: &[Part],
        goal: &Term,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        let Some(j) = parts
            .iter()
            .position(|p| order_sides(&p.said).is_some_and(|s| s.2 != "="))
        else {
            return Ok(Route::no("the facts refute each other by equations alone"));
        };
        let denied = &parts[j];
        let rest: Vec<Part> = parts
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != j)
            .map(|(_, p)| Part {
                cited: p.cited.clone(),
                said: p.said.clone(),
                times: &p.times / &denied.times,
            })
            .collect();
        let said = self.rpn(&denied.said);
        let not_said = self.to_term(&t!(&said, "wn"));
        let refuting = take!(self.sum_proof(&rest, &not_said, scope, facts, lines)?);
        let given =
            take!(self.cited_fact(&denied.cited, &denied.said, scope, facts, lines)?);
        let term = self.rpn(goal);
        Ok(Built(
            pf!(self.b; scope, said, term, given, refuting, "pm2.21dd"),
        ))
    }

    /// ( scope -> goal ) on each side of the disequality `at`, ¬ a = b: by
    /// `lttri2`, a < b or b < a, each side's bound standing as a line of its
    /// own at a scope one wider, the goal shown there by that side's
    /// combination, in which `at` stands for the bound, and `mpjaodan`
    /// joins the two.
    #[allow(clippy::too_many_arguments)]
    fn split_proof(
        &mut self,
        at: &Stands,
        below: &Weighed<Stands>,
        above: &Weighed<Stands>,
        goal: &Term,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        let said = &at.said;
        if said.variable().is_some()
            || said.label() != Some("wn")
            || said.children()[0].label() != Some("wceq")
        {
            return Ok(Route::no("what splits is not a denied equation"));
        }
        let pair = said.children()[0].clone();
        let (a, b) = (self.rpn(&pair.children()[0]), self.rpn(&pair.children()[1]));
        let (low, high) = (t!(a, b, "clt", "wbr"), t!(b, a, "clt", "wbr"));
        let given = take!(self.cited_fact(&at.cited, said, scope, facts, lines)?);
        let turned = self.b.ap(
            "neqned",
            &binds! {"ph" => scope, "A" => &a, "B" => &b},
            &[&given],
        );
        let ra = self.membership(&a, "cr", scope, facts)?;
        let rb = self.membership(&b, "cr", scope, facts)?;
        let law = self.b.ap("lttri2", &binds! {"A" => &a, "B" => &b}, &[]);
        let split = self.b.ap(
            "syl2anc",
            &binds! {"ph" => scope, "ps" => t!(a, "cr", "wcel"), "ch" => t!(b, "cr", "wcel"),
            "th" => t!(t!(a, b, "wne"), t!(low, high, "wo"), "wb")},
            &[&ra, &rb, &law],
        );
        let whether = self.b.ap(
            "mpbid",
            &binds! {"ph" => scope, "ps" => t!(a, b, "wne"), "ch" => t!(low, high, "wo")},
            &[&turned, &split],
        );
        let at_rpn = self.rpn(&at.said);
        let sides = self.frames_kept(|me| -> Checked<Route<Vec<Proof>>> {
            let mut sides = Vec::new();
            for (bound, side) in [(&low, below), (&high, above)] {
                let (inner, lifted) = me.widen(scope, facts, bound, None);
                let proof = me
                    .held(&lifted, bound, &inner)?
                    .expect("the bound just laid down");
                // The bound stands as a line named by its own text, and the
                // side's combination takes it where it names the
                // disequality.
                let name = bound.to_string();
                let held = lines.copy();
                held.set(name.clone(), Line::new(bound.clone(), proof, Vec::new()));
                // A line the side adds that the scope holds no copy of, the
                // equation a row rewrites a side by, was proved at `scope`
                // itself, and is carried in here (`carried`).
                for fact in side.facts() {
                    let Some(line) = me.line_written(&fact.cited, lines) else {
                        continue;
                    };
                    if facts.line_proof(&fact.cited, &line.claim).is_some() {
                        continue;
                    }
                    if let Some(proof) =
                        me.lifted_to(&line.claim, &line.proof, scope, &inner)
                    {
                        let kept = lines.get(&fact.cited).expect("a line written");
                        held.set(
                            fact.cited.clone(),
                            kept.restated(line.claim.clone(), proof),
                        );
                    }
                }
                let reading = Stands {
                    cited: name,
                    said: me.to_term(bound),
                };
                let here = me.with_reading(side, &at.cited, &at_rpn, &reading);
                sides.push(take!(
                    me.weighed_proof(&here, goal, &inner, &lifted, &held)?
                ));
            }
            Ok(Built(sides))
        })?;
        let sides = take!(sides);
        let term = self.rpn(goal);
        Ok(Built(self.b.ap(
            "mpjaodan",
            &binds! {"ph" => scope, "ps" => &low, "ch" => &term, "th" => &high},
            &[&sides[0], &sides[1], &whether],
        )))
    }

    /// ( scope -> term ) for an `inequalities` step with rows: the first row
    /// from the line it cites, each row after it from the row above by the
    /// manipulation its reason names (`row_from`), and the last row carried
    /// to the claim as it is written.
    pub(super) fn rows_proved(
        &mut self,
        step: &Step,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        let Some(cut) = rows(&step.just, &self.thm.path) else {
            return Ok(Route::no("the step writes no rows"));
        };
        let here = lines.copy();
        let mut above: Option<(Rpn, Proof)> = None;
        let mut last_line = step.just.line;
        for row in cut? {
            last_line = row.line;
            let node = self.read_one(&row.formula)?;
            let said = self.term(&node)?;
            let made = match (&row.reason, above.take()) {
                (RowReason::Cited(r), None) => {
                    take!(self.cited_fact(
                        r,
                        &self.to_term(&said),
                        scope,
                        facts,
                        &here
                    )?)
                }
                (reason, Some(was)) if !matches!(reason, RowReason::Cited(_)) => {
                    take!(self.row_from(
                        step, reason, was, &said, row.line, scope, facts, &here
                    )?)
                }
                _ => {
                    return Err(self.unreached(
                        row.line,
                        "only the first row cites a line, and it is the first",
                    ))
                }
            };
            above = Some((said, made));
        }
        let Some((said, proof)) = above else {
            return Ok(Route::no("the step writes no rows"));
        };
        // The last row as the record says the step reads it, with its
        // identity elements dropped (`DroppedIn::Row`), which is how it
        // meets the claim as the step reads it.
        let last = match self.row_read(step, &[last_line], &said, scope, facts)? {
            Some(r) => {
                let read = self.rpn(&r.to);
                let carried = pf!(self.b; scope, said, read, proof, r.proof, "mpbid");
                (read, carried)
            }
            None => (said, proof),
        };
        self.carried_to_goal(last, &self.to_term(term), scope, facts)
    }

    /// ( scope -> term ) for a requires line naming one manipulation of the
    /// line it cites: that line's relation, where the checker recorded it
    /// stands (`CheckedTheorem::orders`), taken to the claim by the
    /// manipulation as a row would be (`row_from`).
    pub(super) fn manipulated(
        &mut self,
        step: &Step,
        made: &Manipulation,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        let first = self
            .checked
            .orders
            .get(&step.just.line)
            .and_then(|o| o.sentences.first()?.first()?.uses.first().cloned());
        let Some(first) = first else {
            return Err(self.unreached(
                step.line,
                "the checker recorded no line a manipulation starts from",
            ));
        };
        let read = LinesRead::default();
        let Some(stands) = self.fact_stands(step, &first, &read, lines)? else {
            return Ok(Route::no(
                "the line a manipulation starts from stands nowhere",
            ));
        };
        let given =
            take!(self.cited_fact(&stands.cited, &stands.said, scope, facts, lines)?);
        let reason = made.as_row(&self.thm.path, step.line);
        let was = (self.rpn(&stands.said), given);
        let here = lines.copy();
        self.row_from(step, &reason, was, term, step.line, scope, facts, &here)
    }

    /// ( scope -> term ) for an `antisymmetry` step, `a = b`, from the line
    /// the checker recorded as saying a ≤ b and the one saying b ≤ a
    /// (`CheckedTheorem::antisymmetric`), joined by `letri3`.
    pub(super) fn recorded_antisymmetry(
        &mut self,
        step: &Step,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        let Some(recorded) = self.checked.antisymmetric.get(&step.just.line).cloned()
        else {
            return Err(self.unreached(
                step.line,
                "the checker recorded no bounds for an antisymmetry step",
            ));
        };
        let goal = self.to_term(term);
        let Some((a, b, "=")) = order_sides(&goal) else {
            return Ok(Route::no("an antisymmetry step claims no equation"));
        };
        let (a, b) = (self.rpn(&a), self.rpn(&b));
        let (up, down) = (t!(a, b, "cle", "wbr"), t!(b, a, "cle", "wbr"));
        let pu = take!(self.cited_fact(
            &recorded.below.line,
            &self.to_term(&up),
            scope,
            facts,
            lines
        )?);
        let pd = take!(self.cited_fact(
            &recorded.above.line,
            &self.to_term(&down),
            scope,
            facts,
            lines
        )?);
        self.joined_bounds(&a, &b, pu, pd, &goal, scope, facts)
            .map(Built)
    }

    /// ( scope -> said ) from `was`, the row above and its proof, by the
    /// manipulation `reason` names: a weakening by `ltled`, `eqled` or
    /// `ltned`; a restatement turning an equation or a disequality round;
    /// adding a term, multiplying by a number, or writing a side another
    /// way, as the row above at the multiple the reason gives (1, or the
    /// number multiplied by, its size for an order), with each side an
    /// `algebra` row rewrites as an equation the algebra method proves.
    #[allow(clippy::too_many_arguments)]
    fn row_from(
        &mut self,
        step: &Step,
        reason: &RowReason,
        was: (Rpn, Proof),
        said: &Rpn,
        line: usize,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        let (before, proof) = was;
        if before == *said {
            return Ok(Built(proof));
        }
        // Each row as the record says the step reads it, with its identity
        // elements dropped (`DroppedIn::Row`): the row above carried to it,
        // and this row carried back from it.
        if let Some(r) = self.row_read(step, &[line], &before, scope, facts)? {
            let read = self.rpn(&r.to);
            let carried = pf!(self.b; scope, before, read, proof, r.proof, "mpbid");
            return self.row_from(
                step,
                reason,
                (read, carried),
                said,
                line,
                scope,
                facts,
                lines,
            );
        }
        if let Some(r) = self.row_read(step, &[line], said, scope, facts)? {
            let read = self.rpn(&r.to);
            let made = take!(self.row_from(
                step,
                reason,
                (before, proof),
                &read,
                line,
                scope,
                facts,
                lines
            )?);
            return Ok(Built(
                pf!(self.b; scope, said, read, made, r.proof, "mpbird"),
            ));
        }
        // A distance's two points stand in no order, and a row is read by
        // its terms as they are spelt: where the checker found the row above
        // and this row to write a pair both ways round
        // (`CheckedTheorem::rows_commuted`), both are taken with every such
        // pair in order, and the row carried back after.
        let (above_term, row_term) = (self.to_term(&before), self.to_term(said));
        let commuted = self
            .checked
            .rows_commuted
            .get(&line)
            .is_some_and(|ns| !ns.is_empty());
        let (ordered_above, ordered_row) = match commuted {
            true => (
                self.pairs_in_order(&above_term),
                self.pairs_in_order(&row_term),
            ),
            false => (above_term, row_term),
        };
        let (above_rpn, row_rpn) = (self.rpn(&ordered_above), self.rpn(&ordered_row));
        if above_rpn != before || row_rpn != *said {
            let proof = take!(self.carried_to_goal(
                (before, proof),
                &ordered_above,
                scope,
                facts
            )?);
            let made = take!(self.row_from(
                step,
                reason,
                (above_rpn.clone(), proof),
                &row_rpn,
                line,
                scope,
                facts,
                lines
            )?);
            return self.carried_to_goal(
                (row_rpn, made),
                &self.to_term(said),
                scope,
                facts,
            );
        }
        let above = ordered_above;
        let row = ordered_row;
        match reason {
            RowReason::Weakening => {
                return self.weakened_row(&above, proof, &row, scope, facts)
            }
            RowReason::Restate => {
                return self.restated_row(&before, proof, &row, scope, facts)
            }
            _ => {}
        }
        let equation = order_sides(&above).is_some_and(|s| s.2 == "=");
        let times = match reason {
            RowReason::Multiplying(c) => {
                let node = self.read_one(c)?;
                let by = self.term(&node)?;
                let Value::Exact(value) =
                    take!(field::closed_value(&self.to_term(&by)))
                else {
                    return Ok(Route::no("a row multiplies by no exact number"));
                };
                match equation {
                    true => value,
                    false => value.abs(),
                }
            }
            _ => q(1),
        };
        // The row above stands as a line of its own, as each side equation
        // an `algebra` row rests on does.
        let label = format!("row {line}");
        lines.set(label.clone(), Line::new(before.clone(), proof, Vec::new()));
        let mut parts = vec![Part {
            cited: label,
            said: above.clone(),
            times,
        }];
        if matches!(reason, RowReason::Algebra) {
            // `≠` is an equation denied, and its sides are the equation's.
            let related = |t: &Term| match (t.label(), t.children()) {
                (Some("wn"), [inner]) => inner.clone(),
                _ => t.clone(),
            };
            let (above, row) = (related(&above), related(&row));
            for (side, sign) in [(0, -1), (1, 1)] {
                let was_side = self.rpn(&above.children()[side]);
                let now_side = self.rpn(&row.children()[side]);
                if was_side == now_side {
                    continue;
                }
                let rewrite = t!(&was_side, &now_side, "wceq");
                let made = match self.prove_field(None, &rewrite, scope, facts, lines)? {
                    Built(made) => made,
                    Declined(d) => {
                        return Err(self.defect(
                            line,
                            format!(
                                "the algebra row of {} rewrites {} as {}, which algebra does not prove: {}",
                                step.called(),
                                self.render(&was_side),
                                self.render(&now_side),
                                self.say(&d)
                            ),
                        ))
                    }
                };
                let name = format!("row {line} side {side}");
                lines.set(name.clone(), Line::new(rewrite.clone(), made, Vec::new()));
                parts.push(Part {
                    cited: name,
                    said: self.to_term(&rewrite),
                    times: q(sign),
                });
            }
        }
        if self.apart_pair(&above).is_some() && self.apart_pair(&row).is_some() {
            return self.apart_row(parts, &row, scope, facts, lines);
        }
        if !order_sides(&row).is_some_and(|s| s.2 == "=") {
            return self.sum_proof(&parts, &row, scope, facts, lines);
        }
        // An equation row is its two bounds, each the row above's at the
        // multiple, the second taken the other way.
        let Some((a, b, _)) = order_sides(&row) else {
            return Ok(Route::no("the row states no relation"));
        };
        let (a, b) = (self.rpn(&a), self.rpn(&b));
        let turned: Vec<Part> = parts
            .iter()
            .map(|p| Part {
                cited: p.cited.clone(),
                said: p.said.clone(),
                times: -p.times.clone(),
            })
            .collect();
        let pu = take!(self.sum_proof(
            &parts,
            &self.to_term(&t!(a, b, "cle", "wbr")),
            scope,
            facts,
            lines
        )?);
        let pd = take!(self.sum_proof(
            &turned,
            &self.to_term(&t!(b, a, "cle", "wbr")),
            scope,
            facts,
            lines
        )?);
        self.joined_bounds(&a, &b, pu, pd, &row, scope, facts)
            .map(Built)
    }

    /// ( scope -> row ), a disequality, from `parts`: the disequality above
    /// it at its multiple, and the equation of each side rewritten. The one
    /// above is taken both ways (`split_proof`): below, its bound and the
    /// equations at their multiples set the row's one side under the other,
    /// and above, with each equation the other way, over it.
    fn apart_row(
        &mut self,
        parts: Vec<Part>,
        row: &Term,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        let [above, equations @ ..] = parts.as_slice() else {
            return Ok(Route::no("a row with none above it"));
        };
        let stands = |p: &Part| {
            Added::Fact(Stands {
                cited: p.cited.clone(),
                said: p.said.clone(),
            })
        };
        let side = |sign: Q| {
            let mut sum = vec![
                Multiple {
                    added: Added::Denied,
                    times: q(1),
                },
                Multiple {
                    added: stands(above),
                    times: above.times.clone(),
                },
            ];
            sum.extend(equations.iter().map(|p| Multiple {
                added: stands(p),
                times: &p.times * &sign,
            }));
            Box::new(Weighed::Sum(sum))
        };
        let split = Weighed::Split {
            at: stands(above),
            below: side(q(1)),
            above: side(q(-1)),
        };
        self.weighed_proof(&split, row, scope, facts, lines)
    }

    /// ( scope -> row ) from `proof` of `above` by a `weakening` row: a < b
    /// or a = b to a ≤ b (`ltled`, `eqled`), or a < b to a ≠ b or b ≠ a
    /// (`ltned`, `gtned`, then `neneqd` for ≠ written as a denied equation).
    fn weakened_row(
        &mut self,
        above: &Term,
        proof: Proof,
        row: &Term,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let Some((a, b, how)) = order_sides(above) else {
            return Ok(Route::no("a weakening of no relation"));
        };
        let (a, b) = (self.rpn(&a), self.rpn(&b));
        let want = self.rpn(row);
        if want == t!(&a, &b, "cle", "wbr") {
            let ra = self.membership(&a, "cr", scope, facts)?;
            return Ok(Built(match how {
                "<" => {
                    let rb = self.membership(&b, "cr", scope, facts)?;
                    self.b.ap(
                        "ltled",
                        &binds! {"ph" => scope, "A" => &a, "B" => &b},
                        &[&ra, &rb, &proof],
                    )
                }
                _ => self.b.ap(
                    "eqled",
                    &binds! {"ph" => scope, "A" => &a, "B" => &b},
                    &[&ra, &proof],
                ),
            }));
        }
        if how == "=" && want == t!(&b, &a, "cle", "wbr") {
            let turned = pf!(self.b; scope, a, b, proof, "eqcomd");
            let rb = self.membership(&b, "cr", scope, facts)?;
            return Ok(Built(self.b.ap(
                "eqled",
                &binds! {"ph" => scope, "A" => &b, "B" => &a},
                &[&rb, &turned],
            )));
        }
        let Some(Apart { left: x, right: y }) =
            self.apart_pair(row).filter(|_| how == "<")
        else {
            return Ok(Route::no("a weakening this build does not write"));
        };
        let ra = self.membership(&a, "cr", scope, facts)?;
        let (made, lo, hi) = match (x == a, x == b) {
            (true, _) => ("ltned", a.clone(), b.clone()),
            (_, true) => ("gtned", a.clone(), b.clone()),
            _ => return Ok(Route::no("the weakening names other terms")),
        };
        let apart = self.b.ap(
            made,
            &binds! {"ph" => scope, "A" => &lo, "B" => &hi},
            &[&ra, &proof],
        );
        Ok(Built(match row.label() {
            Some("wne") => apart,
            _ => pf!(self.b; scope, x, y, apart, "neneqd"),
        }))
    }

    /// ( scope -> row ) from `proof` of `above` by a `restate` row: an
    /// equation turned round (`eqcomd`), a disequality turned round
    /// (`turned_apart`), or an order read from its other side, which set.mm
    /// writes alike, carried as one claim but for the build's spelling.
    fn restated_row(
        &mut self,
        above: &Rpn,
        proof: Proof,
        row: &Term,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let term = self.to_term(above);
        if let (Some("wceq"), [a, b]) = (term.label(), term.children()) {
            let (a, b) = (self.rpn(a), self.rpn(b));
            let turned = pf!(self.b; scope, a, b, proof, "eqcomd");
            return self.carried_to_goal((t!(b, a, "wceq"), turned), row, scope, facts);
        }
        if let Some(turned) = self.turned_apart(above, proof.clone(), scope) {
            return self.carried_to_goal(turned, row, scope, facts);
        }
        self.carried_to_goal((above.clone(), proof), row, scope, facts)
    }

    /// `weighed` with the fact cited from `cited` as `said` read as
    /// `reading`, the side of a split it stands for there.
    fn with_reading(
        &self,
        weighed: &Weighed<Stands>,
        cited: &str,
        said: &Rpn,
        reading: &Stands,
    ) -> Weighed<Stands> {
        weighed
            .named(&|s: &Stands| {
                let same = s.cited == cited && self.rpn(&s.said) == *said;
                Some(if same { reading.clone() } else { s.clone() })
            })
            .expect("every fact keeps a place")
    }
}
