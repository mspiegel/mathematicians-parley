//! The value a step citing a define by recursion takes: F at a point, by
//! the rule the checker recorded (`CheckedTheorem::recursion_steps`).
//!
//! F is frecs(T, D, G) (`metamath::recursion`), and `frr2` says F(X) is
//! G(X, F restricted below X). G is taken at those two (`ovmpog`), which
//! gives the if-chain of the define's rules at X; the conditions of the
//! rules written before the one recorded fail, and the recorded rule's
//! holds. What is left is its value with each letter its head binds read
//! as a place of X, and each call a value of F restricted. The places are
//! taken out of X (`op1stg`, `op2ndg`), and a call's value is F's at the
//! same point (`fvres`), the point being below X in the order T by the
//! argument the checker recorded (`CallBelow::at`), or outside D, where
//! both are empty (`ndmfv`).

use std::mem;

use super::*;
use crate::checker::record::{CallBelow, DefineSide, RecursionStep};
use crate::corpus::{ArgumentRole, HeadArgument, RecursionRule};
use crate::metamath::recursion::{part_of, Lexical, Order, Recurrence};
use crate::metamath::tables::Row;

/// A term proved equal to another under the scope.
struct Equal {
    /// What the term is.
    to: Rpn,
    /// ( scope -> term = to ).
    proof: Proof,
}

/// One argument of the recorded rule's head at the point X: the place of
/// X holding it, and what it is there.
struct Place {
    /// The term taking it out of X, 2nd(1st(X)).
    place: Rpn,
    /// The value the claim gives it, n + 1.
    value: Rpn,
    /// ( scope -> place = value ).
    proof: Proof,
}

/// A call of the define's names in the recorded rule, as G gives it at
/// X and as the step's value writes it.
struct Call {
    /// The call as G gives it, its name's part of ( P ` Y ), P being F
    /// restricted below X.
    from: Rpn,
    /// ( P ` Y ).
    inner: Rpn,
    /// Y with each place and letter read as its value, and each call inside
    /// it as its name applied.
    at: Rpn,
    /// The parts taken of F's value for the name, outside first.
    path: Vec<String>,
    /// The name applied at the arguments `at` makes, as the page writes
    /// the call.
    to: Rpn,
}

/// What the recursion's function is taken at, and what the step rests on
/// there (`Elaborator::recursion_value`).
struct Taken<'r> {
    made: &'r Recurrence,
    /// The point, X.
    point: Rpn,
    /// F restricted below X, F |` Pred(T, D, X).
    below: Rpn,
    /// ( scope -> ( T Fr D /\ T Se D ) ).
    founded: Proof,
    /// ( scope -> X e. D ).
    inside: Proof,
}

impl<'a> Elaborator<'a> {
    /// A step citing a symbol a define gives by recursion, `f♯⁽¹⁾ = …`: the
    /// side the checker recorded as writing the symbol
    /// (`CheckedTheorem::define_sides`) is the symbol's function at its
    /// index (`symbol_function`), which is the recorded rule's value there
    /// (`recursion_value`), and that is the other side.
    pub(super) fn by_symbol(
        &mut self,
        step: &Step,
        term: &Rpn,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<Proof>> {
        let whole = self.to_term(term);
        let (Some("wceq"), [a, b]) = (whole.label(), whole.children()) else {
            return Err(self.unreached(
                step.line,
                "a symbol given by recursion is cited for a claim that is no equation",
            ));
        };
        let turned = match self.checked.define_sides.get(&step.just.line) {
            Some(DefineSide::Left) => false,
            Some(DefineSide::Right) => true,
            _ => return Err(self.unreached(
                step.line,
                "the checker recorded no side of the equation that writes the symbol",
            )),
        };
        let (one, other) = if turned { (b, a) } else { (a, b) };
        let start = self.itself(&self.rpn(one), scope).proof;
        let (value, proof) = take!(self.recursion_value(one, one, start, scope, held)?);
        if self.rpn(&value) != self.rpn(other) {
            return Ok(Route::no(
                "the recorded rule's value is not the other side as written",
            ));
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

    /// (value, ( scope -> one = value )) taken one step further where
    /// `value` is a name's part of a recursion's function at a point: the
    /// recorded rule's value there (`recursion_steps`). Any other value is
    /// as it was.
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
        let function = self.rpn(&core.children()[1]);
        let made = self.recursions[&function].clone();
        let Some(step) = self
            .reason_line
            .and_then(|l| self.checked.recursion_steps.get(&l))
            .cloned()
        else {
            return Ok(Route::no("the checker recorded no rule for the step"));
        };
        let Some(rule) = made.said.rules.get(step.rule).cloned() else {
            return Err(
                self.unreached(self.at, "a recorded rule the define does not write")
            );
        };
        let values = self.head_values(&made, &rule, &step)?;
        let point = made.shape.point(&values);
        // The claim's point is the head's as the record reads it: F(1) is
        // F(0 + 1) by the rule at k + 1, its 0 dropped (`SYNTAX.md`, "An
        // identity element goes without saying").
        let (value, proof) = if self.rpn(&core.children()[0]) == point {
            (value.clone(), proof)
        } else {
            let mut padded = t!(point, function, "cfv");
            for part in path.iter().rev() {
                padded = t!(padded, part, "cfv");
            }
            let padded = self.to_term(&padded);
            // Each argument the claim writes otherwise is a closed
            // numeral the head's value works out to.
            let known = Facts::new();
            for (arg, head) in step.args.iter().zip(&values) {
                let written = self.term(arg)?;
                if written == *head {
                    continue;
                }
                if !self.is_closed(&written) || !self.is_closed(head) {
                    return Ok(Route::no("the claim's point is not the rule's head"));
                }
                let same = t!(written, head, "wceq");
                let proof =
                    self.closed_fact(&same, scope, held, "a recursion's head", None)?;
                self.know(&known, same, proof);
            }
            let moved = take!(self.congruence(
                value,
                &padded,
                scope,
                &known,
                None,
                &Leaf::Rows(vec![Row::Held])
            )?);
            let proof = self.b.ap(
                "eqtrd",
                &binds! {"ph" => scope, "A" => self.rpn(one), "B" => self.rpn(value),
                "C" => self.rpn(&padded)},
                &[&proof, &moved],
            );
            (padded, proof)
        };
        let founded = self.founded(&made, scope)?;
        let inside = take!(self.point_inside(&made, &values, scope, held)?);
        let below = t!(
            function,
            t!(made.domain, made.order.term(), point, "cpred"),
            "cres"
        );
        let taken = Taken {
            made: &made,
            point: point.clone(),
            below,
            founded,
            inside,
        };
        let (state, moved) = take!(self.step_at(&taken, scope, held)?);
        let (part, mut proof) = take!(self.part_of_state(
            one,
            &value,
            proof,
            &path,
            state,
            moved,
            &point,
            &function,
            made.count(),
            scope,
            held
        )?);
        let places = take!(self.places(&made, &point, &values, scope, held)?);
        // The rules of the name before the recorded one fail at X, and the
        // recorded one holds unless it is the last.
        let rules: Vec<RecursionRule> =
            made.said.rules_of(&rule.name).cloned().collect();
        let Some(at) = rules.iter().position(|r| *r == rule) else {
            return Err(self.unreached(self.at, "a recorded rule of another name"));
        };
        let mut chain = part;
        for (q, earlier) in rules.iter().enumerate().take(at + 1) {
            if q == rules.len() - 1 {
                break;
            }
            let (Some("cif"), [condition, then, rest]) =
                (chain.label(), chain.children())
            else {
                return Err(
                    self.unreached(self.at, "a recursion's rules as no if-chain")
                );
            };
            let (condition, then, rest) =
                (condition.clone(), then.clone(), rest.clone());
            let cond = self.rpn(&condition);
            let parts =
                binds! {"ph" => &cond, "A" => self.rpn(&then), "B" => self.rpn(&rest)};
            let (asked, taken, lemma) = if q == at {
                let holds =
                    take!(self
                        .head_holds(&made, &rule, &condition, &places, scope, held)?);
                (holds, then, "iftrue")
            } else {
                let fails = take!(self.head_fails(
                    &made, earlier, &rule, &condition, &places, scope, held
                )?);
                (fails, rest, "iffalse")
            };
            let antecedent = match lemma {
                "iftrue" => cond.clone(),
                _ => t!(cond, "wn"),
            };
            let said = t!(self.rpn(&chain), self.rpn(&taken), "wceq");
            let law = self.b.ap(lemma, &parts, &[]);
            let stepped = pf!(self.b; scope, antecedent, said, asked, law, "syl");
            proof = self.b.ap(
                "eqtrd",
                &binds! {"ph" => scope, "A" => self.rpn(one), "B" => self.rpn(&chain), "C" => self.rpn(&taken)},
                &[&proof, &stepped],
            );
            chain = taken;
        }
        let (read, carried) = take!(
            self.rule_read_out(&taken, &rule, &step, &chain, &places, scope, held)?
        );
        proof = self.b.ap(
            "eqtrd",
            &binds! {"ph" => scope, "A" => self.rpn(one), "B" => self.rpn(&chain), "C" => &read},
            &[&proof, &carried],
        );
        Ok(Built((self.to_term(&read), proof)))
    }

    /// The value the claim gives each argument of `rule`'s head, in bracket
    /// order: a numeral the head writes, J + j where it writes k + j and the
    /// record gives k as J, J where it writes a letter, and the claim's own
    /// argument at a parameter.
    fn head_values(
        &mut self,
        made: &Recurrence,
        rule: &RecursionRule,
        step: &RecursionStep,
    ) -> Checked<Vec<Rpn>> {
        let mut indices = step.indices.iter();
        let mut values = Vec::new();
        for (i, head) in rule.head.iter().enumerate() {
            let argument = &made.said.arguments[i];
            if let HeadArgument::Numeral(n) = head {
                values.push(self.numeral(*n)?);
                continue;
            }
            // A letter the head binds: its value in the record where the
            // argument asks a membership, and the claim's argument where it
            // asks none.
            if !argument.asks_member() {
                values.push(self.term(&step.args[i])?);
                continue;
            }
            let Some(entry) = indices.next() else {
                return Err(self.unreached(self.at, "a recorded argument too few"));
            };
            let letter = self.term(&entry.arg)?;
            values.push(match head {
                HeadArgument::Step { by, .. } => {
                    t!(letter, self.numeral(*by)?, "caddc", "co")
                }
                _ => letter,
            });
        }
        Ok(values)
    }

    /// ( scope -> ( T Fr D /\ T Se D ) ): T is well-founded on D
    /// (`order_founded`), and D is a set, so T is set-like on it (`exse`).
    fn founded(&mut self, made: &Recurrence, scope: &Rpn) -> Checked<Proof> {
        let (d, r) = (&made.domain, made.order.term());
        let fr = self.order_founded(&made.order)?;
        let set = self.set_closed(d)?;
        let se = pf!(self.b; t!(d, "cvv", "wcel"), t!(d, r, "wse"), set,
            self.b.ap("exse", &binds! {"A" => d, "R" => &r, "V" => "cvv"}, &[]), "ax-mp");
        let both = self.b.ap(
            "pm3.2i",
            &binds! {"ph" => t!(d, r, "wfr"), "ps" => t!(d, r, "wse")},
            &[&fr, &se],
        );
        Ok(pf!(self.b; t!(t!(d, r, "wfr"), t!(d, r, "wse"), "wa"), scope, both, "a1i"))
    }

    /// T Fr D, with nothing assumed: `<` well-orders ℕ₀ and ℕ (`ltweuz`,
    /// `ltwenn`), membership is well-founded on any set (`zfregfr`), and a
    /// lexical order of two well-founded orders is (`frxp`).
    fn order_founded(&mut self, order: &Order) -> Checked<Proof> {
        match order {
            Order::Less { over, .. } => {
                let we = match over.alone() {
                    Some("cn") => self.step("ltwenn"),
                    Some("cn0") => {
                        let upper = t!("cc0", "cuz", "cfv");
                        let law = self.b.ap(
                            "weeq2",
                            &binds! {"A" => "cn0", "B" => &upper, "R" => "clt"},
                            &[],
                        );
                        let same = pf!(self.b; t!("cn0", upper, "wceq"),
                            t!(t!("cn0", "clt", "wwe"), t!(upper, "clt", "wwe"), "wb"),
                            self.step("nn0uz"), law, "ax-mp");
                        let upper_we = self.b.ap("ltweuz", &binds! {"A" => "cc0"}, &[]);
                        self.b.ap(
                            "mpbir",
                            &binds! {"ph" => t!("cn0", "clt", "wwe"), "ps" => t!(upper, "clt", "wwe")},
                            &[&upper_we, &same],
                        )
                    }
                    _ => {
                        return Err(self.unreached(
                            self.at,
                            "a recursion whose index runs over neither ℕ₀ nor ℕ",
                        ))
                    }
                };
                Ok(
                    pf!(self.b; t!(over, "clt", "wwe"), t!(over, "clt", "wfr"), we,
                    self.b.ap("wefr", &binds! {"A" => over, "R" => "clt"}, &[]), "ax-mp"),
                )
            }
            Order::Membership { over } => {
                Ok(self.b.ap("zfregfr", &binds! {"A" => over}, &[]))
            }
            Order::Lexical(l) => {
                let first = self.order_founded(&l.first)?;
                let second = self.order_founded(&l.second)?;
                let (a, b) = (l.first.over(), l.second.over());
                let (r, s) = (l.first.term(), l.second.term());
                let law = self.b.ap(
                    "frxp",
                    &binds! {"x" => &l.x, "y" => &l.y, "A" => &a, "B" => &b, "R" => &r,
                    "S" => &s, "T" => order.term()},
                    &[&pf!(self.b; order.term(), "eqid")],
                );
                Ok(self.b.ap(
                    "mp2an",
                    &binds! {"ph" => t!(a, r, "wfr"), "ps" => t!(b, s, "wfr"),
                    "ch" => t!(order.over(), order.term(), "wfr")},
                    &[&first, &second, &law],
                ))
            }
        }
    }

    /// D e. _V for a set of points: a product of sets, each a number
    /// system set.mm says is a set (`CLOSED_SETHOOD`).
    fn set_closed(&mut self, d: &Rpn) -> Checked<Proof> {
        match self.closed_set(&self.to_term(d)) {
            Built(p) => Ok(p),
            Declined(why) => Err(why.into_problem(&self.thm.path, self.at)),
        }
    }

    /// ( scope -> X e. D ), X the point `values` make: each value in its
    /// argument's set, and the pairs in the products (`opelxpi`).
    fn point_inside(
        &mut self,
        made: &Recurrence,
        values: &[Rpn],
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<Proof>> {
        let mut members = Vec::new();
        for (value, over) in values.iter().zip(&made.over) {
            let asked = self.to_term(&t!(value, over, "wcel"));
            members.push(take!(self.settle(&asked, scope, held, 3)?));
        }
        let shape = &made.shape;
        let of = |role: ArgumentRole| shape.places(role);
        let indices = take!(self.tuple_inside(
            &of(ArgumentRole::Index),
            values,
            made,
            &members,
            scope
        ));
        if !shape.has_parameters() {
            return Ok(Built(indices.proof));
        }
        let parameters = take!(self.tuple_inside(
            &of(ArgumentRole::Parameter),
            values,
            made,
            &members,
            scope
        ));
        Ok(Built(self.pair_inside(&indices, &parameters, scope)))
    }

    /// The tuple the arguments at `places` make, nested to the left, in the
    /// product of their sets.
    fn tuple_inside(
        &mut self,
        places: &[usize],
        values: &[Rpn],
        made: &Recurrence,
        members: &[Proof],
        scope: &Rpn,
    ) -> Route<Inside> {
        let Some((&first, rest)) = places.split_first() else {
            return Route::no("a tuple of no arguments");
        };
        let mut out = Inside {
            member: values[first].clone(),
            set: made.over[first].clone(),
            proof: members[first].clone(),
        };
        for &i in rest {
            let next = Inside {
                member: values[i].clone(),
                set: made.over[i].clone(),
                proof: members[i].clone(),
            };
            let proof = self.pair_inside(&out, &next, scope);
            out = Inside {
                member: t!(out.member, next.member, "cop"),
                set: t!(out.set, next.set, "cxp"),
                proof,
            };
        }
        Built(out)
    }

    /// ( scope -> <. a , b >. e. ( A X. B ) ) from a in A and b in B.
    fn pair_inside(&mut self, first: &Inside, second: &Inside, scope: &Rpn) -> Proof {
        let (a, b, c, d) = (&first.member, &second.member, &first.set, &second.set);
        let law = self.b.ap(
            "opelxpi",
            &binds! {"A" => a, "B" => b, "C" => c, "D" => d},
            &[],
        );
        self.b.ap(
            "syl2anc",
            &binds! {"ph" => scope, "ps" => t!(a, c, "wcel"), "ch" => t!(b, d, "wcel"),
            "th" => t!(t!(a, b, "cop"), t!(c, d, "cxp"), "wcel")},
            &[&first.proof, &second.proof, &law],
        )
    }

    /// (G's values at X, ( scope -> ( F ` X ) = them )): `frr2` says F(X)
    /// is G(X, F below X), and `ovmpog` takes G there, over letters of its
    /// own (`Recurrence::free_point`), since F below X holds G.
    fn step_at(
        &mut self,
        taken: &Taken<'_>,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<(Rpn, Proof)>> {
        let made = taken.made;
        let (x, p, f, d, r, g) = (
            &taken.point,
            &taken.below,
            &made.function,
            &made.domain,
            made.order.term(),
            &made.step,
        );
        let founded_claim = t!(t!(d, r, "wfr"), t!(d, r, "wse"), "wa");
        let law = self.b.ap(
            "frr2",
            &binds! {"A" => d, "R" => &r, "F" => f, "G" => g, "X" => x},
            &[&pf!(self.b; f, "eqid")],
        );
        let at_x = t!(x, f, "cfv");
        let in_f = t!(x, p, g, "co");
        let mut recurred = self.b.ap(
            "syl2anc",
            &binds! {"ph" => scope, "ps" => &founded_claim, "ch" => t!(x, d, "wcel"),
            "th" => t!(at_x, in_f, "wceq")},
            &[&taken.founded, &taken.inside, &law],
        );
        // G as its rules spell it, where F spells it apart: the two are one
        // map by renaming, closed (`recurrence`).
        let g = match &made.step_as_written {
            Some(written) => {
                let same = take!(self.step_respelt(g, written)?);
                let turned = self.b.ap(
                    "oveqi",
                    &binds! {"A" => g, "B" => written, "C" => x, "D" => p},
                    &[&same],
                );
                let now = t!(x, p, written, "co");
                let turned = pf!(self.b; t!(in_f, now, "wceq"), scope, turned, "a1i");
                recurred = self.b.ap(
                    "eqtrd",
                    &binds! {"ph" => scope, "A" => &at_x, "B" => &in_f, "C" => &now},
                    &[&recurred, &turned],
                );
                written
            }
            None => g,
        };
        let applied = t!(x, p, g, "co");
        // G over its other letters.
        let (z, w) = (&made.point_letter, &made.function_letter);
        let (a, b) = (&made.free_point, &made.free_function);
        let (zc, wc, ac, bc) = (t!(z, "cv"), t!(w, "cv"), t!(a, "cv"), t!(b, "cv"));
        let rule = self.to_term(&made.step_rule(self));
        let r_rule = self.rpn(&rule);
        let half = self.rpn(&self.restated(&rule, &zc, &ac));
        let fresh = self.rpn(&self.restated(&self.to_term(&half), &wc, &bc));
        let mut ties = Vec::new();
        for (from, to, was, now) in
            [(&zc, &ac, &r_rule, &half), (&wc, &bc, &half, &fresh)]
        {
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
            &binds! {"x" => z, "y" => w, "z" => a, "w" => b, "A" => "cvv", "B" => "cvv",
            "C" => &r_rule, "E" => &half, "D" => &fresh},
            &[&ties[0], &ties[1]],
        );
        let once = self.rpn(&self.restated(&self.to_term(&fresh), &ac, x));
        let state = self.rpn(&self.restated(&self.to_term(&once), &bc, p));
        let mut ties = Vec::new();
        for (from, to, was, now) in [(&ac, x, &fresh, &once), (&bc, p, &once, &state)] {
            let tie =
                self.to_term(&t!(t!(from, to, "wceq"), t!(was, now, "wceq"), "wi"));
            ties.push(take!(self.prove_essential(
                &tie,
                &Rpn::default(),
                &Facts::new()
            )?));
        }
        let evaluate = self.b.ap(
            "ovmpog",
            &binds! {"x" => a, "y" => b, "A" => x, "B" => p, "C" => "cvv", "D" => "cvv",
            "R" => &fresh, "G" => &once, "S" => &state, "F" => g, "H" => "cvv"},
            &[&ties[0], &ties[1], &respelt],
        );
        // X, F below X, and G's values there are sets.
        let x_set = take!(self.set_hood(x, scope, held)?);
        let below_set = self.below_set(taken, scope);
        let state_set = take!(self.set_hood(&state, scope, held)?);
        let evaluated = self.b.ap(
            "syl3anc",
            &binds! {"ph" => scope, "ps" => t!(x, "cvv", "wcel"), "ch" => t!(p, "cvv", "wcel"),
            "th" => t!(state, "cvv", "wcel"), "ta" => t!(applied, state, "wceq")},
            &[&x_set, &below_set, &state_set, &evaluate],
        );
        let moved = self.b.ap(
            "eqtrd",
            &binds! {"ph" => scope, "A" => &at_x, "B" => &applied, "C" => &state},
            &[&recurred, &evaluated],
        );
        Ok(Built((state, moved)))
    }

    /// |- G = G', a recursion's step spelt apart and as its rules spell it:
    /// one map over the same letters and sets, whose rules differ in the
    /// letters they bind alone (`class_alpha`), by `mpoeq3ia`.
    fn step_respelt(&mut self, apart: &Rpn, written: &Rpn) -> Checked<Route<Proof>> {
        let (one, other) = (self.to_term(apart), self.to_term(written));
        let ([x, y, a, b, c], [_, _, _, _, d]) = (one.children(), other.children())
        else {
            return Err(
                self.unreached(self.at, "a recursion's step that is no map of two")
            );
        };
        let Some(inner) = self.rules_respelt(c, d)? else {
            return Ok(Route::no(
                "a symbol's step whose rules are not one by renaming their letters",
            ));
        };
        let (x, y, a, b, c, d) = (
            self.rpn(x),
            self.rpn(y),
            self.rpn(a),
            self.rpn(b),
            self.rpn(c),
            self.rpn(d),
        );
        let held = t!(t!(x, "cv"), a, "wcel", t!(y, "cv"), b, "wcel", "wa");
        let inside = pf!(self.b; t!(c, d, "wceq"), held, inner, "a1i");
        Ok(Built(self.b.ap(
            "mpoeq3ia",
            &binds! {"x" => &x, "y" => &y, "A" => &a, "B" => &b, "C" => &c, "D" => &d},
            &[&inside],
        )))
    }

    /// |- C = D, a recursion's rules as an if-chain, the same conditions
    /// over values that differ in the letters they bind alone: each value
    /// renamed (`class_alpha`) and carried up the chain by `ifeq1` and
    /// `ifeq2`. None where they differ in more.
    fn rules_respelt(&mut self, one: &Term, other: &Term) -> Checked<Option<Proof>> {
        let (a, b) = (self.rpn(one), self.rpn(other));
        if a == b {
            return Ok(Some(self.b.ap("eqid", &binds! {"A" => &a}, &[])));
        }
        let (Some("cif"), Some("cif")) = (one.label(), other.label()) else {
            return self.class_alpha(one, other);
        };
        let ([ph, x, y], [ps, x2, y2]) = (one.children(), other.children()) else {
            return Ok(None);
        };
        if self.rpn(ph) != self.rpn(ps) {
            return Ok(None);
        }
        let (Some(first), Some(second)) =
            (self.rules_respelt(x, x2)?, self.rules_respelt(y, y2)?)
        else {
            return Ok(None);
        };
        let (ph, x, y, x2, y2) = (
            self.rpn(ph),
            self.rpn(x),
            self.rpn(y),
            self.rpn(x2),
            self.rpn(y2),
        );
        let middle = t!(ph, x2, y, "cif");
        let law = self.b.ap(
            "ifeq1",
            &binds! {"ph" => &ph, "A" => &x, "B" => &x2, "C" => &y},
            &[],
        );
        let there =
            pf!(self.b; t!(x, x2, "wceq"), t!(a, middle, "wceq"), first, law, "ax-mp");
        let law = self.b.ap(
            "ifeq2",
            &binds! {"ph" => &ph, "A" => &y, "B" => &y2, "C" => &x2},
            &[],
        );
        let rest =
            pf!(self.b; t!(y, y2, "wceq"), t!(middle, b, "wceq"), second, law, "ax-mp");
        Ok(Some(self.b.ap(
            "eqtri",
            &binds! {"A" => &a, "B" => &middle, "C" => &b},
            &[&there, &rest],
        )))
    }

    /// ( scope -> ( F |` Pred ( T , D , X ) ) e. _V ): F is a function
    /// (`frr1`), and what is below a point of D is a set (`setlikespec`).
    fn below_set(&mut self, taken: &Taken<'_>, scope: &Rpn) -> Proof {
        let made = taken.made;
        let (x, f, d, r) = (
            &taken.point,
            &made.function,
            &made.domain,
            made.order.term(),
        );
        let pred = t!(d, r, x, "cpred");
        let a_function = self.function_of(taken, scope);
        let fun = pf!(self.b; scope, t!(f, d, "wfn"), t!(f, "wfun"), a_function,
            self.b.ap("fnfun", &binds! {"A" => d, "F" => f}, &[]), "syl");
        let se = self.b.ap(
            "simprd",
            &binds! {"ph" => scope, "ps" => t!(d, r, "wfr"), "ch" => t!(d, r, "wse")},
            &[&taken.founded],
        );
        let pred_set = self.b.ap(
            "syl2anc",
            &binds! {"ph" => scope, "ps" => t!(x, d, "wcel"), "ch" => t!(d, r, "wse"),
            "th" => t!(pred, "cvv", "wcel")},
            &[
                &taken.inside,
                &se,
                &self
                    .b
                    .ap("setlikespec", &binds! {"A" => d, "R" => &r, "X" => x}, &[]),
            ],
        );
        self.b.ap(
            "syl2anc",
            &binds! {"ph" => scope, "ps" => t!(f, "wfun"), "ch" => t!(pred, "cvv", "wcel"),
            "th" => t!(t!(f, pred, "cres"), "cvv", "wcel")},
            &[&fun, &pred_set, &self.b.ap("resfunexg", &binds! {"A" => f, "B" => &pred, "C" => "cvv"}, &[])],
        )
    }

    /// ( scope -> F Fn D ) (`frr1`).
    fn function_of(&mut self, taken: &Taken<'_>, scope: &Rpn) -> Proof {
        let made = taken.made;
        let (f, d, r, g) =
            (&made.function, &made.domain, made.order.term(), &made.step);
        let law = self.b.ap(
            "frr1",
            &binds! {"A" => d, "R" => &r, "F" => f, "G" => g},
            &[&pf!(self.b; f, "eqid")],
        );
        pf!(self.b; scope, t!(t!(d, r, "wfr"), t!(d, r, "wse"), "wa"), t!(f, d, "wfn"),
            taken.founded, law, "syl")
    }

    /// (what `term` is, with ( scope -> term = it )) where `term` takes a
    /// place out of a pair: 1st and 2nd taken from the inside out
    /// (`op1stg`, `op2ndg`). Any other term is itself.
    fn projected(
        &mut self,
        term: &Rpn,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<Equal>> {
        let whole = self.to_term(term);
        let (Some("cfv"), [inner, part]) = (whole.label(), whole.children()) else {
            return Ok(Built(self.itself(term, scope)));
        };
        let label = match part.label() {
            Some(l @ ("c1st" | "c2nd")) => l.to_string(),
            _ => return Ok(Built(self.itself(term, scope))),
        };
        let inner = self.rpn(inner);
        let inside = take!(self.projected(&inner, scope, held)?);
        let pair = self.to_term(&inside.to);
        let (Some("cop"), [a, b]) = (pair.label(), pair.children()) else {
            return Ok(Route::no("a place taken out of no pair"));
        };
        let (a, b) = (self.rpn(a), self.rpn(b));
        let mut sets = Vec::new();
        for c in [&a, &b] {
            sets.push(take!(self.set_hood(c, scope, held)?));
        }
        let both = self.b.ap(
            "jca",
            &binds! {"ph" => scope, "ps" => t!(a, "cvv", "wcel"), "ch" => t!(b, "cvv", "wcel")},
            &[&sets[0], &sets[1]],
        );
        let (lemma, to) = match label.as_str() {
            "c1st" => ("op1stg", a.clone()),
            _ => ("op2ndg", b.clone()),
        };
        let law = self.b.ap(
            lemma,
            &binds! {"A" => &a, "B" => &b, "V" => "cvv", "W" => "cvv"},
            &[],
        );
        let at_pair = t!(inside.to, label, "cfv");
        let parted = pf!(self.b; scope, t!(t!(a, "cvv", "wcel"), t!(b, "cvv", "wcel"), "wa"),
            t!(at_pair, to, "wceq"), both, law, "syl");
        let lifted = self.b.ap(
            "fveq2d",
            &binds! {"ph" => scope, "A" => &inner, "B" => &inside.to, "F" => &label},
            &[&inside.proof],
        );
        let proof = self.b.ap(
            "eqtrd",
            &binds! {"ph" => scope, "A" => term, "B" => &at_pair, "C" => &to},
            &[&lifted, &parted],
        );
        Ok(Built(Equal { to, proof }))
    }

    /// ( scope -> term e. _V ): a letter the page fixes is a set where the
    /// page says what it is in; a value by cases is one where each case's
    /// value is (`ifexd`); any other term is one with nothing assumed,
    /// where its parts are (`closed_set`).
    pub(super) fn set_hood(
        &mut self,
        term: &Rpn,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<Proof>> {
        let said = self.to_term(term);
        let claim = t!(term, "cvv", "wcel");
        if said.variable().is_some() {
            return self.settle(&self.to_term(&claim), scope, held, 3);
        }
        if let (Some("cif"), [condition, then, otherwise]) =
            (said.label(), said.children())
        {
            let (c, a, b) = (self.rpn(condition), self.rpn(then), self.rpn(otherwise));
            let first = take!(self.set_hood(&a, scope, held)?);
            let second = take!(self.set_hood(&b, scope, held)?);
            return Ok(Built(self.b.ap(
                "ifexd",
                &binds! {"ph" => scope, "ps" => &c, "A" => &a, "B" => &b, "V" => "cvv", "W" => "cvv"},
                &[&first, &second],
            )));
        }
        let made = take!(self.closed_set(&said));
        Ok(Built(pf!(self.b; claim, scope, made, "a1i")))
    }

    /// Whether `term` names no variable: a numeral, or numerals worked on.
    fn is_closed(&self, term: &Rpn) -> bool {
        self.to_term(term).names().is_empty()
    }

    /// `term` equal to itself.
    fn itself(&self, term: &Rpn, scope: &Rpn) -> Equal {
        Equal {
            to: term.clone(),
            proof: self
                .b
                .ap("eqidd", &binds! {"ph" => scope, "A" => term}, &[]),
        }
    }

    /// Each argument's place in X, and its value there.
    fn places(
        &mut self,
        made: &Recurrence,
        point: &Rpn,
        values: &[Rpn],
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<Vec<Place>>> {
        let mut out = Vec::new();
        for (i, value) in values.iter().enumerate() {
            let place = made.shape.place(point, i);
            let taken = take!(self.projected(&place, scope, held)?);
            if taken.to != *value {
                return Err(
                    self.unreached(self.at, "a place of the point is not its value")
                );
            }
            out.push(Place {
                place,
                value: value.clone(),
                proof: taken.proof,
            });
        }
        Ok(Built(out))
    }

    /// ( scope -> condition ) for the recorded rule's head at X: each index
    /// it writes as a numeral is that numeral there, and each it writes as
    /// k + j, less j, is the value the record gives k, which is in the
    /// index's set.
    fn head_holds(
        &mut self,
        made: &Recurrence,
        rule: &RecursionRule,
        condition: &Term,
        places: &[Place],
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<Proof>> {
        let conjuncts = conjuncts_of_head(condition, rule);
        let mut proofs = Vec::new();
        for (i, conjunct) in conjuncts.iter() {
            let said = self.rpn(conjunct);
            let proof = match &rule.head[*i] {
                HeadArgument::Numeral(_) => places[*i].proof.clone(),
                HeadArgument::Step { by, .. } => {
                    let less = take!(self.letter_fact(
                        &places[*i],
                        *by,
                        made,
                        *i,
                        scope,
                        held
                    )?);
                    let over = &made.over[*i];
                    let j = self.rpn(&self.to_term(&less.to));
                    let member = take!(self.settle(
                        &self.to_term(&t!(j, over, "wcel")),
                        scope,
                        held,
                        3
                    )?);
                    let minus = t!(places[*i].place, self.numeral(*by)?, "cmin", "co");
                    let same = self.b.ap(
                        "eleq1d",
                        &binds! {"ph" => scope, "A" => &minus, "B" => &j, "C" => over},
                        &[&less.proof],
                    );
                    self.b.ap(
                        "mpbird",
                        &binds! {"ph" => scope, "ps" => &said, "ch" => t!(j, over, "wcel")},
                        &[&member, &same],
                    )
                }
                HeadArgument::Letter(_) => continue,
            };
            proofs.push((said, proof));
        }
        let mut proofs = proofs.into_iter();
        let Some((mut said, mut proof)) = proofs.next() else {
            return Err(
                self.unreached(self.at, "a head that holds everywhere is not last")
            );
        };
        for (next, p) in proofs {
            proof = self.b.ap(
                "jca",
                &binds! {"ph" => scope, "ps" => &said, "ch" => &next},
                &[&proof, &p],
            );
            said = t!(said, next, "wa");
        }
        Ok(Built(proof))
    }

    /// ( scope -> ( place - j ) = J ), J the value the record gives the
    /// letter of an index the head writes as k + j (`pncand`).
    fn letter_fact(
        &mut self,
        place: &Place,
        by: u32,
        made: &Recurrence,
        i: usize,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<Equal>> {
        let value = self.to_term(&place.value);
        let (Some("co"), [j, _, _]) = (value.label(), value.children()) else {
            return Err(self.unreached(self.at, "an index at k + j valued as no sum"));
        };
        let j = self.rpn(j);
        let by = self.numeral(by)?;
        let over = &made.over[i];
        let member =
            take!(self.settle(&self.to_term(&t!(j, over, "wcel")), scope, held, 3)?);
        let complex = match over.alone() {
            Some("cn") => "nncnd",
            _ => "nn0cnd",
        };
        let j_cc = self
            .b
            .ap(complex, &binds! {"ph" => scope, "A" => &j}, &[&member]);
        let by_cc =
            take!(self.settle(&self.to_term(&t!(by, "cc", "wcel")), scope, held, 3)?);
        let shifted = self.b.ap(
            "oveq1d",
            &binds! {"ph" => scope, "A" => &place.place, "B" => &place.value, "C" => &by, "F" => "cmin"},
            &[&place.proof],
        );
        let cancelled = self.b.ap(
            "pncand",
            &binds! {"ph" => scope, "A" => &j, "B" => &by},
            &[&j_cc, &by_cc],
        );
        let proof = self.b.ap(
            "eqtrd",
            &binds! {"ph" => scope, "A" => t!(place.place, by, "cmin", "co"),
            "B" => t!(place.value, by, "cmin", "co"), "C" => &j},
            &[&shifted, &cancelled],
        );
        Ok(Built(Equal { to: j, proof }))
    }

    /// ( scope -> -. condition ) for the head of `earlier`, a rule written
    /// before the recorded one, at X: at an index the two heads tell apart,
    /// a numeral the earlier writes is not the value there, or the value
    /// less the j of the earlier's k + j is below the index's least value.
    #[allow(clippy::too_many_arguments)]
    fn head_fails(
        &mut self,
        made: &Recurrence,
        earlier: &RecursionRule,
        rule: &RecursionRule,
        condition: &Term,
        places: &[Place],
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<Proof>> {
        let conjuncts = conjuncts_of_head(condition, earlier);
        for (at, (i, conjunct)) in conjuncts.iter().enumerate() {
            let least = made.said.arguments[*i].least();
            let failing = match (&earlier.head[*i], &rule.head[*i]) {
                (HeadArgument::Numeral(n), HeadArgument::Numeral(m)) if n != m => self
                    .not_numeral(
                        &places[*i],
                        *n,
                        n < m,
                        made,
                        *i,
                        least,
                        scope,
                        held,
                    )?,
                (HeadArgument::Numeral(n), HeadArgument::Step { by, .. })
                    if *n < least + *by =>
                {
                    self.not_numeral(
                        &places[*i],
                        *n,
                        true,
                        made,
                        *i,
                        least,
                        scope,
                        held,
                    )?
                }
                (HeadArgument::Step { by, .. }, HeadArgument::Numeral(m))
                    if *m < least + *by =>
                {
                    self.below_least(&places[*i], *by, made, *i, least, scope)?
                }
                _ => continue,
            };
            let mut proof = take!(failing);
            let mut said = self.rpn(conjunct);
            // ¬c, lifted into the conjunction the conditions before and
            // after it make.
            if at > 0 {
                let before = conjunction(&conjuncts[..at], self);
                proof = self.b.ap(
                    "intnand",
                    &binds! {"ph" => scope, "ps" => &said, "ch" => &before},
                    &[&proof],
                );
                said = t!(before, said, "wa");
            }
            for (_, after) in &conjuncts[at + 1..] {
                let after = self.rpn(after);
                proof = self.b.ap(
                    "intnanrd",
                    &binds! {"ph" => scope, "ps" => &said, "ch" => &after},
                    &[&proof],
                );
                said = t!(said, after, "wa");
            }
            return Ok(Built(proof));
        }
        Err(self.unreached(
            self.at,
            format!(
                "{} and {} are not told apart at any index",
                earlier.head_written(),
                rule.head_written()
            ),
        ))
    }

    /// ( scope -> -. place = n ): the value at the place is another numeral,
    /// or J + j above n. `n_first` says n is the smaller of the two.
    #[allow(clippy::too_many_arguments)]
    fn not_numeral(
        &mut self,
        place: &Place,
        n: u32,
        n_first: bool,
        made: &Recurrence,
        i: usize,
        least: u32,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<Proof>> {
        let n = self.numeral(n)?;
        let v = place.value.clone();
        let (small, large) = if n_first { (&n, &v) } else { (&v, &n) };
        let less =
            take!(self.less_than(small, large, &made.over[i], least, scope, held)?);
        let real = take!(self.settle(
            &self.to_term(&t!(small, "cr", "wcel")),
            scope,
            held,
            3
        )?);
        let apart = match n_first {
            true => self.b.ap(
                "gtned",
                &binds! {"ph" => scope, "A" => small, "B" => large},
                &[&real, &less],
            ),
            false => self.b.ap(
                "ltned",
                &binds! {"ph" => scope, "A" => small, "B" => large},
                &[&real, &less],
            ),
        };
        let unequal = self.b.ap(
            "neneqd",
            &binds! {"ph" => scope, "A" => &v, "B" => &n},
            &[&apart],
        );
        let same = self.b.ap(
            "eqeq1d",
            &binds! {"ph" => scope, "A" => &place.place, "B" => &v, "C" => &n},
            &[&place.proof],
        );
        Ok(Built(self.b.ap(
            "mtbird",
            &binds! {"ph" => scope, "ps" => t!(place.place, n, "wceq"), "ch" => t!(v, n, "wceq")},
            &[&unequal, &same],
        )))
    }

    /// ( scope -> -. ( place - j ) e. D ): the value at the place is a
    /// numeral m, and m - j is below the least member of D (`nn0nlt0`,
    /// `nnnlt1`).
    fn below_least(
        &mut self,
        place: &Place,
        by: u32,
        made: &Recurrence,
        i: usize,
        least: u32,
        scope: &Rpn,
    ) -> Checked<Route<Proof>> {
        let over = &made.over[i];
        let by = self.numeral(by)?;
        let bottom = self.numeral(least)?;
        let m = &place.value;
        let less_one = t!(m, by, "cmin", "co");
        let under = t!(less_one, bottom, "clt", "wbr");
        let held = Facts::new();
        let under_proof =
            self.closed_fact(&under, scope, &held, "a recursion's head", None)?;
        let lemma = match over.alone() {
            Some("cn") => "nnnlt1",
            _ => "nn0nlt0",
        };
        let law = self.b.ap(lemma, &binds! {"A" => &less_one}, &[]);
        let law = pf!(self.b; t!(t!(less_one, over, "wcel"), t!(under, "wn"), "wi"), scope, law, "a1i");
        let not_in = self.b.ap(
            "mt2d",
            &binds! {"ph" => scope, "ps" => t!(less_one, over, "wcel"), "ch" => &under},
            &[&under_proof, &law],
        );
        let minus = t!(place.place, by, "cmin", "co");
        let shifted = self.b.ap(
            "oveq1d",
            &binds! {"ph" => scope, "A" => &place.place, "B" => m, "C" => &by, "F" => "cmin"},
            &[&place.proof],
        );
        let same = self.b.ap(
            "eleq1d",
            &binds! {"ph" => scope, "A" => &minus, "B" => &less_one, "C" => over},
            &[&shifted],
        );
        Ok(Built(self.b.ap(
            "mtbird",
            &binds! {"ph" => scope, "ps" => t!(minus, over, "wcel"), "ch" => t!(less_one, over, "wcel")},
            &[&not_in, &same],
        )))
    }

    /// ( scope -> small < large ) for two values of an index over `over`,
    /// least member `least`: two numerals; J below J + j (`ltaddposd`);
    /// J + i below J + j (`ltadd2d`); a numeral n below J + j, J being at
    /// least the least member and n below that plus j (`ltletrd`).
    fn less_than(
        &mut self,
        small: &Rpn,
        large: &Rpn,
        over: &Rpn,
        least: u32,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<Proof>> {
        let claim = t!(small, large, "clt", "wbr");
        if self.is_closed(small) && self.is_closed(large) {
            return Ok(Built(self.closed_fact(
                &claim,
                scope,
                held,
                "a recursion's call",
                None,
            )?));
        }
        let big = self.to_term(large);
        let (Some("co"), [base, add, op]) = (big.label(), big.children()) else {
            return Ok(Route::no("a call below a head that is no sum"));
        };
        if op.label() != Some("caddc") {
            return Ok(Route::no("a call below a head that is no sum"));
        }
        let (base, add) = (self.rpn(base), self.rpn(add));
        let real = |me: &mut Self, t: &Rpn| -> Checked<Route<Proof>> {
            me.settle(&me.to_term(&t!(t, "cr", "wcel")), scope, held, 3)
        };
        let no = Facts::new();
        if *small == base {
            let positive = self.closed_fact(
                &t!("cc0", add, "clt", "wbr"),
                scope,
                &no,
                "a recursion's call",
                None,
            )?;
            let add_r = take!(real(self, &add)?);
            let base_r = take!(real(self, &base)?);
            let law = self.b.ap(
                "ltaddposd",
                &binds! {"ph" => scope, "A" => &add, "B" => &base},
                &[&add_r, &base_r],
            );
            return Ok(Built(self.b.ap(
                "mpbid",
                &binds! {"ph" => scope, "ps" => t!("cc0", add, "clt", "wbr"), "ch" => &claim},
                &[&positive, &law],
            )));
        }
        let lesser = self.to_term(small);
        if let (Some("co"), [b2, i, op2]) = (lesser.label(), lesser.children()) {
            if op2.label() == Some("caddc") && self.rpn(b2) == base {
                let i = self.rpn(i);
                let fewer = t!(i, add, "clt", "wbr");
                let fewer_proof =
                    self.closed_fact(&fewer, scope, &no, "a recursion's call", None)?;
                let i_r = take!(real(self, &i)?);
                let add_r = take!(real(self, &add)?);
                let base_r = take!(real(self, &base)?);
                let law = self.b.ap(
                    "ltadd2d",
                    &binds! {"ph" => scope, "A" => &i, "B" => &add, "C" => &base},
                    &[&i_r, &add_r, &base_r],
                );
                return Ok(Built(self.b.ap(
                    "mpbid",
                    &binds! {"ph" => scope, "ps" => &fewer, "ch" => &claim},
                    &[&fewer_proof, &law],
                )));
            }
        }
        if !self.is_closed(small) {
            return Ok(Route::no("a call's index not below its head's"));
        }
        let bottom = self.numeral(least)?;
        let member = take!(self.settle(
            &self.to_term(&t!(base, over, "wcel")),
            scope,
            held,
            3
        )?);
        let (at_least, bottom_le) = match over.alone() {
            Some("cn") => ("nnge1d", t!("c1", base, "cle", "wbr")),
            _ => ("nn0ge0d", t!("cc0", base, "cle", "wbr")),
        };
        let floor =
            self.b
                .ap(at_least, &binds! {"ph" => scope, "A" => &base}, &[&member]);
        let lifted = t!(t!(bottom, add, "caddc", "co"), large, "cle", "wbr");
        let bottom_r = take!(real(self, &bottom)?);
        let base_r = take!(real(self, &base)?);
        let add_r = take!(real(self, &add)?);
        let law = self.b.ap(
            "leadd1d",
            &binds! {"ph" => scope, "A" => &bottom, "B" => &base, "C" => &add},
            &[&bottom_r, &base_r, &add_r],
        );
        let raised = self.b.ap(
            "mpbid",
            &binds! {"ph" => scope, "ps" => &bottom_le, "ch" => &lifted},
            &[&floor, &law],
        );
        let middle = t!(bottom, add, "caddc", "co");
        let under = self.closed_fact(
            &t!(small, middle, "clt", "wbr"),
            scope,
            &no,
            "a recursion's call",
            None,
        )?;
        let small_r = take!(real(self, small)?);
        let middle_r = take!(real(self, &middle)?);
        let large_r = take!(real(self, large)?);
        Ok(Built(self.b.ap(
            "ltletrd",
            &binds! {"ph" => scope, "A" => small, "B" => &middle, "C" => large},
            &[&small_r, &middle_r, &large_r, &under, &raised],
        )))
    }

    /// (the recorded rule's value as the step's value writes it, ( scope
    /// -> chain = it )): each letter the head binds read as the value the
    /// record gives it, each place of X as its value, and each call as F's
    /// value at its point.
    #[allow(clippy::too_many_arguments)]
    fn rule_read_out(
        &mut self,
        taken: &Taken<'_>,
        rule: &RecursionRule,
        step: &RecursionStep,
        chain: &Term,
        places: &[Place],
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<(Rpn, Proof)>> {
        let made = taken.made;
        let known = Facts::new();
        let mut swaps: Vec<(Rpn, Rpn)> = Vec::new();
        for (i, head) in rule.head.iter().enumerate() {
            if let HeadArgument::Step { by, .. } = head {
                let less =
                    take!(self.letter_fact(&places[i], *by, made, i, scope, held)?);
                let by = self.numeral(*by)?;
                let minus = t!(places[i].place, by, "cmin", "co");
                self.know(&known, t!(minus, less.to, "wceq"), less.proof);
                swaps.push((minus, less.to));
            }
        }
        for p in places {
            if p.place != p.value {
                self.know(&known, t!(p.place, p.value, "wceq"), p.proof.clone());
                swaps.push((p.place.clone(), p.value.clone()));
            }
        }
        // A symbol is written as the function itself at its point.
        let mut name_terms = Vec::new();
        for name in &made.said.names {
            name_terms.push(match made.by_symbol {
                true => made.function.clone(),
                false => self.name_term(name)?,
            });
        }
        let mut calls = Vec::new();
        let read = self.calls_read_out(chain, taken, &swaps, &name_terms, &mut calls);
        let deciders = self.calls_deciding(rule, step, places)?;
        for call in &calls {
            let inner = self.to_term(&call.inner);
            let y = self.rpn(&inner.children()[0]);
            let p = &taken.below;
            let at_f = t!(call.at, made.function, "cfv");
            let Some(&(_, at)) = deciders.iter().find(|(to, _)| *to == call.to) else {
                return Ok(Route::no(
                    "the checker recorded no index the call is below at",
                ));
            };
            let mut proof = take!(self.call_value(taken, &call.at, at, scope, held)?);
            if y != call.at {
                let moved = take!(self.congruence(
                    &self.to_term(&y),
                    &self.to_term(&call.at),
                    scope,
                    &known,
                    None,
                    &Leaf::Rows(vec![Row::Held])
                )?);
                let lifted = self.b.ap(
                    "fveq2d",
                    &binds! {"ph" => scope, "A" => &y, "B" => &call.at, "F" => p},
                    &[&moved],
                );
                proof = self.b.ap(
                    "eqtrd",
                    &binds! {"ph" => scope, "A" => &call.inner, "B" => t!(call.at, p, "cfv"),
                    "C" => &at_f},
                    &[&lifted, &proof],
                );
            }
            // Through the name's parts of the value, from the inside.
            let (mut from, mut to) = (call.inner.clone(), at_f);
            for label in call.path.iter().rev() {
                proof = self.b.ap(
                    "fveq2d",
                    &binds! {"ph" => scope, "A" => &from, "B" => &to, "F" => label},
                    &[&proof],
                );
                from = t!(from, label, "cfv");
                to = t!(to, label, "cfv");
            }
            // A symbol written there is that value already.
            if made.by_symbol {
                self.know(&known, t!(call.from, call.to, "wceq"), proof);
                continue;
            }
            // The name applied there is that part (`standard_proof`).
            let applied = self.to_term(&call.to);
            let letters = self.letters_bound(&applied);
            let kept = mem::replace(&mut self.binding, letters);
            let head = self.standard_step(&applied);
            self.binding = kept;
            let Some((how, value)) = head else {
                return Ok(Route::no("a call whose name is read as no map"));
            };
            if self.rpn(&value) != to {
                return Ok(Route::no(
                    "a call whose name's map is not the recursion's part",
                ));
            }
            let named =
                take!(self.standard_proof(&applied, &how, &value, scope, held)?);
            proof = self.b.ap(
                "eqtr4d",
                &binds! {"ph" => scope, "A" => &call.from, "B" => &to, "C" => &call.to},
                &[&proof, &named],
            );
            self.know(&known, t!(call.from, call.to, "wceq"), proof);
        }
        let whole = self.rpn(chain);
        if whole == read {
            return Ok(Built((read, self.itself(&whole, scope).proof)));
        }
        let proof = take!(self.congruence(
            chain,
            &self.to_term(&read),
            scope,
            &known,
            None,
            &Leaf::Rows(vec![Row::Held])
        )?);
        Ok(Built((read, proof)))
    }

    /// `term` with each of `swaps` made, the first that applies at each
    /// subterm, and each call, a name's part of ( P ` Y ), read as the
    /// name applied at the arguments Y makes, read out the same way; each
    /// call is put on `calls`, those inside it first. `names` is the term
    /// each of the define's names stands for.
    fn calls_read_out(
        &self,
        term: &Term,
        taken: &Taken<'_>,
        swaps: &[(Rpn, Rpn)],
        names: &[Rpn],
        calls: &mut Vec<Call>,
    ) -> Rpn {
        let said = self.rpn(term);
        if let Some((_, to)) = swaps.iter().find(|(from, _)| *from == said) {
            return to.clone();
        }
        if term.variable().is_some() {
            return said;
        }
        let mut path = Vec::new();
        let mut core = term.clone();
        while core.label() == Some("cfv")
            && matches!(core.children()[1].label(), Some("c1st") | Some("c2nd"))
        {
            path.push(core.children()[1].label().unwrap_or_default().to_string());
            core = core.children()[0].clone();
        }
        let made = taken.made;
        let name = path.iter().filter(|l| *l == "c2nd").count();
        let is_call = core.label() == Some("cfv")
            && self.rpn(&core.children()[1]) == taken.below
            && name < made.count()
            && part_of(&t!("cc0"), name, made.count()) == {
                let mut p = t!("cc0");
                for label in path.iter().rev() {
                    p = t!(p, label, "cfv");
                }
                p
            };
        if is_call {
            let at =
                self.calls_read_out(&core.children()[0], taken, swaps, names, calls);
            let args: Vec<Rpn> = (0..made.said.arguments.len())
                .map(|i| made.shape.place(&at, i))
                .map(|p| self.rpn(&self.taken_apart(&self.to_term(&p))))
                .collect();
            let to = applied(&names[name], &args);
            calls.push(Call {
                from: said,
                inner: self.rpn(&core),
                at,
                path,
                to: to.clone(),
            });
            return to;
        }
        let kids: Vec<Term> = term
            .children()
            .iter()
            .map(|c| self.to_term(&self.calls_read_out(c, taken, swaps, names, calls)))
            .collect();
        self.rpn(&term.with_children(kids))
    }

    /// A place taken out of a pair, as the pair says it: 1st and 2nd of a
    /// pair written out read as its parts.
    fn taken_apart(&self, term: &Term) -> Term {
        let (Some("cfv"), [inner, part]) = (term.label(), term.children()) else {
            return term.clone();
        };
        let inner = self.taken_apart(inner);
        match (part.label(), inner.label(), inner.children()) {
            (Some("c1st"), Some("cop"), [a, _]) => a.clone(),
            (Some("c2nd"), Some("cop"), [_, b]) => b.clone(),
            _ => term.clone(),
        }
    }

    /// The term the define's name `name` stands for here: the map itself
    /// in a statement, which writes the define out, and the name's letter
    /// in the proof.
    fn name_term(&mut self, name: &str) -> Checked<Rpn> {
        if let Some(Defined::Term(t)) = self.from_outside.get(name) {
            let t = t.clone();
            return self.term(&t);
        }
        match self.names.get(name) {
            Some(t) => Ok(t.clone()),
            None => Err(self.unreached(self.at, format!("{name} stands for nothing"))),
        }
    }

    /// For each call the rule makes, as the step's value writes it, the
    /// index at which it is below the head (`CallBelow::at`): the record's
    /// calls read at the values the record gives the head's letters.
    fn calls_deciding(
        &mut self,
        rule: &RecursionRule,
        step: &RecursionStep,
        places: &[Place],
    ) -> Checked<Vec<(Rpn, usize)>> {
        let mut letters = IndexMap::new();
        for (i, head) in rule.head.iter().enumerate() {
            match head {
                HeadArgument::Numeral(_) => {}
                HeadArgument::Step { letter, .. } => {
                    let value = self.to_term(&places[i].value);
                    let (Some("co"), [j, _, _]) = (value.label(), value.children())
                    else {
                        return Err(self
                            .unreached(self.at, "an index at k + j valued as no sum"));
                    };
                    letters.insert(letter.clone(), self.rpn(j));
                }
                HeadArgument::Letter(letter) => {
                    letters.insert(letter.clone(), places[i].value.clone());
                }
            }
        }
        let mut out = Vec::new();
        for below in &step.calls {
            let call = self.call_read(below, &letters)?;
            out.push((call, below.at));
        }
        Ok(out)
    }

    /// A recorded call read with the head's letters at their values.
    fn call_read(
        &mut self,
        below: &CallBelow,
        letters: &IndexMap<String, Rpn>,
    ) -> Checked<Rpn> {
        let kept: Vec<(String, Option<Rpn>)> = letters
            .keys()
            .map(|l| (l.clone(), self.names.get(l).cloned()))
            .collect();
        for (letter, term) in letters {
            self.names.insert(letter.clone(), term.clone());
        }
        let read = self.term(&below.call);
        for (letter, was) in kept {
            match was {
                Some(t) => self.names.insert(letter, t),
                None => self.names.shift_remove(&letter),
            };
        }
        read
    }

    /// ( scope -> ( P ` Y ) = ( F ` Y ) ): where Y is in D, it is below X
    /// (`elpredg`) and P agrees with F there (`fvres`); where it is not,
    /// neither has a value there (`ndmfv`).
    fn call_value(
        &mut self,
        taken: &Taken<'_>,
        y: &Rpn,
        at: usize,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Route<Proof>> {
        let made = taken.made;
        let (x, p, f, d, r) = (
            &taken.point,
            &taken.below,
            &made.function,
            &made.domain,
            made.order.term(),
        );
        let pred = t!(d, r, x, "cpred");
        let in_d = t!(y, d, "wcel");
        let claim = t!(t!(y, p, "cfv"), t!(y, f, "cfv"), "wceq");
        let Some(ordinal) = made
            .shape
            .places(ArgumentRole::Index)
            .iter()
            .position(|&i| i == at)
        else {
            return Err(self.unreached(self.at, "a call below its head at a parameter"));
        };
        // Inside D.
        let inside = t!(scope, in_d, "wa");
        let y_in = self
            .b
            .ap("simpr", &binds! {"ph" => scope, "ps" => &in_d}, &[]);
        let x_in = self.b.ap(
            "adantr",
            &binds! {"ph" => scope, "ps" => t!(x, d, "wcel"), "ch" => &in_d},
            &[&taken.inside],
        );
        let branch = Branch {
            outer: scope.clone(),
            member: in_d.clone(),
        };
        let lower = take!(self.below_in(
            &made.order,
            y,
            x,
            ordinal,
            &y_in,
            &x_in,
            &branch,
            held
        )?);
        let membership = self.b.ap(
            "elpredg",
            &binds! {"A" => d, "B" => d, "R" => &r, "X" => x, "Y" => y},
            &[],
        );
        let unfolded = self.b.ap(
            "syl2anc",
            &binds! {"ph" => &inside, "ps" => t!(x, d, "wcel"), "ch" => &in_d,
            "th" => t!(t!(y, pred, "wcel"), t!(y, x, r, "wbr"), "wb")},
            &[&x_in, &y_in, &membership],
        );
        let in_pred = self.b.ap(
            "mpbird",
            &binds! {"ph" => &inside, "ps" => t!(y, pred, "wcel"), "ch" => t!(y, x, r, "wbr")},
            &[&lower, &unfolded],
        );
        let agree = pf!(self.b; &inside, t!(y, pred, "wcel"), &claim, in_pred,
            self.b.ap("fvres", &binds! {"A" => y, "B" => &pred, "F" => f}, &[]), "syl");
        // Outside D.
        let outside = t!(scope, t!(in_d, "wn"), "wa");
        let not_in = self.b.ap(
            "simpr",
            &binds! {"ph" => scope, "ps" => t!(in_d, "wn")},
            &[],
        );
        let fn_d = self.function_of(taken, scope);
        let dom = pf!(self.b; scope, t!(f, d, "wfn"), t!(t!(f, "cdm"), d, "wceq"), fn_d,
            self.b.ap("fndm", &binds! {"A" => d, "F" => f}, &[]), "syl");
        let dom = self.b.ap(
            "adantr",
            &binds! {"ph" => scope, "ps" => t!(t!(f, "cdm"), d, "wceq"), "ch" => t!(in_d, "wn")},
            &[&dom],
        );
        let same = self.b.ap(
            "eleq2d",
            &binds! {"ph" => &outside, "A" => t!(f, "cdm"), "B" => d, "C" => y},
            &[&dom],
        );
        let not_dom = self.b.ap(
            "mtbird",
            &binds! {"ph" => &outside, "ps" => t!(y, t!(f, "cdm"), "wcel"), "ch" => &in_d},
            &[&not_in, &same],
        );
        let sub = pf!(self.b; t!(p, f, "wss"), t!(t!(p, "cdm"), t!(f, "cdm"), "wss"),
            self.b.ap("resss", &binds! {"A" => f, "B" => &pred}, &[]),
            self.b.ap("dmss", &binds! {"A" => p, "B" => f}, &[]), "ax-mp");
        let sub =
            pf!(self.b; t!(t!(p, "cdm"), t!(f, "cdm"), "wss"), &outside, sub, "a1i");
        let not_dom_p = self.b.ap(
            "ssneldd",
            &binds! {"ph" => &outside, "A" => t!(p, "cdm"), "B" => t!(f, "cdm"), "C" => y},
            &[&sub, &not_dom],
        );
        let empty_p = pf!(self.b; &outside, t!(t!(y, t!(p, "cdm"), "wcel"), "wn"),
            t!(t!(y, p, "cfv"), "c0", "wceq"), not_dom_p,
            self.b.ap("ndmfv", &binds! {"A" => y, "F" => p}, &[]), "syl");
        let empty_f = pf!(self.b; &outside, t!(t!(y, t!(f, "cdm"), "wcel"), "wn"),
            t!(t!(y, f, "cfv"), "c0", "wceq"), not_dom,
            self.b.ap("ndmfv", &binds! {"A" => y, "F" => f}, &[]), "syl");
        let apart = self.b.ap(
            "eqtr4d",
            &binds! {"ph" => &outside, "A" => t!(y, p, "cfv"), "B" => "c0", "C" => t!(y, f, "cfv")},
            &[&empty_p, &empty_f],
        );
        Ok(Built(self.b.ap(
            "pm2.61dan",
            &binds! {"ph" => scope, "ps" => &in_d, "ch" => &claim},
            &[&agree, &apart],
        )))
    }

    /// ( scope -> y T x ) for y and x in T's set (`y_in`, `x_in`), y below
    /// x at the index `ordinal` (in the order the indices are written) and
    /// the same at each before it. A lexical order is unfolded (`brabga`)
    /// and the side holding that index taken.
    #[allow(clippy::too_many_arguments)]
    fn below_in(
        &mut self,
        order: &Order,
        y: &Rpn,
        x: &Rpn,
        ordinal: usize,
        y_in: &Proof,
        x_in: &Proof,
        branch: &Branch,
        held: &Facts,
    ) -> Checked<Route<Proof>> {
        let r = order.term();
        let claim = t!(y, x, r, "wbr");
        match order {
            Order::Less { over, least } => {
                // Worked out under the step's scope, which `held` is for,
                // and carried into the branch.
                let outer = &branch.outer;
                let py = take!(self.projected(y, outer, held)?);
                let px = take!(self.projected(x, outer, held)?);
                let less =
                    take!(self.less_than(&py.to, &px.to, over, *least, outer, held)?);
                let same = self.b.ap(
                    "breq12d",
                    &binds! {"ph" => outer, "A" => y, "B" => &py.to, "C" => x, "D" => &px.to, "R" => "clt"},
                    &[&py.proof, &px.proof],
                );
                let below = self.b.ap(
                    "mpbird",
                    &binds! {"ph" => outer, "ps" => &claim, "ch" => t!(py.to, px.to, "clt", "wbr")},
                    &[&less, &same],
                );
                Ok(Built(self.carried_into(branch, &claim, &below)))
            }
            Order::Membership { .. } => {
                Err(self.unreached(self.at, "a call below its head at a parameter"))
            }
            Order::Lexical(l) => {
                self.below_lexical(order, l, y, x, ordinal, y_in, x_in, branch, held)
            }
        }
    }

    /// ( outer /\ member -> claim ) from ( outer -> claim ).
    fn carried_into(&self, branch: &Branch, claim: &Rpn, proof: &Proof) -> Proof {
        self.b.ap(
            "adantr",
            &binds! {"ph" => &branch.outer, "ps" => claim, "ch" => &branch.member},
            &[proof],
        )
    }

    /// `below_in` for a lexical order: y T x unfolded (`brabga`), the two
    /// in its set, and the first parts below, or the same with the second
    /// parts below.
    #[allow(clippy::too_many_arguments)]
    fn below_lexical(
        &mut self,
        order: &Order,
        l: &Lexical,
        y: &Rpn,
        x: &Rpn,
        ordinal: usize,
        y_in: &Proof,
        x_in: &Proof,
        branch: &Branch,
        held: &Facts,
    ) -> Checked<Route<Proof>> {
        let scope = &branch.scope();
        let r = order.term();
        let over = order.over();
        let (a, b) = (l.first.over(), l.second.over());
        let claim = t!(y, x, r, "wbr");
        let (xv, yv) = (t!(l.x, "cv"), t!(l.y, "cv"));
        let condition = self.to_term(&l.condition);
        let half = self.restated(&condition, &xv, y);
        let at = self.restated(&half, &yv, x);
        let (half, at) = (self.rpn(&half), self.rpn(&at));
        let mut ties = Vec::new();
        for (from, to, was, now) in
            [(&xv, y, &l.condition, &half), (&yv, x, &half, &at)]
        {
            let tie = self.to_term(&t!(t!(from, to, "wceq"), t!(was, now, "wb"), "wi"));
            ties.push(take!(self.prove_essential(
                &tie,
                &Rpn::default(),
                &Facts::new()
            )?));
        }
        let tie = self.b.ap(
            "sylan9bb",
            &binds! {"ph" => t!(xv, y, "wceq"), "ps" => &l.condition, "ch" => &half,
            "th" => t!(yv, x, "wceq"), "ta" => &at},
            &[&ties[0], &ties[1]],
        );
        let law = self.b.ap(
            "brabga",
            &binds! {"x" => &l.x, "y" => &l.y, "A" => y, "B" => x, "ph" => &l.condition,
            "ps" => &at, "R" => &r, "V" => &over, "W" => &over},
            &[&tie, &pf!(self.b; r, "eqid")],
        );
        let unfolded = self.b.ap(
            "syl2anc",
            &binds! {"ph" => scope, "ps" => t!(y, over, "wcel"), "ch" => t!(x, over, "wcel"),
            "th" => t!(claim, at, "wb")},
            &[y_in, x_in, &law],
        );
        let (first_r, second_r) = (l.first.term(), l.second.term());
        let part = |of: &Rpn, label: &str| t!(of, label, "cfv");
        let (y1, x1, y2, x2) = (
            part(y, "c1st"),
            part(x, "c1st"),
            part(y, "c2nd"),
            part(x, "c2nd"),
        );
        let by_first = t!(y1, x1, first_r, "wbr");
        let by_second = t!(t!(y1, x1, "wceq"), t!(y2, x2, second_r, "wbr"), "wa");
        let firsts = indices_in(&l.first);
        let disjunction = if ordinal < firsts {
            let y1_in = self.part_inside(y, "c1st", &a, &b, &over, y_in, scope);
            let x1_in = self.part_inside(x, "c1st", &a, &b, &over, x_in, scope);
            let lower = take!(self
                .below_in(&l.first, &y1, &x1, ordinal, &y1_in, &x1_in, branch, held)?);
            self.b.ap(
                "orcd",
                &binds! {"ph" => scope, "ps" => &by_first, "ch" => &by_second},
                &[&lower],
            )
        } else {
            let outer = &branch.outer;
            let py = take!(self.projected(&y1, outer, held)?);
            let px = take!(self.projected(&x1, outer, held)?);
            if py.to != px.to {
                return Ok(Route::no(
                    "a call not at its head's indices before the one it is below at",
                ));
            }
            let equal = self.b.ap(
                "eqtr4d",
                &binds! {"ph" => outer, "A" => &y1, "B" => &py.to, "C" => &x1},
                &[&py.proof, &px.proof],
            );
            let equal = self.carried_into(branch, &t!(y1, x1, "wceq"), &equal);
            let y2_in = self.part_inside(y, "c2nd", &a, &b, &over, y_in, scope);
            let x2_in = self.part_inside(x, "c2nd", &a, &b, &over, x_in, scope);
            let lower = take!(self.below_in(
                &l.second,
                &y2,
                &x2,
                ordinal - firsts,
                &y2_in,
                &x2_in,
                branch,
                held
            )?);
            let both = self.b.ap(
                "jca",
                &binds! {"ph" => scope, "ps" => t!(y1, x1, "wceq"), "ch" => t!(y2, x2, second_r, "wbr")},
                &[&equal, &lower],
            );
            self.b.ap(
                "olcd",
                &binds! {"ph" => scope, "ps" => &by_second, "ch" => &by_first},
                &[&both],
            )
        };
        let members = self.b.ap(
            "jca",
            &binds! {"ph" => scope, "ps" => t!(y, over, "wcel"), "ch" => t!(x, over, "wcel")},
            &[y_in, x_in],
        );
        let whole = self.b.ap(
            "jca",
            &binds! {"ph" => scope, "ps" => t!(t!(y, over, "wcel"), t!(x, over, "wcel"), "wa"),
            "ch" => t!(by_first, by_second, "wo")},
            &[&members, &disjunction],
        );
        Ok(Built(self.b.ap(
            "mpbird",
            &binds! {"ph" => scope, "ps" => &claim, "ch" => &at},
            &[&whole, &unfolded],
        )))
    }

    /// ( scope -> ( label ` of ) e. A or B ) from ( scope -> of e. ( A X.
    /// B ) ) (`xp1st`, `xp2nd`).
    #[allow(clippy::too_many_arguments)]
    fn part_inside(
        &mut self,
        of: &Rpn,
        label: &str,
        a: &Rpn,
        b: &Rpn,
        over: &Rpn,
        inside: &Proof,
        scope: &Rpn,
    ) -> Proof {
        let (lemma, set) = match label {
            "c1st" => ("xp1st", a),
            _ => ("xp2nd", b),
        };
        let law = self
            .b
            .ap(lemma, &binds! {"A" => of, "B" => a, "C" => b}, &[]);
        pf!(self.b; scope, t!(of, over, "wcel"), t!(t!(of, label, "cfv"), set, "wcel"),
            inside, law, "syl")
    }
}

/// The case of a call whose point is in D: the step's scope, with that
/// membership beside it.
struct Branch {
    /// The step's scope, which the facts held are for.
    outer: Rpn,
    /// Y e. D.
    member: Rpn,
}

impl Branch {
    fn scope(&self) -> Rpn {
        t!(self.outer, self.member, "wa")
    }
}

/// A member of a set, and ( scope -> it is in the set ).
struct Inside {
    member: Rpn,
    set: Rpn,
    proof: Proof,
}

/// The function `f` applied to `args`: at one, its value; at two, the
/// operation; at more, the map of the rest its first two give, applied.
fn applied(f: &Rpn, args: &[Rpn]) -> Rpn {
    match args {
        [a] => t!(a, f, "cfv"),
        [a, b, rest @ ..] => rest
            .iter()
            .fold(t!(a, b, f, "co"), |inner, c| t!(c, inner, "cfv")),
        [] => f.clone(),
    }
}

/// How many indices an order compares.
fn indices_in(order: &Order) -> usize {
    match order {
        Order::Less { .. } => 1,
        Order::Membership { .. } => 0,
        Order::Lexical(l) => indices_in(&l.first) + indices_in(&l.second),
    }
}

/// The conjuncts of a head's condition, each with the argument it speaks
/// of: one for each argument the head writes as a numeral or as k + j, the
/// condition joined from the left (`Elaborator::head_condition`).
fn conjuncts_of_head(condition: &Term, rule: &RecursionRule) -> Vec<(usize, Term)> {
    let at: Vec<usize> = (0..rule.head.len())
        .filter(|&i| !matches!(rule.head[i], HeadArgument::Letter(_)))
        .collect();
    let mut out = Vec::new();
    let mut rest = condition.clone();
    for &i in at.iter().skip(1).rev() {
        let kids = rest.children().to_vec();
        out.push((i, kids[1].clone()));
        rest = kids[0].clone();
    }
    if let Some(&first) = at.first() {
        out.push((first, rest));
    }
    out.reverse();
    out
}

/// The conjunction of `conjuncts`, joined from the left.
fn conjunction(conjuncts: &[(usize, Term)], me: &Elaborator<'_>) -> Rpn {
    let mut out = me.rpn(&conjuncts[0].1);
    for (_, c) in &conjuncts[1..] {
        out = t!(out, me.rpn(c), "wa");
    }
    out
}
