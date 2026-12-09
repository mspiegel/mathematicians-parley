//! Bounds, antisymmetry and differences.

use super::*;

impl<'a> Elaborator<'a> {
    /// ( scope -> a = b ) from ( scope -> a <_ b ) and ( scope -> b <_ a ).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn joined_bounds(
        &mut self,
        a: &Rpn,
        b: &Rpn,
        pu: Proof,
        pd: Proof,
        goal: &Term,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Proof> {
        let (up, down) = (t!(a, b, "cle", "wbr"), t!(b, a, "cle", "wbr"));
        let both = t!(up, down, "wa");
        let paired = self.b.ap(
            "jca",
            &binds! {"ph" => scope, "ps" => &up, "ch" => &down},
            &[&pu, &pd],
        );
        let ra = self.membership(a, "cr", scope, facts)?;
        let rb = self.membership(b, "cr", scope, facts)?;
        let law = self.b.ap("letri3", &binds! {"A" => a, "B" => b}, &[]);
        let g = self.rpn(goal);
        let turn = self.b.ap(
            "syl2anc",
            &binds! {"ph" => scope, "ps" => t!(a, "cr", "wcel"), "ch" => t!(b, "cr", "wcel"), "th" => t!(g, both, "wb")},
            &[&ra, &rb, &law],
        );
        Ok(self.b.ap(
            "mpbird",
            &binds! {"ph" => scope, "ps" => &g, "ch" => &both},
            &[&paired, &turn],
        ))
    }

    /// One cited fact, scaled, as a term that is at most zero: an equation is
    /// at most zero because it is zero exactly; an inequality already is,
    /// and scaling it by something positive leaves it so.
    pub(super) fn at_most_zero(
        &mut self,
        w: &mut Work,
        said: &Term,
        times: &Q,
        given: Proof,
        facts: &Facts,
    ) -> Checked<Route<(Rpn, Proof, Proof)>> {
        let scope = w.spec.scope.clone();
        let (mut said, mut given) = (said.clone(), given);
        if said.variable().is_none()
            && said.label() == Some("wn")
            && said.children().len() == 1
        {
            let (turned, proof) =
                take!(self.unnegated(&scope, &said.children()[0], &given, facts)?);
            said = turned;
            given = proof;
        }
        let Some((_, _, rel)) = order_sides(&said) else {
            return Ok(Route::no("a cited fact states no relation"));
        };
        let was: Vec<Rpn> = said.children()[..2].iter().map(|c| self.rpn(c)).collect();
        let gap = t!(was[0], was[1], "cmin", "co");
        let r0 = self.membership(&was[0], "cr", &scope, facts)?;
        let r1 = self.membership(&was[1], "cr", &scope, facts)?;
        let law = self
            .b
            .ap("resubcl", &binds! {"A" => &was[0], "B" => &was[1]}, &[]);
        let real = self.b.ap(
            "syl2anc",
            &binds! {"ph" => &scope, "ps" => t!(was[0], "cr", "wcel"), "ch" => t!(was[1], "cr", "wcel"), "th" => t!(gap, "cr", "wcel")},
            &[&r0, &r1, &law],
        );
        let Some(numeral) = field::spell_coefficient(times) else {
            return Ok(Route::no(format!(
                "{} is not a whole number",
                super::super::normal::show(times)
            )));
        };
        let scaled = t!(numeral, gap, "cmul", "co");
        let rn = self.real_numeral(&scope, times);
        let law = self
            .b
            .ap("remulcl", &binds! {"A" => &numeral, "B" => &gap}, &[]);
        let scaled_real = self.b.ap(
            "syl2anc",
            &binds! {"ph" => &scope, "ps" => t!(numeral, "cr", "wcel"), "ch" => t!(gap, "cr", "wcel"), "th" => t!(scaled, "cr", "wcel")},
            &[&rn, &real, &law],
        );
        let at_zero = t!(numeral, "cc0", "cmul", "co");
        if rel == "=" {
            let zeroed = self.difference_zero(w, &was, &given)?;
            let lifted = self.b.ap(
                "oveq2d",
                &binds! {"ph" => &scope, "A" => &gap, "B" => "cc0", "C" => &numeral, "F" => "cmul"},
                &[&zeroed],
            );
            let c = w.e.coefficient(&self.ask(&w.spec), times);
            let law = self.b.ap("mul01", &binds! {"A" => &numeral}, &[]);
            let naught = self.b.ap(
                "syl",
                &binds! {"ph" => &scope, "ps" => t!(numeral, "cc", "wcel"), "ch" => t!(at_zero, "cc0", "wceq")},
                &[&c, &law],
            );
            let vanishes = w.e.chain(
                &self.ask(&w.spec),
                &lifted,
                &naught,
                &scaled,
                &at_zero,
                &t!("cc0"),
            );
            let below = self.b.ap(
                "eqled",
                &binds! {"ph" => &scope, "A" => &scaled, "B" => "cc0"},
                &[&scaled_real, &vanishes],
            );
            return Ok(Built((scaled, below, scaled_real)));
        }
        if rel == "<" {
            // A sum that lands on `at most` has no use for the strictness, so
            // it is given up here and the one case below serves both.
            let r0 = self.membership(&was[0], "cr", &scope, facts)?;
            let r1 = self.membership(&was[1], "cr", &scope, facts)?;
            given = self.b.ap(
                "ltled",
                &binds! {"ph" => &scope, "A" => &was[0], "B" => &was[1]},
                &[&r0, &r1, &given],
            );
        } else if rel != "<=" {
            return Ok(Route::no(format!("a cited {rel} is not written")));
        }
        let bound = self.difference_le(&scope, &was, &given, facts)?;
        if times.is_one() {
            return Ok(Built((gap, bound, real)));
        }
        if !times.is_positive() {
            return Ok(Route::no("a bound may only be scaled upward"));
        }
        let zero = self.closed_law(&t!("cc0", "cr", "wcel"), "0re", &scope);
        let rn = self.real_numeral(&scope, times);
        let pos = self.b.ap(
            "a1i",
            &binds! {"ph" => t!("cc0", numeral, "clt", "wbr"), "ps" => &scope},
            &[&numerals::pos(&self.b, times.numer().magnitude().clone())],
        );
        let positive = self.b.ap(
            "jca",
            &binds! {"ph" => &scope, "ps" => t!(numeral, "cr", "wcel"), "ch" => t!("cc0", numeral, "clt", "wbr")},
            &[&rn, &pos],
        );
        let law = self.b.ap(
            "lemul2",
            &binds! {"A" => &gap, "B" => "cc0", "C" => &numeral},
            &[],
        );
        let turn = self.b.ap(
            "syl3anc",
            &binds! {"ph" => &scope, "ps" => t!(gap, "cr", "wcel"), "ch" => t!("cc0", "cr", "wcel"),
            "th" => t!(t!(numeral, "cr", "wcel"), t!("cc0", numeral, "clt", "wbr"), "wa"),
            "ta" => t!(t!(gap, "cc0", "cle", "wbr"), t!(scaled, at_zero, "cle", "wbr"), "wb")},
            &[&real, &zero, &positive, &law],
        );
        let moved = self.b.ap(
            "mpbid",
            &binds! {"ph" => &scope, "ps" => t!(gap, "cc0", "cle", "wbr"), "ch" => t!(scaled, at_zero, "cle", "wbr")},
            &[&bound, &turn],
        );
        let c = w.e.coefficient(&self.ask(&w.spec), times);
        let law = self.b.ap("mul01", &binds! {"A" => &numeral}, &[]);
        let naught = self.b.ap(
            "syl",
            &binds! {"ph" => &scope, "ps" => t!(numeral, "cc", "wcel"), "ch" => t!(at_zero, "cc0", "wceq")},
            &[&c, &law],
        );
        let below = self.b.ap(
            "breqtrd",
            &binds! {"ph" => &scope, "A" => &scaled, "B" => &at_zero, "C" => "cc0", "R" => "cle"},
            &[&moved, &naught],
        );
        Ok(Built((scaled, below, scaled_real)))
    }

    /// A cited fact stated as a denial, said the other way round: `lenlt`
    /// and `ltnle` say a denied `<` or `≤` is the other relation turned.
    pub(super) fn unnegated(
        &mut self,
        scope: &Rpn,
        inner: &Term,
        given: &Proof,
        facts: &Facts,
    ) -> Checked<Route<(Term, Proof)>> {
        let found =
            order_sides(inner).and_then(|s| lookup(rules::DENIED, s.2).map(|d| (s, d)));
        let Some((_sides, (denied, said, lemma))) = found else {
            return Ok(Route::no("only a denied `<` or `≤` is turned round"));
        };
        let was: Vec<Rpn> = inner.children()[..2].iter().map(|c| self.rpn(c)).collect();
        let turned = self.to_term(&t!(was[1], was[0], said, "wbr"));
        let r1 = self.membership(&was[1], "cr", scope, facts)?;
        let r0 = self.membership(&was[0], "cr", scope, facts)?;
        let law = self
            .b
            .ap(lemma, &binds! {"A" => &was[1], "B" => &was[0]}, &[]);
        let holds = t!(was[1], was[0], said, "wbr");
        let not_held = t!(t!(was[0], was[1], denied, "wbr"), "wn");
        let turn = self.b.ap(
            "syl2anc",
            &binds! {"ph" => scope, "ps" => t!(was[1], "cr", "wcel"), "ch" => t!(was[0], "cr", "wcel"),
            "th" => t!(holds, not_held, "wb")},
            &[&r1, &r0, &law],
        );
        Ok(Built((
            turned,
            self.b.ap(
                "mpbird",
                &binds! {"ph" => scope, "ps" => &holds, "ch" => &not_held},
                &[given, &turn],
            ),
        )))
    }

    /// The proof of one fact a cited line states: a line may say several
    /// things at once, and what the step uses is one of them.
    pub fn cited_fact(
        &mut self,
        r: &str,
        said: &Term,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        let want = self.rpn(said);
        let held = self.carried(r, facts, lines);
        let term = self
            .line_written(r, lines)
            .map(|l| l.claim)
            .unwrap_or_default();
        if term == want {
            return Ok(Built(held));
        }
        let known = facts.copy();
        self.unpack_all(&term, &held, scope, &known);
        if let Some(p) = self.held(&known, &want, scope)? {
            return Ok(Built(p));
        }
        // A bound the line's membership implies, read off what the line
        // states and nothing else in scope.
        for (s, proof) in self.stated_by(r, scope, &known, lines)? {
            let proof = if s == term { Some(held.clone()) } else { proof };
            let Some(proof) = proof else {
                continue;
            };
            let more = self.implied(&s, &proof, scope, &known)?;
            if let Some(p) = self.held(&more, &want, scope)? {
                return Ok(Built(p));
            }
        }
        Ok(Route::no("that line does not reach the fact"))
    }

    /// ( scope -> ( A - B ) <_ 0 ) from a cited A <_ B.
    pub(super) fn difference_le(
        &mut self,
        scope: &Rpn,
        was: &[Rpn],
        given: &Proof,
        facts: &Facts,
    ) -> Checked<Proof> {
        let gap = t!(was[0], was[1], "cmin", "co");
        let r0 = self.membership(&was[0], "cr", scope, facts)?;
        let r1 = self.membership(&was[1], "cr", scope, facts)?;
        let law = self
            .b
            .ap("suble0", &binds! {"A" => &was[0], "B" => &was[1]}, &[]);
        let turn = self.b.ap(
            "syl2anc",
            &binds! {"ph" => scope, "ps" => t!(was[0], "cr", "wcel"), "ch" => t!(was[1], "cr", "wcel"),
            "th" => t!(t!(gap, "cc0", "cle", "wbr"), t!(was[0], was[1], "cle", "wbr"), "wb")},
            &[&r0, &r1, &law],
        );
        Ok(self.b.ap(
            "mpbird",
            &binds! {"ph" => scope, "ps" => t!(gap, "cc0", "cle", "wbr"), "ch" => t!(was[0], was[1], "cle", "wbr")},
            &[given, &turn],
        ))
    }

    /// The claim as one cited equation, scaled: an equation may be
    /// multiplied by anything, which is what lets one cited equation carry a
    /// claim on its own.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn one_equation_scaled(
        &mut self,
        cited: &(String, Term),
        times: &Q,
        left: &Rpn,
        right: &Rpn,
        how: &str,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        let (r, said) = cited;
        let Some(_) = order_sides(said).filter(|s| s.2 == "=") else {
            return Ok(Route::no("the cited fact is not an equation"));
        };
        let Some(numeral) = field::spell_coefficient(times) else {
            return Ok(Route::no(format!(
                "{} is not a whole number",
                super::super::normal::show(times)
            )));
        };
        let mut w = Work::plain(scope, facts);
        let was: Vec<Rpn> = said.children().iter().map(|c| self.rpn(c)).collect();
        let gap = t!(was[0], was[1], "cmin", "co");
        let scaled = t!(numeral, gap, "cmul", "co");
        let span = t!(left, right, "cmin", "co");
        let alike = self.same_polynomial(&mut w, &span, &scaled)?;
        let stated = self.cited_fact(r, said, scope, facts, lines)?;
        let (alike, stated) = (take!(alike), take!(stated));
        let zeroed = self.difference_zero(&mut w, &was, &stated)?;
        let lifted = self.b.ap(
            "oveq2d",
            &binds! {"ph" => scope, "A" => &gap, "B" => "cc0", "C" => &numeral, "F" => "cmul"},
            &[&zeroed],
        );
        let c = w.e.coefficient(&self.ask(&w.spec), times);
        let law = self.b.ap("mul01", &binds! {"A" => &numeral}, &[]);
        let at_zero = t!(numeral, "cc0", "cmul", "co");
        let naught = self.b.ap(
            "syl",
            &binds! {"ph" => scope, "ps" => t!(numeral, "cc", "wcel"), "ch" => t!(at_zero, "cc0", "wceq")},
            &[&c, &law],
        );
        let inner = w.e.chain(
            &self.ask(&w.spec),
            &lifted,
            &naught,
            &scaled,
            &at_zero,
            &t!("cc0"),
        );
        let reached = w.e.chain(
            &self.ask(&w.spec),
            &alike,
            &inner,
            &span,
            &scaled,
            &t!("cc0"),
        );
        if how == "=" {
            let cl = self.membership(left, "cc", scope, facts)?;
            let cr = self.membership(right, "cc", scope, facts)?;
            let law = self
                .b
                .ap("subeq0", &binds! {"A" => left, "B" => right}, &[]);
            let turn = self.b.ap(
                "syl2anc",
                &binds! {"ph" => scope, "ps" => t!(left, "cc", "wcel"), "ch" => t!(right, "cc", "wcel"),
                "th" => t!(t!(span, "cc0", "wceq"), t!(left, right, "wceq"), "wb")},
                &[&cl, &cr, &law],
            );
            return Ok(Built(self.b.ap(
                "mpbid",
                &binds! {"ph" => scope, "ps" => t!(span, "cc0", "wceq"), "ch" => t!(left, right, "wceq")},
                &[&reached, &turn],
            )));
        }
        if how != "<=" {
            return Ok(Route::no(format!("a {how} conclusion is not written")));
        }
        // A difference that is zero is at most zero.
        let rl = self.membership(left, "cr", scope, facts)?;
        let rr = self.membership(right, "cr", scope, facts)?;
        let law = self
            .b
            .ap("resubcl", &binds! {"A" => left, "B" => right}, &[]);
        let real = self.b.ap(
            "syl2anc",
            &binds! {"ph" => scope, "ps" => t!(left, "cr", "wcel"), "ch" => t!(right, "cr", "wcel"), "th" => t!(span, "cr", "wcel")},
            &[&rl, &rr, &law],
        );
        let at_most = self.b.ap(
            "eqled",
            &binds! {"ph" => scope, "A" => &span, "B" => "cc0"},
            &[&real, &reached],
        );
        // A difference at most zero is what `<_` says of the two sides.
        let rl = self.membership(left, "cr", scope, facts)?;
        let rr = self.membership(right, "cr", scope, facts)?;
        let law = self
            .b
            .ap("suble0", &binds! {"A" => left, "B" => right}, &[]);
        let turn = self.b.ap(
            "syl2anc",
            &binds! {"ph" => scope, "ps" => t!(left, "cr", "wcel"), "ch" => t!(right, "cr", "wcel"),
            "th" => t!(t!(span, "cc0", "cle", "wbr"), t!(left, right, "cle", "wbr"), "wb")},
            &[&rl, &rr, &law],
        );
        Ok(Built(self.b.ap(
            "mpbid",
            &binds! {"ph" => scope, "ps" => t!(span, "cc0", "cle", "wbr"), "ch" => t!(left, right, "cle", "wbr")},
            &[&at_most, &turn],
        )))
    }

    /// ( scope -> ( A - B ) = 0 ) from a cited A = B.
    pub(super) fn difference_zero(
        &mut self,
        w: &mut Work,
        was: &[Rpn],
        given: &Proof,
    ) -> Checked<Proof> {
        let scope = w.spec.scope.clone();
        let a0 = self.membership(&was[0], "cc", &scope, &w.spec.facts.clone())?;
        let a1 = self.membership(&was[1], "cc", &scope, &w.spec.facts.clone())?;
        let gap = t!(was[0], was[1], "cmin", "co");
        let law = self
            .b
            .ap("subeq0", &binds! {"A" => &was[0], "B" => &was[1]}, &[]);
        let turn = self.b.ap(
            "syl2anc",
            &binds! {"ph" => &scope, "ps" => t!(was[0], "cc", "wcel"), "ch" => t!(was[1], "cc", "wcel"),
            "th" => t!(t!(gap, "cc0", "wceq"), t!(was[0], was[1], "wceq"), "wb")},
            &[&a0, &a1, &law],
        );
        Ok(self.b.ap(
            "mpbird",
            &binds! {"ph" => &scope, "ps" => t!(gap, "cc0", "wceq"), "ch" => t!(was[0], was[1], "wceq")},
            &[given, &turn],
        ))
    }
}
