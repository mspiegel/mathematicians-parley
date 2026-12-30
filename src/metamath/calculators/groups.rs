//! `group algebra` (`METAMATH.md`, "Products in a group"): each side of the
//! claim is taken to the word `methods::group_algebra` reads it as, a
//! product of powers bracketed to the left, each element written
//! `( n ( .g ` G ) x )` whatever n is; two sides that are one word are then
//! equal. Where the checker recorded an equation the claim is made by, the
//! equation multiplied on both sides stands between the two.

use std::slice;

use super::*;
use crate::checker::record::{EquationUsed, GroupMade};
use crate::metamath::reading::structure_of;
use crate::methods::field::{self, Poly};
use crate::methods::group_algebra::written_out;

/// The group a step works in, and what its proofs all ask.
pub(super) struct Within<'s> {
    pub(super) scope: &'s Rpn,
    pub(super) facts: &'s Facts,
    /// `facts`, and what the scope says, the elements' `let` lines among it.
    pub(super) said: Facts,
    /// The structure whose base the group's letter names.
    pub(super) group: Rpn,
    /// ( scope -> group e. Grp )
    pub(super) is_group: Proof,
}

impl Within<'_> {
    pub(super) fn part(&self, label: &str) -> Rpn {
        t!(&self.group, label, "cfv")
    }

    pub(super) fn times(&self, a: &Rpn, b: &Rpn) -> Rpn {
        t!(a, b, self.part("cplusg"), "co")
    }

    pub(super) fn power(&self, n: &Rpn, x: &Rpn) -> Rpn {
        t!(n, x, self.part("cmg"), "co")
    }

    fn inverse(&self, x: &Rpn) -> Rpn {
        t!(x, self.part("cminusg"), "cfv")
    }
}

/// One factor of a word.
#[derive(Clone)]
pub(super) struct Factor {
    pub(super) element: Rpn,
    /// The word a product raised to no numeral is; `element` is its term.
    pub(super) product: Option<Factors>,
    pub(super) exponent: Poly,
}

/// A word of the group, its factors bracketed to the left; with no factor,
/// the identity.
pub(super) type Factors = Vec<Factor>;

/// An equation as a step uses it: ( scope -> from = to ).
pub(super) struct Equal {
    pub(super) from: Rpn,
    pub(super) to: Rpn,
    pub(super) proof: Proof,
}

/// A term taken to a word.
pub(super) struct Worded {
    pub(super) word: Factors,
    /// ( scope -> term = word )
    pub(super) proof: Proof,
}

/// An exponent as the word writes it: its terms in the order a polynomial
/// is written, each its coefficient times its atoms.
pub(super) fn spelt(exponent: &Poly) -> Rpn {
    let mut terms: Vec<_> = exponent.terms.iter().collect();
    terms.sort_by_key(|(m, _)| field::order(m));
    terms
        .into_iter()
        .map(|(monomial, weight)| {
            let size = field::spell_rational(weight);
            let atoms = monomial.iter().map(|(atom, k)| match k {
                1 => atom.clone(),
                _ => t!(atom, field::numeral(*k), "cexp", "co"),
            });
            match atoms.reduce(|a, b| t!(a, b, "cmul", "co")) {
                None => size,
                Some(product) if *weight == field::q(1) => product,
                Some(product) => t!(size, product, "cmul", "co"),
            }
        })
        .reduce(|a, b| t!(a, b, "caddc", "co"))
        .unwrap_or_else(|| t!("cc0"))
}

impl Factor {
    pub(super) fn n(&self) -> Rpn {
        spelt(&self.exponent)
    }

    /// The product and the numeral of a power that is written out
    /// (`written_out`); None of any other.
    fn to_a_numeral(&self) -> Option<(Factors, i64)> {
        let product = self.product.as_ref()?;
        let k = self.exponent.constant_value()?.to_integer().to_i64()?;
        written_out(k, product.len()).map(|_| (product.clone(), k))
    }
}

pub(super) fn word_term(word: &[Factor], g: &Within) -> Rpn {
    word.iter()
        .map(|f| g.power(&f.n(), &f.element))
        .reduce(|a, b| g.times(&a, &b))
        .unwrap_or_else(|| g.part("c0g"))
}

impl Elaborator<'_> {
    /// The claim of a `group algebra` step, proved as the checker recorded
    /// it is made.
    pub(super) fn group_combined(
        &mut self,
        made: &GroupMade,
        out: &WrittenOut,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let g = take!(self.within_group(made.group.as_str(), scope, facts)?);
        let Sides { left, right } = self.equation_sides(&out.term);
        let of_left = take!(self.worded(&self.to_term(&left), &g)?);
        let of_right = take!(self.worded(&self.to_term(&right), &g)?);
        let word_left = word_term(&of_left.word, &g);
        let word_right = word_term(&of_right.word, &g);
        let Some(used) = &made.used else {
            if word_left != word_right {
                return Ok(Route::no("two sides the checker read as one word"));
            }
            return Ok(Built(self.b.ap(
                "eqtr4d",
                &binds! {"ph" => scope, "A" => &left, "B" => &word_left, "C" => &right},
                &[&of_left.proof, &of_right.proof],
            )));
        };
        let Equal { from, to, proof } = take!(self.equation_multiplied(used, &g, out)?);
        let first = take!(self.worded(&self.to_term(&from), &g)?);
        let second = take!(self.worded(&self.to_term(&to), &g)?);
        if word_term(&first.word, &g) != word_left
            || word_term(&second.word, &g) != word_right
        {
            return Ok(Route::no("an equation the checker found to make the claim"));
        }
        let opens = self.b.ap(
            "eqtr4d",
            &binds! {"ph" => scope, "A" => &left, "B" => &word_left, "C" => &from},
            &[&of_left.proof, &first.proof],
        );
        let across = self.b.ap(
            "eqtrd",
            &binds! {"ph" => scope, "A" => &left, "B" => &from, "C" => &to},
            &[&opens, &proof],
        );
        let ends = self.b.ap(
            "eqtr4d",
            &binds! {"ph" => scope, "A" => &to, "B" => &word_right, "C" => &right},
            &[&second.proof, &of_right.proof],
        );
        Ok(Built(self.b.ap(
            "eqtrd",
            &binds! {"ph" => scope, "A" => &left, "B" => &to, "C" => &right},
            &[&across, &ends],
        )))
    }

    /// The group a step's record names, for what its proofs all ask.
    pub(super) fn within_group<'s>(
        &mut self,
        letter: &str,
        scope: &'s Rpn,
        facts: &'s Facts,
    ) -> Checked<Route<Within<'s>>> {
        let named = self.names.get(letter);
        let Some(group) = named.and_then(structure_of) else {
            return Ok(Route::no("a group the build has not named"));
        };
        self.within_structure(group, scope, facts)
    }

    /// `within_group` of a group by its structure.
    pub(super) fn within_structure<'s>(
        &mut self,
        group: Rpn,
        scope: &'s Rpn,
        facts: &'s Facts,
    ) -> Checked<Route<Within<'s>>> {
        let grp = self.to_term(&t!(&group, "cgrp", "wcel"));
        let said = facts.with(&self.scope_facts(scope));
        let is_group = take!(self.settle(&grp, scope, &said, 3)?);
        Ok(Built(Within {
            scope,
            facts,
            said,
            group,
            is_group,
        }))
    }

    /// The equation `used` with its sides multiplied as the checker
    /// recorded.
    pub(super) fn equation_multiplied(
        &mut self,
        used: &EquationUsed,
        g: &Within,
        out: &WrittenOut,
    ) -> Checked<Route<Equal>> {
        let Equal {
            from: mut a,
            to: mut b,
            mut proof,
        } = take!(self.equation_cited(used, g, out)?);
        let op = g.part("cplusg");
        if let Some(before) = &used.before {
            let by = self.term(before)?;
            proof = self.b.ap(
                "oveq2d",
                &binds! {"ph" => g.scope, "A" => &a, "B" => &b, "C" => &by, "F" => &op},
                &[&proof],
            );
            (a, b) = (g.times(&by, &a), g.times(&by, &b));
        }
        if let Some(after) = &used.after {
            let by = self.term(after)?;
            proof = self.b.ap(
                "oveq1d",
                &binds! {"ph" => g.scope, "A" => &a, "B" => &b, "C" => &by, "F" => &op},
                &[&proof],
            );
            (a, b) = (g.times(&a, &by), g.times(&b, &by));
        }
        Ok(Built(Equal {
            from: a,
            to: b,
            proof,
        }))
    }

    /// The equation `used`, read from the side the record says.
    pub(super) fn equation_cited(
        &mut self,
        used: &EquationUsed,
        g: &Within,
        out: &WrittenOut,
    ) -> Checked<Route<Equal>> {
        let OrderFact::Line(at) = &used.fact else {
            return Ok(Route::no("an equation other than a cited line's"));
        };
        let written = self.cited_read_here(&at.line, &at.written)?;
        let said = self.read_alike(&self.to_term(&written), &out.read);
        let proof =
            take!(self.cited_fact(&at.line, &said, g.scope, g.facts, &out.lines)?);
        let Sides { left, right } = self.equation_sides(&self.rpn(&said));
        if !used.turned {
            return Ok(Built(Equal {
                from: left,
                to: right,
                proof,
            }));
        }
        let turned = self.b.ap(
            "eqcomd",
            &binds! {"ph" => g.scope, "A" => &left, "B" => &right},
            &[&proof],
        );
        Ok(Built(Equal {
            from: right,
            to: left,
            proof: turned,
        }))
    }

    /// `term` taken to its word, read as `group_algebra::Reader` reads it.
    pub(super) fn worded(&mut self, term: &Term, g: &Within) -> Checked<Route<Worded>> {
        let whole = self.rpn(term);
        let kids: Vec<Rpn> = term.children().iter().map(|k| self.rpn(k)).collect();
        match (term.label(), kids.as_slice()) {
            _ if whole == g.part("c0g") => Ok(Built(Worded {
                word: Factors::new(),
                proof: self.word_itself(&whole, g),
            })),
            (Some("co"), [a, b, op]) if *op == g.part("cplusg") => {
                let first = take!(self.worded(&term.children()[0], g)?);
                let second = take!(self.worded(&term.children()[1], g)?);
                let (wa, wb) = (word_term(&first.word, g), word_term(&second.word, g));
                let sides = self.b.ap(
                    "oveq12d",
                    &binds! {"ph" => g.scope, "A" => a, "B" => &wa, "C" => b, "D" => &wb, "F" => op},
                    &[&first.proof, &second.proof],
                );
                let joined = take!(self.words_joined(&first.word, &second.word, g)?);
                Ok(Built(self.word_after(
                    &whole,
                    &g.times(&wa, &wb),
                    sides,
                    joined,
                    g,
                )))
            }
            (Some("cfv"), [x, inv]) if *inv == g.part("cminusg") => {
                let of = take!(self.worded(&term.children()[0], g)?);
                let wx = word_term(&of.word, g);
                let sides = self.b.ap(
                    "fveq2d",
                    &binds! {"ph" => g.scope, "A" => x, "B" => &wx, "F" => inv},
                    &[&of.proof],
                );
                let turned = take!(self.word_inverted(&of.word, g)?);
                Ok(Built(self.word_after(
                    &whole,
                    &g.inverse(&wx),
                    sides,
                    turned,
                    g,
                )))
            }
            (Some("co"), [n, x, pow]) if *pow == g.part("cmg") => {
                let labels = self.b.flabel.clone();
                let Some(by) = field::whole_polynomial(&term.children()[0], &labels)
                else {
                    return self.element_worded(&whole, g);
                };
                if let Some(inner) = take!(self.power_of_a_power(term, &by, g)?) {
                    return Ok(Built(inner));
                }
                let of = take!(self.worded(&term.children()[1], g)?);
                let wx = word_term(&of.word, g);
                // The exponent as the word writes it, and the element: the
                // word the page's stands for.
                let mut w = self.group_exponents(g);
                let m = spelt(&by);
                let exponent = take!(self.same_polynomial(&mut w, n, &m)?);
                let sides = self.b.ap(
                    "oveq12d",
                    &binds! {"ph" => g.scope, "A" => n, "B" => &m, "C" => x, "D" => &wx, "F" => pow},
                    &[&exponent, &of.proof],
                );
                let powered = take!(self.word_powered(&of.word, &by, g)?);
                Ok(Built(self.word_after(
                    &whole,
                    &g.power(&m, &wx),
                    sides,
                    powered,
                    g,
                )))
            }
            _ => self.element_worded(&whole, g),
        }
    }

    /// A power of a power, `( n .g ( m .g x ) )` with n said as `by`, taken
    /// to the word of the one power it is; None where what it is a power of
    /// is no power to an exponent that reads.
    fn power_of_a_power(
        &mut self,
        term: &Term,
        by: &Poly,
        g: &Within,
    ) -> Checked<Route<Option<Worded>>> {
        let [outer, inside, _] = term.children() else {
            return Ok(Built(None));
        };
        let (Some("co"), [inner, x, pow]) = (inside.label(), inside.children()) else {
            return Ok(Built(None));
        };
        if self.rpn(pow) != g.part("cmg") {
            return Ok(Built(None));
        }
        let labels = self.b.flabel.clone();
        let Some(times) = field::whole_polynomial(inner, &labels) else {
            return Ok(Built(None));
        };
        let (n, m, x) = (self.rpn(outer), self.rpn(inner), self.rpn(x));
        let k = spelt(&by.times(&times));
        let mut w = self.group_exponents(g);
        let product = t!(&n, &m, "cmul", "co");
        let multiplied = take!(self.same_polynomial(&mut w, &product, &k)?);
        let n_held = self.whole_held(&n, g)?;
        let m_held = self.whole_held(&m, g)?;
        let x_held = take!(self.element_held(&x, g)?);
        let one = self.b.ap(
            "gwpow",
            &binds! {"ph" => g.scope, "G" => &g.group, "N" => &n, "M" => &m, "K" => &k, "X" => &x},
            &[&g.is_group, &n_held, &m_held, &x_held, &multiplied],
        );
        let power = g.power(&k, &x);
        let read = take!(self.worded(&self.to_term(&power), g)?);
        Ok(Built(Some(self.word_after(
            &self.rpn(term),
            &power,
            one,
            read,
            g,
        ))))
    }

    /// An element the reading does not take apart: its first power.
    fn element_worded(&mut self, x: &Rpn, g: &Within) -> Checked<Route<Worded>> {
        let member = take!(self.element_held(x, g)?);
        Ok(Built(Worded {
            word: vec![Factor {
                element: x.clone(),
                product: None,
                exponent: field::one(),
            }],
            proof: self.b.ap(
                "gwone",
                &binds! {"ph" => g.scope, "G" => &g.group, "X" => x},
                &[&member],
            ),
        }))
    }

    /// `whole` = `middle` by `first`, and `middle` the word `then` gives it.
    pub(super) fn word_after(
        &self,
        whole: &Rpn,
        middle: &Rpn,
        first: Proof,
        then: Worded,
        g: &Within,
    ) -> Worded {
        let end = word_term(&then.word, g);
        Worded {
            proof: self.b.ap(
                "eqtrd",
                &binds! {"ph" => g.scope, "A" => whole, "B" => middle, "C" => &end},
                &[&first, &then.proof],
            ),
            word: then.word,
        }
    }

    /// ( scope -> a = a )
    pub(super) fn word_itself(&self, a: &Rpn, g: &Within) -> Proof {
        self.b.ap("eqidd", &binds! {"ph" => g.scope, "A" => a}, &[])
    }

    pub(super) fn group_exponents(&self, g: &Within) -> Work {
        Work::plain(g.scope, g.facts)
    }

    /// ( scope -> x e. ( Base ` G ) ): a product, an inverse, a power and the
    /// identity by the group's laws, and any other element as its line says.
    pub(super) fn element_held(
        &mut self,
        x: &Rpn,
        g: &Within,
    ) -> Checked<Route<Proof>> {
        let term = self.to_term(x);
        let kids: Vec<Rpn> = term.children().iter().map(|k| self.rpn(k)).collect();
        let base = g.part("cbs");
        let same = |of: &Rpn| pf!(self.b; of, "eqid");
        let (same_base, same_identity) = (same(&base), same(&g.part("c0g")));
        let same_inverse = same(&g.part("cminusg"));
        match (term.label(), kids.as_slice()) {
            _ if *x == g.part("c0g") => Ok(Built(self.b.ap(
                "grpidcld",
                &binds! {"ph" => g.scope, "B" => &base, "G" => &g.group, ".0." => x},
                &[&same_base, &same_identity, &g.is_group],
            ))),
            (Some("co"), [a, b, op]) if *op == g.part("cplusg") => {
                let first = take!(self.element_held(a, g)?);
                let second = take!(self.element_held(b, g)?);
                Ok(Built(self.b.ap(
                    "gwcl",
                    &binds! {"ph" => g.scope, "G" => &g.group, "X" => a, "Y" => b},
                    &[&g.is_group, &first, &second],
                )))
            }
            (Some("co"), [n, a, pow]) if *pow == g.part("cmg") => {
                let of = take!(self.element_held(a, g)?);
                let whole = self.whole_held(n, g)?;
                Ok(Built(self.b.ap(
                    "gwmulcl",
                    &binds! {"ph" => g.scope, "G" => &g.group, "N" => n, "X" => a},
                    &[&g.is_group, &whole, &of],
                )))
            }
            (Some("cfv"), [a, inv]) if *inv == g.part("cminusg") => {
                let of = take!(self.element_held(a, g)?);
                Ok(Built(self.b.ap(
                    "grpinvcld",
                    &binds! {"ph" => g.scope, "B" => &base, "G" => &g.group, "N" => inv, "X" => a},
                    &[&same_base, &same_inverse, &g.is_group, &of],
                )))
            }
            _ => {
                let said = self.to_term(&t!(x, base, "wcel"));
                self.settle(&said, g.scope, &g.said, 3)
            }
        }
    }

    /// ( scope -> n e. ZZ )
    pub(super) fn whole_held(&mut self, n: &Rpn, g: &Within) -> Checked<Proof> {
        self.membership(n, "cz", g.scope, g.facts)
    }

    /// ( scope -> word e. ( Base ` G ) )
    pub(super) fn word_held(
        &mut self,
        word: &[Factor],
        g: &Within,
    ) -> Checked<Route<Proof>> {
        let Some((last, front)) = word.split_last() else {
            return self.element_held(&g.part("c0g"), g);
        };
        let x = take!(self.element_held(&last.element, g)?);
        let n = self.whole_held(&last.n(), g)?;
        let power = self.b.ap(
            "gwmulcl",
            &binds! {"ph" => g.scope, "G" => &g.group, "N" => last.n(), "X" => &last.element},
            &[&g.is_group, &n, &x],
        );
        if front.is_empty() {
            return Ok(Built(power));
        }
        let before = take!(self.word_held(front, g)?);
        Ok(Built(self.b.ap(
            "gwcl",
            &binds! {"ph" => g.scope, "G" => &g.group, "X" => word_term(front, g),
            "Y" => word_term(slice::from_ref(last), g)},
            &[&g.is_group, &before, &power],
        )))
    }

    /// The product of two words, taken to one: the second put after the
    /// first a factor at a time.
    pub(super) fn words_joined(
        &mut self,
        a: &[Factor],
        b: &[Factor],
        g: &Within,
    ) -> Checked<Route<Worded>> {
        let (wa, wb) = (word_term(a, g), word_term(b, g));
        let Some((last, front)) = b.split_last().filter(|_| !a.is_empty()) else {
            // One of them is the identity.
            let (rest, lemma) = match b.is_empty() {
                true => (a, "gwid2"),
                false => (b, "gwid1"),
            };
            let held = take!(self.word_held(rest, g)?);
            return Ok(Built(Worded {
                word: rest.to_vec(),
                proof: self.b.ap(
                    lemma,
                    &binds! {"ph" => g.scope, "G" => &g.group, "X" => word_term(rest, g)},
                    &[&g.is_group, &held],
                ),
            }));
        };
        if front.is_empty() {
            return self.factor_put(a, last, g);
        }
        let before = take!(self.words_joined(a, front, g)?);
        let wv = word_term(&before.word, g);
        let (wf, wl) = (word_term(front, g), word_term(slice::from_ref(last), g));
        let a_held = take!(self.word_held(a, g)?);
        let front_held = take!(self.word_held(front, g)?);
        let last_held = take!(self.word_held(slice::from_ref(last), g)?);
        let moved = self.b.ap(
            "gwput",
            &binds! {"ph" => g.scope, "G" => &g.group, "X" => &wa, "Y" => &wf, "Z" => &wl, "V" => &wv},
            &[&g.is_group, &a_held, &front_held, &last_held, &before.proof],
        );
        let ended = match before.word.is_empty() {
            true => take!(self.words_joined(&before.word, slice::from_ref(last), g)?),
            false => take!(self.factor_put(&before.word, last, g)?),
        };
        Ok(Built(self.word_after(
            &g.times(&wa, &wb),
            &g.times(&wv, &wl),
            moved,
            ended,
            g,
        )))
    }

    /// A word, not empty, with one factor put after it: a power of the
    /// element it ends on joins that one, and the two are gone where their
    /// exponents cancel.
    fn factor_put(
        &mut self,
        word: &[Factor],
        with: &Factor,
        g: &Within,
    ) -> Checked<Route<Worded>> {
        let Some((last, front)) = word.split_last() else {
            return Ok(Route::no("a factor put after no word"));
        };
        if last.element != with.element {
            let longer: Factors = word.iter().chain([with]).cloned().collect();
            let term = word_term(&longer, g);
            return Ok(Built(Worded {
                proof: self.word_itself(&term, g),
                word: longer,
            }));
        }
        let sum = last.exponent.plus(&with.exponent);
        let (m, n, k) = (last.n(), with.n(), spelt(&sum));
        let mut w = self.group_exponents(g);
        let added =
            take!(self.same_polynomial(&mut w, &t!(&m, &n, "caddc", "co"), &k)?);
        let m_held = self.whole_held(&m, g)?;
        let n_held = self.whole_held(&n, g)?;
        let x = take!(self.element_held(&with.element, g)?);
        let gone = sum.zero();
        let mut joined = front.to_vec();
        if !gone {
            joined.push(Factor {
                exponent: sum.clone(),
                ..with.clone()
            });
        }
        let u = word_term(front, g);
        let mut binds = binds! {"ph" => g.scope, "G" => &g.group, "M" => &m, "N" => &n, "X" => &with.element};
        if !gone {
            binds.extend(binds! {"K" => &k});
        }
        let proof = match front.is_empty() {
            true => self.b.ap(
                if gone { "gwjoin0" } else { "gwjoin" },
                &binds,
                &[&g.is_group, &m_held, &n_held, &x, &added],
            ),
            false => {
                let u_held = take!(self.word_held(front, g)?);
                binds.extend(binds! {"U" => &u});
                self.b.ap(
                    if gone { "gwjoinu0" } else { "gwjoinu" },
                    &binds,
                    &[&g.is_group, &u_held, &m_held, &n_held, &x, &added],
                )
            }
        };
        let put = Worded {
            word: joined,
            proof,
        };
        // A product whose exponents have come to a numeral is written out.
        let whole = g.times(&word_term(word, g), &word_term(slice::from_ref(with), g));
        let Some((many, k)) = put.word.last().and_then(Factor::to_a_numeral) else {
            return Ok(Built(put));
        };
        let power = word_term(&put.word[front.len()..], g);
        let out = take!(self.word_repeated(&many, k, g)?);
        if front.is_empty() {
            return Ok(Built(self.word_after(&whole, &power, put.proof, out, g)));
        }
        let wo = word_term(&out.word, g);
        let (one, other) = (g.times(&u, &power), g.times(&u, &wo));
        let sides = self.b.ap(
            "oveq2d",
            &binds! {"ph" => g.scope, "A" => &power, "B" => &wo, "C" => &u, "F" => g.part("cplusg")},
            &[&out.proof],
        );
        let joined = take!(self.words_joined(front, &out.word, g)?);
        let rest = self.word_after(&one, &other, sides, joined, g);
        Ok(Built(self.word_after(&whole, &one, put.proof, rest, g)))
    }

    /// The inverse of a word: its factors the other way round, each to the
    /// negated exponent.
    fn word_inverted(&mut self, word: &[Factor], g: &Within) -> Checked<Route<Worded>> {
        let Some((last, front)) = word.split_last() else {
            return Ok(Built(Worded {
                word: Factors::new(),
                proof: self.b.ap(
                    "gwinv0",
                    &binds! {"ph" => g.scope, "G" => &g.group},
                    &[&g.is_group],
                ),
            }));
        };
        if front.is_empty() {
            let turned = Factor {
                exponent: last.exponent.scaled(&field::q(-1)),
                ..last.clone()
            };
            let (m, k) = (last.n(), turned.n());
            let mut w = self.group_exponents(g);
            let negated = take!(self.same_polynomial(&mut w, &t!(&m, "cneg"), &k)?);
            let m_held = self.whole_held(&m, g)?;
            let x = take!(self.element_held(&last.element, g)?);
            return Ok(Built(Worded {
                proof: self.b.ap(
                    "gwneg",
                    &binds! {"ph" => g.scope, "G" => &g.group, "M" => &m, "K" => &k, "X" => &last.element},
                    &[&g.is_group, &m_held, &x, &negated],
                ),
                word: vec![turned],
            }));
        }
        let last = slice::from_ref(last);
        let (wf, wl) = (word_term(front, g), word_term(last, g));
        let front_held = take!(self.word_held(front, g)?);
        let last_held = take!(self.word_held(last, g)?);
        let apart = self.b.ap(
            "gwinv",
            &binds! {"ph" => g.scope, "G" => &g.group, "X" => &wf, "Y" => &wl},
            &[&g.is_group, &front_held, &last_held],
        );
        let first = take!(self.word_inverted(last, g)?);
        let second = take!(self.word_inverted(front, g)?);
        let (a, b) = (word_term(&first.word, g), word_term(&second.word, g));
        let (ia, ib) = (g.inverse(&wl), g.inverse(&wf));
        let sides = self.b.ap(
            "oveq12d",
            &binds! {"ph" => g.scope, "A" => &ia, "B" => &a, "C" => &ib, "D" => &b, "F" => g.part("cplusg")},
            &[&first.proof, &second.proof],
        );
        let joined = take!(self.words_joined(&first.word, &second.word, g)?);
        let product = g.times(&ia, &ib);
        let one = self.word_after(&product, &g.times(&a, &b), sides, joined, g);
        Ok(Built(self.word_after(
            &g.inverse(&g.times(&wf, &wl)),
            &product,
            apart,
            one,
            g,
        )))
    }

    /// `( by .g word )` taken to a word: of the identity, the identity; of
    /// one power, one with the exponents multiplied; and of more, the word
    /// written out as many times as a numeral says, or a power of it as one
    /// element.
    pub(super) fn word_powered(
        &mut self,
        word: &[Factor],
        by: &Poly,
        g: &Within,
    ) -> Checked<Route<Worded>> {
        let n = spelt(by);
        let term = word_term(word, g);
        let n_held = self.whole_held(&n, g)?;
        let one = match word {
            [] => {
                return Ok(Built(Worded {
                    word: Factors::new(),
                    proof: self.b.ap(
                        "gwpow0",
                        &binds! {"ph" => g.scope, "G" => &g.group, "N" => &n},
                        &[&g.is_group, &n_held],
                    ),
                }))
            }
            [one] => one,
            _ => {
                let power = Factor {
                    element: term,
                    product: Some(word.to_vec()),
                    exponent: by.clone(),
                };
                if let Some((_, k)) = power.to_a_numeral() {
                    return self.word_repeated(word, k, g);
                }
                let word = vec![power];
                let proof = self.word_itself(&word_term(&word, g), g);
                return Ok(Built(Worded { word, proof }));
            }
        };
        let product = Factor {
            exponent: one.exponent.times(by),
            ..one.clone()
        };
        let (m, k) = (one.n(), product.n());
        let mut w = self.group_exponents(g);
        let multiplied =
            take!(self.same_polynomial(&mut w, &t!(&n, &m, "cmul", "co"), &k)?);
        let m_held = self.whole_held(&m, g)?;
        let x = take!(self.element_held(&one.element, g)?);
        let proof = self.b.ap(
            "gwpow",
            &binds! {"ph" => g.scope, "G" => &g.group, "N" => &n, "M" => &m, "K" => &k, "X" => &one.element},
            &[&g.is_group, &n_held, &m_held, &x, &multiplied],
        );
        if !product.exponent.zero() {
            return Ok(Built(Worded {
                word: vec![product],
                proof,
            }));
        }
        let nought = self.power_nought(&one.element, x, g);
        Ok(Built(self.word_after(
            &g.power(&n, &term),
            &g.power(&k, &one.element),
            proof,
            nought,
            g,
        )))
    }

    /// `( 0 .g x )` as the word it is, the identity, x an element by `held`.
    fn power_nought(&self, x: &Rpn, held: Proof, g: &Within) -> Worded {
        Worded {
            word: Factors::new(),
            proof: self.b.ap(
                "gwzero",
                &binds! {"ph" => g.scope, "G" => &g.group, "X" => x},
                &[&held],
            ),
        }
    }

    /// `( k .g word )` as the word written out k times, or its inverse so
    /// written where k is negative.
    fn word_repeated(
        &mut self,
        word: &[Factor],
        k: i64,
        g: &Within,
    ) -> Checked<Route<Worded>> {
        let numeral = |k: i64| field::spell_rational(&field::q(k));
        let x = word_term(word, g);
        let held = take!(self.word_held(word, g)?);
        if k == 0 {
            return Ok(Built(self.power_nought(&x, held, g)));
        }
        if k < 0 {
            let m = numeral(-k);
            let m_held = self.whole_held(&m, g)?;
            let apart = self.b.ap(
                "gwnegp",
                &binds! {"ph" => g.scope, "G" => &g.group, "M" => &m, "X" => &x},
                &[&g.is_group, &m_held, &held],
            );
            let many = take!(self.word_repeated(word, -k, g)?);
            let wm = word_term(&many.word, g);
            let sides = self.b.ap(
                "fveq2d",
                &binds! {"ph" => g.scope, "A" => g.power(&m, &x), "B" => &wm, "F" => g.part("cminusg")},
                &[&many.proof],
            );
            let turned = take!(self.word_inverted(&many.word, g)?);
            let inverse = g.inverse(&g.power(&m, &x));
            let one = self.word_after(&inverse, &g.inverse(&wm), sides, turned, g);
            return Ok(Built(self.word_after(
                &g.power(&numeral(k), &x),
                &inverse,
                apart,
                one,
                g,
            )));
        }
        if k == 1 {
            let first = self.b.ap(
                "gwone",
                &binds! {"ph" => g.scope, "G" => &g.group, "X" => &x},
                &[&held],
            );
            return Ok(Built(Worded {
                word: word.to_vec(),
                proof: self.b.ap(
                    "eqcomd",
                    &binds! {"ph" => g.scope, "A" => &x, "B" => g.power(&numeral(1), &x)},
                    &[&first],
                ),
            }));
        }
        let before = take!(self.word_repeated(word, k - 1, g)?);
        let (j, n) = (numeral(k - 1), numeral(k));
        let mut w = self.group_exponents(g);
        let next = t!(&j, &numeral(1), "caddc", "co");
        let added = take!(self.same_polynomial(&mut w, &next, &n)?);
        let j_held = self.whole_held(&j, g)?;
        let apart = self.b.ap(
            "gwsuc",
            &binds! {"ph" => g.scope, "G" => &g.group, "N" => &j, "K" => &n, "X" => &x},
            &[&g.is_group, &j_held, &held, &added],
        );
        let (many, wb) = (g.power(&j, &x), word_term(&before.word, g));
        let sides = self.b.ap(
            "oveq1d",
            &binds! {"ph" => g.scope, "A" => &many, "B" => &wb, "C" => &x, "F" => g.part("cplusg")},
            &[&before.proof],
        );
        let joined = take!(self.words_joined(&before.word, word, g)?);
        let product = g.times(&many, &x);
        let one = self.word_after(&product, &g.times(&wb, &x), sides, joined, g);
        Ok(Built(self.word_after(
            &g.power(&n, &x),
            &product,
            apart,
            one,
            g,
        )))
    }
}
