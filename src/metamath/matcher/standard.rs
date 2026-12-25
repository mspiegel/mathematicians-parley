//! The standard form, applied maps and their proofs.

use std::mem;

use super::*;
use crate::checker::record::Applies;
use crate::corpus::{proof, DefineParts};
use crate::matching::{Meeting, Tree};
use crate::metamath::spell::Binds;
use crate::metamath::tables;
use crate::methods::membership;
use crate::rules::System;

/// `term` with the equation at `place` turned round, `place` a path of the
/// page's tree followed down set.mm's term: a "for all" or a "there is"
/// over a set holds its body third on the page and first in set.mm, one
/// over everything second and first; an "if … then", an "and", an "or" and
/// an "if and only if" hold their sides in the same places in both. None
/// where a step is through any other notation, or the place holds no
/// equation.
fn turned_at(term: &Term, place: &[usize]) -> Option<Term> {
    let kids = term.children();
    let Some((&step, rest)) = place.split_first() else {
        return match (term.label(), kids) {
            (Some("wceq"), [l, r]) => {
                Some(term.with_children(vec![r.clone(), l.clone()]))
            }
            _ => None,
        };
    };
    // The page's "not" over an equation set.mm spells `wne`, `x ≠ y`: its
    // sides are the equation's.
    if let (Some("wne"), 0, [], [l, r]) = (term.label(), step, rest, kids) {
        return Some(term.with_children(vec![r.clone(), l.clone()]));
    }
    let child = match (term.label(), step) {
        (Some("wral" | "wrex"), 2) | (Some("wal" | "wex"), 1) | (Some("wn"), 0) => 0,
        (Some("wi" | "wa" | "wo" | "wb"), k) if k < kids.len() => k,
        _ => return None,
    };
    let mut kids = kids.to_vec();
    kids[child] = turned_at(&kids[child], rest)?;
    Some(term.with_children(kids))
}

/// How a term is written out once where it stands (`Row::WrittenOut`).
enum Written {
    /// A defined name, a map applied, or a rule that asks nothing, proved
    /// as the standard form proves it (`standard_proof`).
    By(How),
    /// A rule whose asks the record gives, already proved (`asking_rule`).
    Proved(Proof),
}

/// What may be read at its argument where two terms are carried one to the
/// other (`written_out_across`), and in which of the two, as the record of
/// the comparison says: `given` is the first term, `want` the second.
#[derive(Clone, Copy)]
pub(in crate::metamath) enum Reads<'r> {
    /// No define: the two differ only in how the build spells them, and a
    /// map the two write is read at its rule wherever it is applied, as the
    /// checker reads one (`matching::standard`).
    Written,
    /// As the checker met the two (`met`, the first term in the tree
    /// `said_in`): each define it read out, in the tree it read it in
    /// (`Meeting::unfolded`); a map the two write where it read one as its
    /// rule (`Meeting::respells`) or read a define out as one
    /// (`Meeting::reads_out_map`); identity elements dropped where it
    /// dropped them (`Meeting::identities`).
    Met { met: &'r Meeting, said_in: Tree },
    /// Each application of the defines `labels` the step cites, in either
    /// term, wherever they stand: the two sides of a link or a step citing
    /// a define (`CheckedTheorem::define_links`, `define_sides`). A map the
    /// two write is read as under `Written`.
    Cited { labels: &'r [String] },
    /// The defines the statement writes out
    /// (`CheckedTheorem::statement_definitions`), in the second term, which
    /// names them.
    Statement,
    /// The defines the checker read the reason being built with written out
    /// (`CheckedTheorem::defines_read`), in the term `side` names: the
    /// caller wrote the other out at those defines. A map the two write is
    /// read as under `Written`.
    Reason { side: Tree },
}

/// The two ends `written_out_across` carries between, each as given and as
/// the build spells it plainly.
#[derive(Clone, Copy)]
struct Ends<'t> {
    given: &'t Term,
    given_read: &'t Term,
    want: &'t Term,
    want_read: &'t Term,
}

/// One reading of a map applied as its rule at the argument
/// (`Row::ReadOut`).
struct MapRead {
    /// The map applied.
    applied: Term,
    /// Its rule at the argument, as the map's body gives it.
    body: Term,
    /// The body with the build's names written out and its plain rules made
    /// (`Row::Plainly`), which the next reading reads or the other side is.
    spelt: Term,
}

impl<'a> Elaborator<'a> {
    /// A map's rule with every setvar it binds over the map's own letter,
    /// but that letter, renamed to letters nothing holds when it is first
    /// asked for: one spelling per map, so that the rule at any value reads
    /// one way wherever it is read. A part of the rule that does not mention
    /// the map's letter, a symbol's function given by recursion, keeps its
    /// letters, so that it is the one term it is wherever else it stands.
    pub(super) fn rule_apart(&mut self, f: &Term) -> Term {
        let key = self.rpn(f);
        if let Some(found) = self.rules_read.get(&key) {
            return found.clone();
        }
        let (bound, rule) = (f.children()[0].clone(), f.children()[2].clone());
        // The map's own letter, where it binds one, is the rule's to keep;
        // every other is moved apart (`put_apart`).
        let own = bound.variable().map(Symbol::of);
        let around = match own {
            Some(letter) => self.letters_bound_around(&rule, letter),
            None => self.letters_bound(&rule),
        };
        let apart: BTreeSet<String> = around
            .into_iter()
            .filter(|v| Some(*v) != own)
            .map(|v| v.to_string())
            .collect();
        let read = self
            .put_apart(&[rule.clone(), f.clone()], &Binding::new(), &apart)
            .and_then(|put| put.into_iter().next())
            .unwrap_or(rule);
        self.rules_read.insert(key, read.clone());
        read
    }

    /// The rules of `rules::STANDARD` set.mm has. A rule that asks something
    /// first holds only where that is so, which a standard form cannot know;
    /// such a rule is `conditional`, and is used only where it closes a
    /// difference the walk has found.
    pub fn rewrites(&mut self, conditional: bool) -> Rc<[Rewrite]> {
        if self.rewrite_rules.is_none() {
            let [plain, asking] = self.standard_rules();
            self.rewrite_rules = Some([plain.into(), asking.into()]);
        }
        Rc::clone(&self.rewrite_rules.as_ref().unwrap()[conditional as usize])
    }

    /// The rules of `rules::STANDARD` set.mm has, those that ask nothing
    /// first and those that do (`rewrites`).
    pub fn standard_rules(&self) -> [Vec<Rewrite>; 2] {
        let mut plain = Vec::new();
        let mut asking = Vec::new();
        for (label, side) in rules::STANDARD {
            let Some(rule) = self.rule_of(label, *side) else {
                continue;
            };
            match self.statement(label).label() == Some("wi") {
                true => asking.push(rule),
                false => plain.push(rule),
            }
        }
        [plain, asking]
    }

    /// The lemma `label` read as a rule from the side that is not `side`
    /// to `side`, below what it asks first; None where set.mm lacks it.
    fn rule_of(&self, label: &str, side: Side) -> Option<Rewrite> {
        if !self.b.sigs.contains_key(label) {
            return None;
        }
        let says = self.statement(label);
        let mut body = says.clone();
        while body.label() == Some("wi") {
            body = body.children()[1].clone();
        }
        let s = side as usize;
        Some(Rewrite {
            label: label.to_string(),
            given: body.children()[1 - s].clone(),
            gives: body.children()[s].clone(),
            names: names_of(&says),
        })
    }

    /// ( where -> one <-> other ) where one of the two is the other in its
    /// other form by a family's lemma saying the two are one
    /// (`rules::OtherForms::both_ways`, `Row::OtherForm`), what the lemma
    /// asks proved from the record (`asked_from_record`). None where
    /// neither is, so the walk goes a level in.
    pub(super) fn closed_other_form(
        &mut self,
        one: &Term,
        other: &Term,
        where_: &Rpn,
        held: &Facts,
    ) -> Checked<Option<Route<Proof>>> {
        if self.rpn(one) == self.rpn(other) {
            return Ok(None);
        }
        let rules: Vec<Rewrite> = rules::OTHER_FORMS
            .iter()
            .filter_map(|f| self.rule_of(f.both_ways, Side::Right))
            .collect();
        let (a, b) = (self.rpn(one), self.rpn(other));
        if let Some((body, proof)) = self.asking_rule_of(&rules, one, where_, held)? {
            if self.rpn(&body) == b {
                return Ok(Some(Built(proof)));
            }
        }
        if let Some((body, proof)) = self.asking_rule_of(&rules, other, where_, held)? {
            if self.rpn(&body) == a {
                return Ok(Some(Built(pf!(self.b; where_, b, a, proof, "bicomd"))));
            }
        }
        Ok(None)
    }

    /// ( where -> cur <-> nxt ), or `=`, for one rewrite at the head.
    pub fn standard_proof(
        &mut self,
        cur: &Term,
        how: &How,
        nxt: &Term,
        where_: &Rpn,
        held: &Facts,
    ) -> Checked<Route<Proof>> {
        let (a, b) = (self.rpn(cur), self.rpn(nxt));
        match how {
            How::Defined => Ok(match self.held(held, &t!(a, b, "wceq"), where_)? {
                Some(p) => Built(p),
                None => Route::no("the equation a define holds is not in hand"),
            }),
            How::Applied if cur.label() == Some("co") => {
                self.proof_at_first_two(cur, nxt, where_, held)
            }
            How::Applied => self.applied_proof(cur, nxt, where_, held, None),
            How::Eqcom => {
                let (left, right) =
                    (self.rpn(&cur.children()[0]), self.rpn(&cur.children()[1]));
                let law =
                    self.b
                        .ap("eqcom", &binds! {"A" => &left, "B" => &right}, &[]);
                Ok(Built(pf!(self.b; t!(a, b, "wb"), where_, law, "a1i")))
            }
            How::Commuted => {
                let goal = self.to_term(&t!(a, b, "wceq"));
                self.settle(&goal, where_, held, 3)
            }
            How::Listed(label) => {
                let goal = self.to_term(&t!(a, b, "wceq"));
                self.apply_lemma(label, &goal, where_, held, None, false, None)
            }
            How::Exchanged(label) => {
                // A formula's two orders say the same, ↔; a term's two are
                // one value, =.
                let join = if self.is_wff(cur) { "wb" } else { "wceq" };
                let goal = self.to_term(&t!(a, b, join));
                self.apply_lemma(label, &goal, where_, held, None, false, None)
            }
            How::Rule(label) => {
                let wff = self.is_wff(cur);
                let join = if wff { "wb" } else { "wceq" };
                if lookup(rules::STANDARD, label) == Some(Side::Right) {
                    let goal = self.to_term(&t!(a, b, join));
                    return self
                        .apply_lemma(label, &goal, where_, held, None, false, None);
                }
                let goal = self.to_term(&t!(b, a, join));
                let made =
                    take!(self
                        .apply_lemma(label, &goal, where_, held, None, false, None)?);
                Ok(Built(if wff {
                    self.b.ap(
                        "bicomd",
                        &binds! {"ph" => where_, "ps" => &b, "ch" => &a},
                        &[&made],
                    )
                } else {
                    self.b.ap(
                        "eqcomd",
                        &binds! {"ph" => where_, "A" => &b, "B" => &a},
                        &[&made],
                    )
                }))
            }
        }
    }

    /// The map a function application applies, written as a map, as the
    /// name a define gave it, or as a map of several arguments applied to
    /// the ones before (`function_read`); else None.
    pub(crate) fn applied_map(&self, term: &Term) -> Option<Term> {
        if term.variable().is_some()
            || term.label() != Some("cfv")
            || term.children().len() != 2
        {
            return None;
        }
        let mut f = term.children()[1].clone();
        if let Some(named) = self.named_body(&f, &self.binding) {
            f = named;
        } else if let Some(read) = self.function_read(&f) {
            f = read;
        }
        if f.variable().is_some()
            || f.label() != Some("cmpt")
            || f.children().len() != 3
        {
            return None;
        }
        Some(f)
    }

    /// ( where -> ( F ` A ) = C ), C the rule of F's map at A, A in the
    /// map's domain as `member` gives it where the caller holds that, and
    /// otherwise as the record places it (`domain_membership`); a decline
    /// where A is not shown to be in the map's domain.
    pub(crate) fn applied_proof(
        &mut self,
        cur: &Term,
        nxt: &Term,
        where_: &Rpn,
        held: &Facts,
        member: Option<Held<'_>>,
    ) -> Checked<Route<Proof>> {
        let (at, written) = (cur.children()[0].clone(), cur.children()[1].clone());
        let own = self.applied_map(cur).expect("an applied map");
        let mut f = own.clone();
        let (mut bound, over, mut rule) = (
            own.children()[0].clone(),
            own.children()[1].clone(),
            own.children()[2].clone(),
        );
        let c = self.rpn(nxt);
        // Where the rule was read in its other spelling, the map is first
        // shown to be the same map over that spelling, closed, and the value
        // is taken there.
        let apart = self.rules_read.get(&self.rpn(&own)).cloned();
        let mut renamed = None;
        if let Some(apart) = apart {
            let was = t!(self.rpn(&bound), "cv");
            if self.rpn(&self.restated(&rule, &was, &self.rpn(&at))) != c {
                f = own.with_children(vec![bound.clone(), over.clone(), apart.clone()]);
                rule = apart;
                renamed = self.class_alpha(&own, &f)?;
                if renamed.is_none() {
                    return Ok(Route::no("the rule is not renamed apart"));
                }
            }
        }
        // A point that names the map's own bound letter, (t ↦ B)(t), is a
        // value of the same map over a letter nothing holds, as `fvmptd3`
        // keeps the point apart from the bound letter.
        let letter = self.rpn(&bound);
        if self
            .rpn(&at)
            .tokens()
            .iter()
            .any(|t| Some(t.as_str()) == letter.alone())
        {
            let Some(fresh) = self.unheld(&[&self.to_term(where_), cur, nxt, &f])
            else {
                return Ok(Route::no(
                    "no letter is left to take the map's value apart",
                ));
            };
            let (was, now) = (t!(letter, "cv"), t!(self.rpn(&fresh), "cv"));
            rule = self.restated(&rule, &was, &now);
            f = own.with_children(vec![fresh.clone(), over.clone(), rule.clone()]);
            bound = fresh;
            renamed = self.class_alpha(&own, &f)?;
            if renamed.is_none() {
                return Ok(Route::no("the map is not renamed apart from the point"));
            }
        }
        let x = self.rpn(&bound);
        let a = self.rpn(&at);
        let b = self.rpn(&rule);
        let d = self.rpn(&over);
        let written_f = self.rpn(&written);
        let tie = self.to_term(&t!(t!(x, "cv", a, "wceq"), t!(b, c, "wceq"), "wi"));
        let instance =
            take!(self.prove_essential(&tie, &Rpn::default(), &Facts::new())?);
        let given = member.filter(|m| *m.said == t!(&a, &d, "wcel"));
        let member = match given {
            Some(m) => m.proof.clone(),
            None => take!(self.domain_membership(&a, &d, &written_f, where_, held)?),
        };
        let a_set = take!(self.settle(
            &self.to_term(&t!(c, "cvv", "wcel")),
            where_,
            held,
            3
        )?);
        let mapped = self.rpn(&f);
        let direct = self.b.ap(
            "fvmptd3",
            &binds! {"ph" => where_, "x" => &x, "A" => &a, "B" => &b, "C" => &c, "D" => &d, "F" => &mapped, "V" => "cvv"},
            &[&pf!(self.b; mapped, "eqid"), &instance, &member, &a_set],
        );
        if written_f == mapped {
            return Ok(Built(direct));
        }
        // A defined name is carried to its map first, and a map of several
        // arguments applied to the ones before is carried to the map of the
        // rest its rule gives there.
        let spelt = self.rpn(&own);
        let mut named = None;
        if written_f != spelt && self.function_read(&written).is_some() {
            let how = How::Applied;
            named = Some(take!(
                self.standard_proof(&written, &how, &own, where_, held)?
            ));
        } else if written_f != spelt {
            named = self.held(held, &t!(written_f, spelt, "wceq"), where_)?;
            if named.is_none() {
                return Ok(Route::no("the equation a define holds is not in hand"));
            }
        }
        if let Some(renamed) = renamed {
            let same_map =
                pf!(self.b; t!(spelt, mapped, "wceq"), where_, renamed, "a1i");
            named = Some(match named {
                None => same_map,
                Some(n) => self.b.ap(
                    "eqtrd",
                    &binds! {"ph" => where_, "A" => &written_f, "B" => &spelt, "C" => &mapped},
                    &[&n, &same_map],
                ),
            });
        }
        let named = named.expect("a proof the name is its map");
        let via = self.b.ap(
            "fveq1d",
            &binds! {"ph" => where_, "A" => &a, "F" => &written_f, "G" => &mapped},
            &[&named],
        );
        Ok(Built(self.b.ap(
            "eqtrd",
            &binds! {"ph" => where_, "A" => t!(a, written_f, "cfv"), "B" => t!(a, mapped, "cfv"), "C" => &c},
            &[&via, &direct],
        )))
    }

    /// Whether a term is a statement rather than a class.
    pub fn is_wff(&self, term: &Term) -> bool {
        let label = match (term.variable(), term.label()) {
            (Some(v), _) => self.float_of(v),
            (None, Some(label)) => label.to_string(),
            (None, None) => return false,
        };
        self.typecode(&label) == "wff"
    }

    /// One proof of the first term against the last, from links each proving
    /// one against the next, joined by `bitrd` or `eqtrd`.
    pub fn chained(&self, where_: &Rpn, links: &[ChainLink]) -> Proof {
        let (first, mut last, mut proof) = (
            links[0].from.clone(),
            links[0].to.clone(),
            links[0].proof.clone(),
        );
        let wff = self.is_wff(&first);
        let start = self.rpn(&first);
        for ChainLink {
            to: now,
            proof: more,
            ..
        } in &links[1..]
        {
            let (mid, end) = (self.rpn(&last), self.rpn(now));
            proof = if wff {
                self.b.ap(
                    "bitrd",
                    &binds! {"ph" => where_, "ps" => &start, "ch" => &mid, "th" => &end},
                    &[&proof, more],
                )
            } else {
                self.b.ap(
                    "eqtrd",
                    &binds! {"ph" => where_, "A" => &start, "B" => &mid, "C" => &end},
                    &[&proof, more],
                )
            };
            last = now.clone();
        }
        proof
    }

    /// Whether the walk can go a level in from these two: the same
    /// constructor, and a lemma in `rules::CONGRUENCE` for the places that
    /// differ; under an existential only its body may.
    pub(super) fn lifts(&self, one: &Term, other: &Term) -> bool {
        if one.variable().is_some()
            || other.variable().is_some()
            || one.label() != other.label()
            || one.children().len() != other.children().len()
        {
            return false;
        }
        let spelt: Vec<Rpn> = one.children().iter().map(|c| self.rpn(c)).collect();
        let theirs: Vec<Rpn> = other.children().iter().map(|c| self.rpn(c)).collect();
        let Some(label) = one.label() else {
            return false;
        };
        if label == "wrex" && spelt[1] != theirs[1] {
            return false;
        }
        // A sum's term, or a product's factor, is carried under its index
        // as `congruence` carries it.
        if (label == "csu" || label == "cprod") && spelt[1] != theirs[1] {
            return spelt[0] == theirs[0] && spelt[2] == theirs[2];
        }
        // An integral's integrand, under its letter between the ends.
        if label == "cdit" && spelt[3] != theirs[3] {
            return spelt[..3] == theirs[..3];
        }
        // A map's rule, under its letter over the domain.
        if label == "cmpt" && spelt[2] != theirs[2] {
            return spelt[..2] == theirs[..2];
        }
        let mut places = spelt.len();
        if rules::WRAPS.contains(&label) && spelt[places - 1] == theirs[places - 1] {
            places -= 1;
        }
        let slots: Vec<usize> =
            (0..places).filter(|&i| spelt[i] != theirs[i]).collect();
        slots.is_empty()
            || rules::congruence(label, &slots).is_some()
            || rules::function_law(label, &slots).is_some()
            || rules::type_law(label).is_some()
    }

    /// `one` carried to `other`, its standard form: where only the parts
    /// rewrite, the walk goes a level in; otherwise the parts are put in
    /// standard form first, the head is rewritten once, and what that gives
    /// is carried on the same way.
    pub(super) fn closed_toward(
        &mut self,
        one: &Term,
        other: &Term,
        where_: &Rpn,
        held: &Facts,
    ) -> Checked<Option<Route<Proof>>> {
        if self.rpn(one) == self.rpn(other) {
            return Ok(None);
        }
        if let Some((how, turned)) = self.pair_first(one) {
            let Built(made) = self.standard_proof(one, &how, &turned, where_, held)?
            else {
                return Ok(Some(Route::no("the pair cannot be turned")));
            };
            let mut links = vec![ChainLink {
                from: one.clone(),
                to: turned.clone(),
                proof: made,
            }];
            if self.rpn(&turned) != self.rpn(other) {
                let rest = self.congruence(
                    &turned,
                    other,
                    where_,
                    held,
                    None,
                    &Leaf::Rows(vec![Row::Toward]),
                )?;
                let Built(rest) = rest else {
                    return Ok(Some(rest));
                };
                links.push(ChainLink {
                    from: turned,
                    to: other.clone(),
                    proof: rest,
                });
            }
            return Ok(Some(Built(self.chained(where_, &links))));
        }
        // A function applied keeps its function.
        let wrapped = one.label().is_some_and(|l| rules::WRAPS.contains(&l));
        let n = one.children().len();
        let kids: Vec<Term> = one
            .children()
            .iter()
            .enumerate()
            .map(|(i, c)| {
                if wrapped && i == n - 1 {
                    c.clone()
                } else {
                    self.standard(c)
                }
            })
            .collect();
        let parts = one.with_children(kids);
        if self.rpn(&parts) == self.rpn(other) && self.lifts(one, &parts) {
            return Ok(None);
        }
        let mut links: Vec<ChainLink> = Vec::new();
        let mut cur = one.clone();
        if self.rpn(&parts) != self.rpn(one) {
            if !self.lifts(one, &parts) {
                return Ok(Some(Route::no("the parts cannot be rewritten in place")));
            }
            let made = self.congruence(
                one,
                &parts,
                where_,
                held,
                None,
                &Leaf::Rows(vec![Row::Toward]),
            )?;
            let Built(made) = made else {
                return Ok(Some(made));
            };
            links.push(ChainLink {
                from: one.clone(),
                to: parts.clone(),
                proof: made,
            });
            cur = parts;
        }
        let Some((how, nxt)) = self.standard_step(&cur) else {
            return Ok(Some(Route::no("no rule rewrites the head")));
        };
        let made = self.standard_proof(&cur, &how, &nxt, where_, held)?;
        let Built(made) = made else {
            return Ok(Some(made));
        };
        links.push(ChainLink {
            from: cur,
            to: nxt.clone(),
            proof: made,
        });
        if self.rpn(&nxt) != self.rpn(other) {
            let made = self.congruence(
                &nxt,
                other,
                where_,
                held,
                None,
                &Leaf::Rows(vec![Row::Toward]),
            )?;
            let Built(made) = made else {
                return Ok(Some(made));
            };
            links.push(ChainLink {
                from: nxt,
                to: other.clone(),
                proof: made,
            });
        }
        Ok(Some(Built(self.chained(where_, &links))))
    }

    /// Two terms with one standard form, at the smallest place they differ:
    /// each carried to its standard form, and the two forms joined by a
    /// renaming where they differ only in the letters they bind.
    /// ( where -> one <-> other ), or `=`, where one of the two is a
    /// definition the other writes out at this place (`Row::WrittenOut`): a
    /// defined name by the equation in hand, a map applied by its rule at
    /// the argument, and the rest carried the same way. None where neither
    /// names a definition here, so the walk goes a level in.
    pub(super) fn closed_written_out(
        &mut self,
        one: &Term,
        other: &Term,
        where_: &Rpn,
        held: &Facts,
    ) -> Checked<Option<Route<Proof>>> {
        if self.rpn(one) == self.rpn(other) {
            return Ok(None);
        }
        if let Some(renamed) = self.closed_renamed(one, other, where_)? {
            return Ok(Some(renamed));
        }
        let row = Row::WrittenOut;
        if let Some((how, body)) = self.written_out_once(one, where_, held)? {
            return Ok(Some(
                self.written_out_from(one, &how, &body, other, &row, where_, held)?,
            ));
        }
        let Some((how, body)) = self.written_out_once(other, where_, held)? else {
            return Ok(None);
        };
        self.written_out_back(one, other, &how, &body, &row, where_, held)
    }

    /// `closed_written_out`'s second way: `other` written out once as
    /// `body`, carried to `one` by `row`, and turned round. ( where -> one
    /// <-> other ), or `=`.
    #[allow(clippy::too_many_arguments)]
    fn written_out_back(
        &mut self,
        one: &Term,
        other: &Term,
        how: &Written,
        body: &Term,
        row: &Row,
        where_: &Rpn,
        held: &Facts,
    ) -> Checked<Option<Route<Proof>>> {
        let back =
            match self.written_out_from(other, how, body, one, row, where_, held)? {
                Built(p) => p,
                declined => return Ok(Some(declined)),
            };
        let (a, b) = (self.rpn(one), self.rpn(other));
        let turn = if self.is_wff(one) { "bicomd" } else { "eqcomd" };
        let binds = match self.is_wff(one) {
            true => binds! {"ph" => where_, "ps" => &b, "ch" => &a},
            false => binds! {"ph" => where_, "A" => &b, "B" => &a},
        };
        Ok(Some(Built(self.b.ap(turn, &binds, &[&back]))))
    }

    /// ( where -> one <-> other ), or `=`, of two the build gave other
    /// setvars for one bound letter, renamed where they bind it. None where
    /// they differ otherwise.
    pub(super) fn closed_renamed(
        &mut self,
        one: &Term,
        other: &Term,
        where_: &Rpn,
    ) -> Checked<Option<Route<Proof>>> {
        let (a, b) = (self.rpn(one), self.rpn(other));
        if a == b || !self.rebound(&a, &b) {
            return Ok(None);
        }
        let wff = self.is_wff(one);
        let renamed = self.rebound_proof(one, other)?.built();
        let join = if wff { "wb" } else { "wceq" };
        Ok(renamed
            .map(|renamed| Built(pf!(self.b; t!(a, b, join), where_, renamed, "a1i"))))
    }

    /// ( where -> one <-> other ), or `=`, where one of the two is the other
    /// as the build spells it (`Row::Plainly`): a defined name as its body,
    /// or a rule of `rules::STANDARD` that asks nothing, at this place.
    /// None where neither is, so the walk goes a level in.
    pub(super) fn closed_plainly(
        &mut self,
        one: &Term,
        other: &Term,
        where_: &Rpn,
        held: &Facts,
    ) -> Checked<Option<Route<Proof>>> {
        if self.rpn(one) == self.rpn(other) {
            return Ok(None);
        }
        let row = Row::Plainly;
        if let Some((how, body)) = self.plainly_once(one, where_, held)? {
            return Ok(Some(
                self.written_out_from(one, &how, &body, other, &row, where_, held)?,
            ));
        }
        let Some((how, body)) = self.plainly_once(other, where_, held)? else {
            return Ok(None);
        };
        self.written_out_back(one, other, &how, &body, &row, where_, held)
    }

    /// How `term` is spelt otherwise by the build at its head, and the
    /// spelling: a defined name as its body, or a rule of `rules::STANDARD`,
    /// one that asks nothing or one whose asks the record gives
    /// (`asking_rule`). None for anything else, a map applied among it.
    fn plainly_once(
        &mut self,
        term: &Term,
        where_: &Rpn,
        held: &Facts,
    ) -> Checked<Option<(Written, Term)>> {
        if let Some(body) = self.named_body(term, &self.binding.clone()) {
            return Ok(Some((Written::By(How::Defined), body)));
        }
        if let Some((how, body)) = self.plain_rule(term) {
            return Ok(Some((Written::By(how), body)));
        }
        Ok(self
            .asking_rule(term, where_, held)?
            .map(|(body, proof)| (Written::Proved(proof), body)))
    }

    /// ( where -> one = other ) where one of the two is a map applied whose
    /// rule at the argument, read once or again at the same place
    /// (`reading_toward`), is the other at its head, and the rest is walked
    /// the same way (`Row::ReadOut`): a map `maps` lets that side read, its
    /// argument in its domain as the record says. None where the two are
    /// one map applied, or neither reads as the other at its head by a map
    /// its side may read, so the walk goes a level in.
    pub(super) fn closed_read_out(
        &mut self,
        one: &Term,
        other: &Term,
        maps: &MapsRead,
        where_: &Rpn,
        held: &Facts,
    ) -> Checked<Option<Route<Proof>>> {
        if self.rpn(one) == self.rpn(other) || self.heads_alike(one, other) {
            return Ok(None);
        }
        let bare = maps.met_by.iter().any(|row| matches!(row, Row::Identity));
        if let Some(reads) = self.reading_toward(one, other, &maps.given, bare) {
            return Ok(Some(
                self.read_and_walked(one, &reads, other, maps, where_, held)?,
            ));
        }
        let Some(reads) = self.reading_toward(other, one, &maps.want, bare) else {
            // Neither reads to the other. Two maps over sets apart, each
            // applied, are no one map with its parts to walk: the first is
            // read, and the walk of its rule to the other reads that.
            let Some(read) = self.reading_of_two(one, other, maps) else {
                return Ok(None);
            };
            return Ok(Some(self.read_and_walked(
                one,
                &[read],
                other,
                maps,
                where_,
                held,
            )?));
        };
        let turned = maps.turned();
        let back =
            match self.read_and_walked(other, &reads, one, &turned, where_, held)? {
                Built(p) => p,
                declined => return Ok(Some(declined)),
            };
        let (a, b) = (self.rpn(one), self.rpn(other));
        Ok(Some(Built(self.b.ap(
            "eqcomd",
            &binds! {"ph" => where_, "A" => &b, "B" => &a},
            &[&back],
        ))))
    }

    /// `one` read once at its argument, where it and `other` each apply a
    /// map their side may read and the two maps are over sets apart: r on ℕ₀
    /// and n ∈ ℕ ↦ e, each at n. None otherwise.
    fn reading_of_two(
        &mut self,
        one: &Term,
        other: &Term,
        maps: &MapsRead,
    ) -> Option<MapRead> {
        let (ours, theirs) = (self.applied_map(one)?, self.applied_map(other)?);
        let over = |map: &Term| match (map.label(), map.children()) {
            (Some("cmpt"), [_, set, _]) => Some(set.clone()),
            _ => None,
        };
        let (our_set, their_set) = (over(&ours)?, over(&theirs)?);
        if self.rpn(&our_set) == self.rpn(&their_set) {
            return None;
        }
        self.read_once(other, &maps.want)?;
        self.read_once(one, &maps.given)
    }

    /// Whether two terms have one head: one constructor, and where it wraps
    /// an operation or a function (`rules::WRAPS`), the same one. Two such
    /// differ inside, where the walk goes.
    fn heads_alike(&self, one: &Term, other: &Term) -> bool {
        let Some(label) = one.label() else {
            return false;
        };
        if other.label() != Some(label)
            || one.children().len() != other.children().len()
        {
            return false;
        }
        if !rules::WRAPS.contains(&label) {
            return true;
        }
        let last = one.children().len() - 1;
        self.rpn(&one.children()[last]) == self.rpn(&other.children()[last])
    }

    /// Each map applied `term` reads as in turn, its rule at the argument
    /// with the build's names written out, until it has `other`'s head
    /// (`heads_alike`) or is `other` but for the letters the two bind, or,
    /// where `bare`, for the identity elements the record drops: the
    /// map applied that each reading reads, and what it reads as. None where
    /// no reading at this place reaches `other`'s head, or a map it would
    /// read is not among `only`.
    fn reading_toward(
        &mut self,
        term: &Term,
        other: &Term,
        only: &[Rpn],
        bare: bool,
    ) -> Option<Vec<MapRead>> {
        let want = self.rpn(other);
        let want_bare = bare.then(|| self.rpn(&self.without_identities(other)));
        let mut reads = Vec::new();
        let mut at = term.clone();
        // A define's rule names other defines, each read again where the
        // checker read it out at the same place: q(j) as F(2j − 1) and that
        // as F's rule. Each reading is a define the page names, so their
        // number is bounded by the defines in scope.
        for _ in 0..=self.definitions.len() {
            let read = self.read_once(&at, only)?;
            let spelt = read.spelt.clone();
            reads.push(read);
            let spelt_rpn = self.rpn(&spelt);
            if spelt_rpn == want
                || self.rebound(&spelt_rpn, &want)
                || self.heads_alike(&spelt, other)
                || want_bare
                    .as_ref()
                    .is_some_and(|w| *w == self.rpn(&self.without_identities(&spelt)))
            {
                return Some(reads);
            }
            at = spelt;
        }
        None
    }

    /// The map `term` applies read at its argument, once; None where it
    /// applies none, or one not among `only`.
    fn read_once(&mut self, term: &Term, only: &[Rpn]) -> Option<MapRead> {
        let map = self
            .map_of_several_applied(term)
            .or_else(|| self.applied_map(term))
            .or_else(|| self.map_at_first_two(term))?;
        if !only.contains(&self.rpn(&map)) {
            return None;
        }
        let body = self.applied_body(term)?;
        let spelt = self.names_out(&body);
        let spelt = self.plainly_written(&spelt);
        Some(MapRead {
            applied: term.clone(),
            body,
            spelt,
        })
    }

    /// ( where -> term = other ) by each reading in turn (`read_chain`),
    /// and the last reading's spelling walked to `other` with defines read
    /// out where they still differ, letters renamed, and holes in no order
    /// put in order.
    fn read_and_walked(
        &mut self,
        term: &Term,
        reads: &[MapRead],
        other: &Term,
        maps: &MapsRead,
        where_: &Rpn,
        held: &Facts,
    ) -> Checked<Route<Proof>> {
        let Some(last) = reads.last().map(|r| r.spelt.clone()) else {
            return Ok(Route::no("nothing was read"));
        };
        let read = take!(self.read_chain(term, reads, where_, held)?);
        if self.rpn(&last) == self.rpn(other) {
            return Ok(Built(read));
        }
        let rest = take!(self.congruence(
            &last,
            other,
            where_,
            held,
            None,
            &Leaf::Rows(rows_met(maps)),
        )?);
        Ok(Built(self.chained(
            where_,
            &[
                ChainLink {
                    from: term.clone(),
                    to: last.clone(),
                    proof: read,
                },
                ChainLink {
                    from: last,
                    to: other.clone(),
                    proof: rest,
                },
            ],
        )))
    }

    /// ( where -> term = the last reading's spelling ) by each reading in
    /// turn: the map applied as its rule at the argument (`How::Applied`),
    /// and that as the build spells it (`Row::Plainly`).
    fn read_chain(
        &mut self,
        term: &Term,
        reads: &[MapRead],
        where_: &Rpn,
        held: &Facts,
    ) -> Checked<Route<Proof>> {
        let mut links = Vec::new();
        for read in reads {
            let proof = take!(self.standard_proof(
                &read.applied,
                &How::Applied,
                &read.body,
                where_,
                held
            )?);
            links.push(ChainLink {
                from: read.applied.clone(),
                to: read.body.clone(),
                proof,
            });
            if self.rpn(&read.body) != self.rpn(&read.spelt) {
                let proof = take!(self.congruence(
                    &read.body,
                    &read.spelt,
                    where_,
                    held,
                    None,
                    &Leaf::Rows(vec![Row::Plainly]),
                )?);
                links.push(ChainLink {
                    from: read.body.clone(),
                    to: read.spelt.clone(),
                    proof,
                });
            }
        }
        debug_assert!(links
            .first()
            .is_some_and(|l| self.rpn(&l.from) == self.rpn(term)));
        Ok(Built(match links.as_slice() {
            [one] => one.proof.clone(),
            _ => self.chained(where_, &links),
        }))
    }

    /// ( scope -> given <-> want ), or `=`, of two that are one claim but
    /// for how the build spells them and the setvars it gave their bound
    /// letters: each with its defined names written out and its plain rules
    /// made (`Row::Plainly`), and the two one up to a renaming of their
    /// bound letters and the order of holes a notation puts in no order. No
    /// define is read at an argument: that is the checker's to do, where it
    /// records it (`written_out_read`).
    pub(in crate::metamath) fn written_out_alike(
        &mut self,
        given: &Term,
        want: &Term,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        self.written_out_across(given, want, Reads::Written, scope, facts)
    }

    /// `written_out_alike`, with each define `reads` names read at its
    /// argument in the term it names, where the two still differ
    /// (`Row::ReadOut`).
    pub(in crate::metamath) fn written_out_read(
        &mut self,
        given: &Term,
        want: &Term,
        reads: Reads,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        self.written_out_across(given, want, reads, scope, facts)
    }

    /// `written_out_alike`, with a define read at its argument where
    /// `reads` says the checker read one out.
    fn written_out_across(
        &mut self,
        given: &Term,
        want: &Term,
        reads: Reads,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let given_read = self.names_out(given);
        let given_read = self.plainly_written(&given_read);
        let want_read = self.names_out(want);
        let want_read = self.plainly_written(&want_read);
        // A body's letters are bound in what is compared, as `same_by`
        // reads them.
        let mut letters = self.letters_bound(&given_read);
        letters.extend(self.letters_bound(&want_read));
        let kept = mem::replace(&mut self.binding, letters);
        let ends = Ends {
            given,
            given_read: &given_read,
            want,
            want_read: &want_read,
        };
        let links = self.written_out_links(&ends, reads, scope, facts);
        self.binding = kept;
        let links = take!(links?);
        Ok(Built(match links.as_slice() {
            [] => {
                let (a, wff) = (self.rpn(given), self.is_wff(given));
                match wff {
                    true => {
                        self.b.ap("biidd", &binds! {"ph" => scope, "ps" => &a}, &[])
                    }
                    false => {
                        self.b.ap("eqidd", &binds! {"ph" => scope, "A" => &a}, &[])
                    }
                }
            }
            [one] => one.proof.clone(),
            _ => self.chained(scope, &links),
        }))
    }

    /// ( scope -> given <-> want ) for two formulas the checker met as
    /// `met` says, with no identity element dropped and no notation's holes
    /// exchanged: the equation turned where it stands where they met turned
    /// (`Row::Turned`), and the rest, bound letters renamed and definitions
    /// written out, one claim but for the build's writing of it
    /// (`written_out_alike`), or with the defines read out where `met`
    /// reads them, `given` in the tree `said_in` (`Reads::Met`).
    pub(in crate::metamath) fn met_equivalence(
        &mut self,
        given: &Term,
        want: &Term,
        met: &Meeting,
        said_in: Tree,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let reads = Reads::Met { met, said_in };
        let by_met = met.reads_out() || met.crosses_other_form();
        if !met.turned {
            return match by_met {
                false => self.written_out_alike(given, want, scope, facts),
                true => self.written_out_read(given, want, reads, scope, facts),
            };
        }
        // Each equation turned where the record places it (`Meeting::turns`).
        let Some(turned) = self.turned_at_places(given, &met.turns) else {
            return Ok(Route::no(
                "met turned at a place the build does not follow down to an equation",
            ));
        };
        let first = take!(self.congruence(
            given,
            &turned,
            scope,
            facts,
            None,
            &Leaf::Rows(vec![Row::Turned]),
        )?);
        if self.rpn(&turned) == self.rpn(want) {
            return Ok(Built(first));
        }
        let rest = take!(match by_met {
            false => self.written_out_alike(&turned, want, scope, facts)?,
            true => self.written_out_read(&turned, want, reads, scope, facts)?,
        });
        Ok(Built(self.chained(
            scope,
            &[
                ChainLink {
                    from: given.clone(),
                    to: turned.clone(),
                    proof: first,
                },
                ChainLink {
                    from: turned,
                    to: want.clone(),
                    proof: rest,
                },
            ],
        )))
    }

    /// ( scope -> at ∈ system ) by the one membership rule over the letters
    /// the record says are in their systems at the step
    /// (`CheckedTheorem::introduced`, `membership::shown`), proved by its
    /// derivation (`derived_membership_as`), as Lean asks the rule of a
    /// term only its own target writes. None where the rule does not put
    /// the term there.
    pub(in crate::metamath) fn member_by_rule(
        &mut self,
        at: &Rpn,
        system: System,
        scope: &Rpn,
        held: &Facts,
    ) -> Checked<Option<Proof>> {
        let Some(node) = self.page_node(&self.to_term(at))? else {
            return Ok(None);
        };
        let letters = self
            .step_now
            .and_then(|i| self.checked.introduced.get(i))
            .cloned()
            .unwrap_or_default();
        // The function types in scope at the step, which put a value in
        // its codomain, t(a) of `t : X → ℤ` (`CheckedTheorem::typed`).
        let typed = self
            .step_now
            .and_then(|i| self.checked.typed.get(i))
            .cloned()
            .unwrap_or_default();
        // What the lines the step cites say, as the page writes them, which
        // the rule reads beside the letters as the checker's reading of a
        // reason does (`Known::lines_say`).
        let refs: Vec<String> = self
            .step_now
            .and_then(|i| self.thm.steps.get(i))
            .map(|s| s.just.refs.clone())
            .unwrap_or_default();
        let mut said: Vec<Node> = refs
            .iter()
            .flat_map(|r| self.line_sentences(r, &self.lines))
            .collect();
        // And the step's own requires lines, `|H| ∈ ℕ₀`.
        let requires = self
            .step_now
            .and_then(|i| self.thm.steps.get(i))
            .map(|s| s.requires.clone())
            .unwrap_or_default();
        for r in &requires {
            let claim = self.claim_of(&r.fact)?;
            if let Some(node) = self.page_node(&self.to_term(&claim))? {
                said.push(node);
            }
        }
        let library = self.item_library();
        let given = membership::Facts {
            facts: &said,
            letters,
            ranged: IndexMap::new(),
            typed: &typed,
            in_sums: &typed,
            shapes: &self.checked.shapes,
            targets: &library.targets,
            ctx: &library.ctx,
        };
        let Some(shown) = membership::shown(&node, system, &given) else {
            return Ok(None);
        };
        // One rule at a time: a derivation that carries a line across asks
        // nothing of the rule again, whatever term that line writes.
        if !self.ruling.is_empty() {
            return Ok(None);
        }
        self.ruling.insert(at.clone());
        // What the step names, its requires lines among it, which the rule
        // read beside the letters.
        let named = match self.step_now.and_then(|i| self.thm.steps.get(i)).cloned() {
            Some(step) => {
                let supplied = self.supplied(Some(&step), scope, held);
                match supplied {
                    Ok(supplied) => self
                        .with_cited(Some(&step), scope, &supplied, None)
                        .map(|cited| held.with(&cited)),
                    Err(e) => Err(e),
                }
            }
            None => Ok(held.clone()),
        };
        let out = match named {
            Ok(named) => {
                self.derived_membership_as(None, at, system, &shown, scope, &named)
            }
            Err(e) => Err(e),
        };
        self.ruling.shift_remove(at);
        out
    }

    /// The first rule of `rules::STANDARD` that asks something first and
    /// fits `term` at its head, with what it rewrites the term to and
    /// ( where -> term <-> body ), or `=`, each thing it asks proved from
    /// the record (`asked_from_record`); None where no such rule fits, or what
    /// one asks the record does not give.
    pub(in crate::metamath) fn asking_rule(
        &mut self,
        term: &Term,
        where_: &Rpn,
        held: &Facts,
    ) -> Checked<Option<(Term, Proof)>> {
        let rules: Vec<Rewrite> = self.rewrites(true).iter().cloned().collect();
        self.asking_rule_of(&rules, term, where_, held)
    }

    /// `asking_rule` among `rules`.
    fn asking_rule_of(
        &mut self,
        rules: &[Rewrite],
        term: &Term,
        where_: &Rpn,
        held: &Facts,
    ) -> Checked<Option<(Term, Proof)>> {
        for rule in rules {
            let Some(mut bound) = fit(&rule.given, term, &Binding::new(), &rule.names)
            else {
                continue;
            };
            if !rule.gives.names().iter().all(|n| bound.contains_key(n)) {
                continue;
            }
            // A class the rule asks a term to be a member of and fixes no
            // further, `elpwg`'s V, is the universal class.
            for v in rule.names.iter() {
                if !bound.contains_key(v) && !self.is_setvar(&self.float_of(v)) {
                    bound.insert(*v, self.to_term(&t!("cvv")));
                }
            }
            let mut asks = Vec::new();
            let mut body = self.statement(&rule.label);
            while body.label() == Some("wi") {
                asks.push(body.children()[0].substitute(&bound));
                body = body.children()[1].clone();
            }
            let mut binds = Binds::new();
            for (v, t) in &bound {
                binds.insert(v.to_string(), self.rpn(t));
            }
            let mut proof = self.b.ap(&rule.label, &binds, &[]);
            let mut rest = self.statement(&rule.label).substitute(&bound);
            let mut first = true;
            let mut reached = true;
            for ask in &asks {
                let Some(shown) = self.asked_from_record(ask, where_, held)? else {
                    reached = false;
                    break;
                };
                let then = rest.children()[1].clone();
                let (a, t) = (self.rpn(ask), self.rpn(&then));
                proof = match first {
                    true => pf!(self.b; where_, a, t, shown, proof, "syl"),
                    false => pf!(self.b; where_, a, t, shown, proof, "mpd"),
                };
                first = false;
                rest = then;
            }
            if reached && !asks.is_empty() {
                let body = rule.gives.substitute(&bound);
                // A rule whose standard side is its left proves the body
                // first: turned round to say the term first.
                let (Some(join), [first_side, _]) = (rest.label(), rest.children())
                else {
                    continue;
                };
                if self.rpn(first_side) == self.rpn(term) {
                    return Ok(Some((body, proof)));
                }
                let (t, s) = (self.rpn(term), self.rpn(&body));
                let turned = match join {
                    "wb" => pf!(self.b; where_, s, t, proof, "bicomd"),
                    _ => pf!(self.b; where_, s, t, proof, "eqcomd"),
                };
                return Ok(Some((body, turned)));
            }
        }
        Ok(None)
    }

    /// ( where -> fact ) for what a rule of `rules::STANDARD` asks, from the
    /// record: a term's membership of a number system by the one membership
    /// rule over the record's letters (`member_by_rule`), or of the set a
    /// class a held fact puts it in is built from (`member_by_class_built`),
    /// a matrix's of a set of matrices by the matrix engine
    /// (`matrix_member`), a set variable's being a set by `vex`; a part of
    /// one of set.mm's classes, by the theorem `rules::CLASS_PARTS` names;
    /// a `≠` held where the term stands; or the type of the map a Σ of
    /// matrices sums (`map_into_matrices`). None for anything else.
    fn asked_from_record(
        &mut self,
        fact: &Term,
        where_: &Rpn,
        held: &Facts,
    ) -> Checked<Option<Proof>> {
        if let (Some("wss"), [part, whole]) = (fact.label(), fact.children()) {
            let (p, w) = (self.rpn(part), self.rpn(whole));
            let named = rules::CLASS_PARTS
                .iter()
                .find(|(a, b, _)| p.alone() == Some(*a) && w.alone() == Some(*b));
            return Ok(named.map(|(_, _, lemma)| {
                let law = self.b.ap(lemma, &Binds::new(), &[]);
                pf!(self.b; t!(p, w, "wss"), where_, law, "a1i")
            }));
        }
        // A condition the record holds of a term, det(A) ≠ 0 of an
        // inverse, is in hand where the term is written.
        if fact.label() == Some("wne") {
            return self.held(held, &self.rpn(fact), where_);
        }
        if let (Some("wf"), [domain, codomain, map]) = (fact.label(), fact.children()) {
            return self.map_into_matrices(domain, codomain, map, where_);
        }
        let (Some("wcel"), [member, set]) = (fact.label(), fact.children()) else {
            return Ok(None);
        };
        let (member, set) = (self.rpn(member), self.rpn(set));
        if let Some(system) = set.alone().and_then(System::of_label) {
            if let Some(p) = self.member_by_rule(&member, system, where_, held)? {
                return Ok(Some(p));
            }
        }
        if let Some(p) = self.member_by_class_built(&member, &set, where_, held)? {
            return Ok(Some(p));
        }
        if self.to_term(&set).label() == Some("co")
            && self.to_term(&set).children().last().and_then(Term::label)
                == Some("cmap")
        {
            if let Built(p) = self.matrix_member(&member, &set, where_, held)? {
                return Ok(Some(p));
            }
            // A vector the engine does not take: by the `let` line putting
            // its letter in the set, x ∈ ( RR ^m ( 1 ... n ) ).
            let letter = self
                .names
                .iter()
                .find(|(_, r)| **r == member)
                .map(|(k, _)| k.clone());
            if let Some(letter) = letter {
                if let Some(p) =
                    self.introduced_held(&member, &letter, &set, where_, held)?
                {
                    return Ok(Some(p));
                }
            }
        }
        let setvar = member
            .tokens()
            .first()
            .filter(|_| member.tokens().len() == 2 && member.tokens()[1] == "cv")
            .filter(|x| self.is_setvar(&self.float_of(x)))
            .cloned();
        match (set.alone(), setvar) {
            (Some("cvv"), Some(x)) => {
                let law = self.b.ap("vex", &binds! {"x" => &t!(x.as_str())}, &[]);
                Ok(Some(
                    pf!(self.b; t!(member, set, "wcel"), where_, law, "a1i"),
                ))
            }
            _ => Ok(None),
        }
    }

    /// ( where -> ( x e. domain |-> term ) : domain --> codomain ) for the
    /// terms of a Σ of matrices, `codomain` a set of matrices: each term
    /// held in it by the matrix engine under x ∈ domain (`fmpttd`). None for
    /// any other map, and for a letter the scope already binds.
    fn map_into_matrices(
        &mut self,
        domain: &Term,
        codomain: &Term,
        map: &Term,
        where_: &Rpn,
    ) -> Checked<Option<Proof>> {
        let (Some("cmpt"), [x, over, term]) = (map.label(), map.children()) else {
            return Ok(None);
        };
        let (x, over, term) = (self.rpn(x), self.rpn(over), self.rpn(term));
        if over != self.rpn(domain) {
            return Ok(None);
        }
        // `fmpttd` keeps the map's letter apart from the scope: a letter the
        // scope holds, a theorem's own m beside a sum's index m, is moved to
        // one nothing holds, and the map carried back by the renaming.
        if x.alone().is_some_and(|l| where_.has(l)) {
            return self.map_moved_into_matrices(domain, codomain, map, where_);
        }
        let codomain = self.rpn(codomain);
        let inner = t!(where_, t!(t!(&x, "cv"), &over, "wcel"), "wa");
        let facts = self.scope_facts(&inner);
        let Built(each) = self.matrix_member(&term, &codomain, &inner, &facts)? else {
            return Ok(None);
        };
        Ok(Some(self.b.ap(
            "fmpttd",
            &binds! {"ph" => where_, "x" => &x, "A" => &over, "B" => &term, "C" => &codomain},
            &[&each],
        )))
    }

    /// `map_into_matrices` for a map whose letter the scope holds: the type
    /// of the map with its letter moved to one nothing holds, carried to
    /// `map` by the renaming (`feq1i`). None where no letter is left or the
    /// moved map's type is not proved.
    fn map_moved_into_matrices(
        &mut self,
        domain: &Term,
        codomain: &Term,
        map: &Term,
        where_: &Rpn,
    ) -> Checked<Option<Proof>> {
        let Some(fresh) = self.unheld(&[&self.to_term(where_), map, codomain]) else {
            return Ok(None);
        };
        let Some(moved) = tables::moved_letter(map, 0, &fresh) else {
            return Ok(None);
        };
        let Some(typed) = self.map_into_matrices(domain, codomain, &moved, where_)?
        else {
            return Ok(None);
        };
        let Some(renamed) = self.class_alpha(map, &moved)? else {
            return Ok(None);
        };
        let (a, b) = (self.rpn(domain), self.rpn(codomain));
        let (f, g) = (self.rpn(map), self.rpn(&moved));
        let alike = self.b.ap(
            "feq1i",
            &binds! {"F" => &f, "G" => &g, "A" => &a, "B" => &b},
            &[&renamed],
        );
        Ok(Some(self.b.ap(
            "sylibr",
            &binds! {"ph" => where_, "ps" => t!(&a, &b, &g, "wf"), "ch" => t!(&a, &b, &f, "wf")},
            &[&typed, &alike],
        )))
    }

    /// ( where -> member ∈ set ) where a fact `held` puts `member` in a
    /// class built from `set`, `{u ∈ set | φ}`, by `elrabi`: a point a
    /// "for all P ∈ line CD" binds is in ℂ, as line CD is the points of ℂ
    /// collinear with C and D. None where nothing held does.
    fn member_by_class_built(
        &mut self,
        member: &Rpn,
        set: &Rpn,
        where_: &Rpn,
        held: &Facts,
    ) -> Checked<Option<Proof>> {
        for said in held.keys() {
            let node = self.to_term(&said);
            let (Some("wcel"), [m, class]) = (node.label(), node.children()) else {
                continue;
            };
            let (Some("crab"), [ph, x, over]) = (class.label(), class.children())
            else {
                continue;
            };
            if self.rpn(m) != *member || self.rpn(over) != *set {
                continue;
            }
            let Some(shown) = self.held(held, &said, where_)? else {
                continue;
            };
            let binds = binds! {
                "A" => member,
                "x" => &self.rpn(x),
                "V" => set,
                "ph" => &self.rpn(ph),
            };
            let law = self.b.ap("elrabi", &binds, &[]);
            let fact = t!(member, set, "wcel");
            return Ok(Some(pf!(self.b; where_, said, fact, shown, law, "syl")));
        }
        Ok(None)
    }

    /// ( where -> at ∈ ℂ ) for a part a product's factors are swapped over:
    /// by the one membership rule over the record (`member_by_rule`), or,
    /// a letter a "there is" or a "for all" binds there, the binder's own
    /// fact the walk holds under it (`n ∈ ℤ` of `∃ n ∈ ℤ`), carried up to
    /// ℂ. None where neither gives it.
    fn complex_part(
        &mut self,
        at: &Rpn,
        where_: &Rpn,
        held: &Facts,
    ) -> Checked<Option<Proof>> {
        if let Some(p) = self.member_by_rule(at, System::C, where_, held)? {
            return Ok(Some(p));
        }
        for system in [
            System::N,
            System::N0,
            System::Z,
            System::Q,
            System::R,
            System::C,
        ] {
            let fact = t!(at, system.label(), "wcel");
            if let Some(p) = self.held(held, &fact, where_)? {
                if system == System::C {
                    return Ok(Some(p));
                }
                let carried =
                    self.carried_within(at, system.label(), &t!("cc"), p, where_)?;
                return Ok(carried.built());
            }
        }
        Ok(None)
    }

    /// ( where -> one <-> other ), or `=`, where the two are one sum or
    /// product with its two parts in the other order (`rules::SYMMETRIC`),
    /// by `addcomd` or `mulcomd`, each part a complex number by the one
    /// membership rule (`member_by_rule`); None otherwise. An equation's
    /// sides are put in order where a side is written out (`plain_rule`).
    pub(super) fn closed_commuted(
        &mut self,
        one: &Term,
        other: &Term,
        where_: &Rpn,
        held: &Facts,
    ) -> Checked<Option<Route<Proof>>> {
        // ( A F B ) is written `A B F co`, the operation last.
        let (Some("co"), [a, b, op]) = (one.label(), one.children()) else {
            return Ok(None);
        };
        let lemma = match self.rpn(op).alone() {
            Some("caddc") => "addcomd",
            Some("cmul") => "mulcomd",
            _ => return Ok(None),
        };
        let (a, b, op) = (self.rpn(a), self.rpn(b), self.rpn(op));
        if self.rpn(other) != t!(b, a, op, "co") {
            return Ok(None);
        }
        let (Some(in_a), Some(in_b)) = (
            self.complex_part(&a, where_, held)?,
            self.complex_part(&b, where_, held)?,
        ) else {
            return Ok(Some(Route::no("a part is no complex number by the rule")));
        };
        Ok(Some(Built(self.b.ap(
            lemma,
            &binds! {"ph" => where_, "A" => &a, "B" => &b},
            &[&in_a, &in_b],
        ))))
    }

    /// ( where -> one <-> other ) where `other` is the equation `one` turned
    /// round (`Row::Turned`), by `eqcom`; None otherwise, so the walk goes a
    /// level in.
    pub(super) fn closed_turned(
        &mut self,
        one: &Term,
        other: &Term,
        where_: &Rpn,
    ) -> Option<Route<Proof>> {
        let (Some("wceq"), [l, r]) = (one.label(), one.children()) else {
            return None;
        };
        let (a, b, l, r) = (self.rpn(one), self.rpn(other), self.rpn(l), self.rpn(r));
        if t!(r, l, "wceq") != b {
            return None;
        }
        let law = self.b.ap("eqcom", &binds! {"A" => &l, "B" => &r}, &[]);
        Some(Built(pf!(self.b; t!(a, b, "wb"), where_, law, "a1i")))
    }

    /// `term` with the equation it says turned round where it stands:
    /// itself, or the body of a "for all", a "there is" or an implication's
    /// consequent, as far in as those go. None where no equation stands
    /// there.
    /// `term` with the equation at each of `places` turned round, the places
    /// a meeting records in the page's tree (`Meeting::turns`), followed
    /// down `term` by the child each step of the page names (`turned_at`).
    /// None where there are no places, or one is not followed down to an
    /// equation.
    pub(in crate::metamath) fn turned_at_places(
        &self,
        term: &Term,
        places: &[Vec<usize>],
    ) -> Option<Term> {
        if places.is_empty() {
            return None;
        }
        let mut out = term.clone();
        for place in places {
            out = turned_at(&out, place)?;
        }
        Some(out)
    }

    /// The equation at the head of a set.mm lemma's statement turned round,
    /// under its "for all"s, "there is"s and the "then" of an "if": a lemma
    /// whose record reads it turned (`metamath-reads`).
    pub(in crate::metamath) fn turned_inside(&self, term: &Term) -> Option<Term> {
        let kids = term.children();
        match (term.label(), kids) {
            (Some("wceq"), [l, r]) => {
                Some(term.with_children(vec![r.clone(), l.clone()]))
            }
            (Some("wral" | "wrex" | "wal" | "wex"), [body, ..]) => {
                let mut kids = kids.to_vec();
                kids[0] = self.turned_inside(body)?;
                Some(term.with_children(kids))
            }
            (Some("wi"), [ante, then]) => {
                Some(term.with_children(vec![ante.clone(), self.turned_inside(then)?]))
            }
            _ => None,
        }
    }

    /// `term` with each rule of `rules::STANDARD` that asks nothing applied
    /// wherever it fits, as far as they go: the one spelling of what set.mm
    /// writes two ways, `A ≠ B` as `¬ A = B`, a three-way "or" as two.
    fn plainly_written(&mut self, term: &Term) -> Term {
        if term.variable().is_some() {
            return term.clone();
        }
        let kids: Vec<Term> = term
            .children()
            .iter()
            .map(|c| self.plainly_written(c))
            .collect();
        let term = term.with_children(kids);
        match self.plain_rule(&term) {
            Some((_, rewritten)) => self.plainly_written(&rewritten),
            None => term,
        }
    }

    /// The first rule of `rules::STANDARD` that asks nothing and fits
    /// `term` at its head, with what it rewrites the term to.
    pub(super) fn plain_rule(&mut self, term: &Term) -> Option<(How, Term)> {
        for rule in self.rewrites(false).iter() {
            if let Some(bound) = fit(&rule.given, term, &Binding::new(), &rule.names) {
                if rule.gives.names().iter().all(|n| bound.contains_key(n)) {
                    return Some((
                        How::Rule(rule.label.clone()),
                        rule.gives.substitute(&bound),
                    ));
                }
            }
        }
        None
    }

    /// Each map `term` writes as a map, of one argument or two, into `out`:
    /// not one a defined name stands for, which only the build's writing of
    /// the name spells.
    fn maps_written(&self, term: &Term, out: &mut Vec<Rpn>) {
        if matches!(term.label(), Some("cmpt" | "cmpo")) {
            let map = self.rpn(term);
            if !out.contains(&map) {
                out.push(map);
            }
        }
        for kid in term.children() {
            self.maps_written(kid, out);
        }
    }

    /// The maps each of `given` and `want` may read at their rule, as
    /// `reads` says the record has the two read (`Row::ReadOut`).
    fn maps_readable(&mut self, reads: Reads, given: &Term, want: &Term) -> MapsRead {
        // Each map the two write, as the walk compares it: with the defined
        // names in it written out and its plain rules made.
        let mut page = Vec::new();
        for term in [given, want] {
            self.maps_written(term, &mut page);
        }
        let mut written = Vec::new();
        for map in page {
            let spelt = self.names_out(&self.to_term(&map));
            let spelt = self.plainly_written(&spelt);
            let spelt = self.rpn(&spelt);
            if !written.contains(&spelt) {
                written.push(spelt);
            }
        }
        let mut out = MapsRead::default();
        match reads {
            Reads::Written => {
                out.given = written.clone();
                out.want = written;
            }
            Reads::Met { met, said_in } => {
                if met.drops_identity() {
                    out.met_by.push(Row::Identity);
                }
                if met.crosses_other_form() {
                    out.met_by.push(Row::OtherForm);
                }
                for read_out in met.read_outs() {
                    let maps = self.maps_of_name(&read_out.unfold.name);
                    // The other tree may have the define written out
                    // already, as the statement has
                    // (`CheckedTheorem::ends_written_out`). The record then
                    // reads nothing out there, and the build writes the
                    // define's map applied, perhaps with another letter bound, which
                    // is read as well.
                    let other: Vec<Rpn> = written
                        .iter()
                        .filter(|w| maps.iter().any(|m| self.same_map(w, m)))
                        .cloned()
                        .collect();
                    match read_out.tree == said_in {
                        true => {
                            out.want.extend(other);
                            out.given.extend(maps);
                        }
                        false => {
                            out.given.extend(other);
                            out.want.extend(maps);
                        }
                    }
                }
                if met.respells() || met.reads_out_map() {
                    out.given.extend(written.iter().cloned());
                    out.want.extend(written);
                }
            }
            Reads::Cited { labels } => {
                out.given = written.clone();
                out.want = written;
                let vars: Vec<String> = self
                    .defined_by
                    .iter()
                    .filter(|(_, by)| labels.contains(by))
                    .map(|(var, _)| var.clone())
                    .collect();
                for var in vars {
                    let maps = self.maps_of_setvar(&var);
                    out.given.extend(maps.iter().cloned());
                    out.want.extend(maps);
                }
            }
            Reads::Statement => {
                let names: Vec<String> =
                    self.checked.statement_definitions.keys().cloned().collect();
                for name in names {
                    let maps = self.maps_of_name(&name);
                    out.want.extend(maps);
                }
            }
            Reads::Reason { side } => {
                out.given = written.clone();
                out.want = written;
                let mut maps = Vec::new();
                for var in self.recorded_defines() {
                    maps.extend(self.maps_of_setvar(&var));
                }
                match side {
                    Tree::First => out.given.extend(maps),
                    Tree::Second => out.want.extend(maps),
                }
            }
        }
        out
    }

    /// Whether two maps are one, but for the letter each binds.
    fn same_map(&self, one: &Rpn, other: &Rpn) -> bool {
        one == other || self.rebound(one, other)
    }

    /// The maps the defined name `name` reads as, as the build spells it
    /// once its names are written out (`maps_of_setvar`); none for a name
    /// the theorem's defines do not give.
    fn maps_of_name(&mut self, name: &str) -> Vec<Rpn> {
        let var = self
            .names
            .get(name)
            .and_then(|n| self.setvar_named(&self.to_term(n)));
        match var {
            Some(var) => self.maps_of_setvar(&var),
            None => Vec::new(),
        }
    }

    /// What `function` applies, as `domains_read` names it: the define of a
    /// function or a recursion whose name it is, or whose map it is as the
    /// build spells the name written out (`maps_of_setvar`); otherwise a
    /// map, the page's own or one a define's name stands for, which the
    /// checker reads as that map (`maps_asked`). A function of several
    /// arguments applied to the ones before, ( a V b ) of V(a, b, c),
    /// applies what V applies, as the record places each argument of V.
    pub(in crate::metamath) fn applies_of(&mut self, function: &Rpn) -> Applies {
        let term = self.to_term(function);
        if let Some(head) = self.head_of_several(&term) {
            return self.applies_of(&self.rpn(&head));
        }
        let functions: Vec<String> = proof::in_scope(self.thm, self.scopes)
            .into_iter()
            .filter(|s| match &*s.parts {
                DefineParts::Recursion(_) => true,
                DefineParts::One(one) => !one.params.is_empty(),
                DefineParts::Phrase(_) => false,
            })
            .filter_map(|s| s.label)
            .collect();
        let spelt = self.names_out(&self.to_term(function));
        let spelt = self.plainly_written(&spelt);
        let spelt = self.rpn(&spelt);
        let defines: Vec<(String, String)> = self
            .defined_by
            .iter()
            .filter(|(_, label)| functions.contains(label))
            .map(|(var, label)| (var.clone(), label.clone()))
            .collect();
        for (var, label) in defines {
            if *function == t!(var, "cv")
                || self.spelt_setvar(&var) == Some(spelt.clone())
            {
                return Applies::Define(label);
            }
        }
        Applies::Map
    }

    /// What the define whose setvar is `var` names, as the build spells it
    /// with its names written out and its plain rules made: the map a
    /// function define's name stands for. None for no define's setvar.
    fn spelt_setvar(&mut self, var: &str) -> Option<Rpn> {
        let named = self.definitions.get(var).cloned()?;
        let spelt = self.names_out(&self.to_term(&named));
        let spelt = self.plainly_written(&spelt);
        Some(self.rpn(&spelt))
    }

    /// The maps the define whose setvar is `var` stands for, as the build
    /// spells it with its names written out and its plain rules made: its
    /// own, and the maps of a recursion's sequence it is built from.
    fn maps_of_setvar(&mut self, var: &str) -> Vec<Rpn> {
        let Some(named) = self.definitions.get(var).cloned() else {
            return Vec::new();
        };
        let spelt = self.names_out(&self.to_term(&named));
        let spelt = self.plainly_written(&spelt);
        let mut out = Vec::new();
        self.maps_written(&spelt, &mut out);
        out
    }

    /// The links of `written_out_across`: `given` to its writing out, that
    /// to `want`'s by a renaming and the defines `reads` lets it read out,
    /// and that back to `want`, each left out where its two ends are one.
    fn written_out_links(
        &mut self,
        ends: &Ends,
        reads: Reads,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Vec<ChainLink>>> {
        let Ends {
            given,
            given_read,
            want,
            want_read,
        } = *ends;
        let middle = rows_met(&self.maps_readable(reads, given, want));
        let mut links = Vec::new();
        let wff = self.is_wff(given);
        if self.rpn(given) != self.rpn(given_read) {
            let proof = take!(self.congruence(
                given,
                given_read,
                scope,
                facts,
                None,
                &Leaf::Rows(vec![Row::Plainly]),
            )?);
            links.push(ChainLink {
                from: given.clone(),
                to: given_read.clone(),
                proof,
            });
        }
        if self.rpn(given_read) != self.rpn(want_read) {
            // What is left is bound letters, renamed where they are bound,
            // and the holes of a notation in no order the build put in its
            // own order, a distance's two points (`pairs_in_order`).
            let proof = take!(self.congruence(
                given_read,
                want_read,
                scope,
                facts,
                None,
                &Leaf::Rows(middle),
            )?);
            links.push(ChainLink {
                from: given_read.clone(),
                to: want_read.clone(),
                proof,
            });
        }
        if self.rpn(want) != self.rpn(want_read) {
            let back = take!(self.congruence(
                want,
                want_read,
                scope,
                facts,
                None,
                &Leaf::Rows(vec![Row::Plainly]),
            )?);
            let (w, r) = (self.rpn(want), self.rpn(want_read));
            let proof = match wff {
                true => self.b.ap(
                    "bicomd",
                    &binds! {"ph" => scope, "ps" => &w, "ch" => &r},
                    &[&back],
                ),
                false => self.b.ap(
                    "eqcomd",
                    &binds! {"ph" => scope, "A" => &w, "B" => &r},
                    &[&back],
                ),
            };
            links.push(ChainLink {
                from: want_read.clone(),
                to: want.clone(),
                proof,
            });
        }
        Ok(Built(links))
    }

    /// How `term` is its body where it names a definition at its head, and
    /// the body: a defined name, or a map applied; or where a rule of
    /// `rules::STANDARD` fits it, one that asks nothing (`plain_rule`) or
    /// one whose asks the record gives (`asking_rule`).
    fn written_out_once(
        &mut self,
        term: &Term,
        where_: &Rpn,
        held: &Facts,
    ) -> Checked<Option<(Written, Term)>> {
        if let Some(body) = self.named_body(term, &self.binding.clone()) {
            return Ok(Some((Written::By(How::Defined), body)));
        }
        if let Some((how, body)) = self.plain_rule(term) {
            return Ok(Some((Written::By(how), body)));
        }
        if let Some((body, proof)) = self.asking_rule(term, where_, held)? {
            return Ok(Some((Written::Proved(proof), body)));
        }
        let applies = match term.label() {
            Some("co") => self.map_at_first_two(term).is_some(),
            _ => self.applied_map(term).is_some(),
        };
        if !applies {
            return Ok(None);
        }
        Ok(self
            .applied_body(term)
            .map(|body| (Written::By(How::Applied), body)))
    }

    /// ( where -> term <-> other ), or `=`: `term` written out once as
    /// `body` as `how` says, and `body` carried to `other` by `row`, the row
    /// that wrote it out.
    #[allow(clippy::too_many_arguments)]
    fn written_out_from(
        &mut self,
        term: &Term,
        how: &Written,
        body: &Term,
        other: &Term,
        row: &Row,
        where_: &Rpn,
        held: &Facts,
    ) -> Checked<Route<Proof>> {
        let first = match how {
            Written::By(how) => {
                take!(self.standard_proof(term, how, body, where_, held)?)
            }
            Written::Proved(proof) => proof.clone(),
        };
        if self.rpn(body) == self.rpn(other) {
            return Ok(Built(first));
        }
        let rest = take!(self.congruence(
            body,
            other,
            where_,
            held,
            None,
            &Leaf::Rows(vec![row.clone()]),
        )?);
        Ok(Built(self.chained(
            where_,
            &[
                ChainLink {
                    from: term.clone(),
                    to: body.clone(),
                    proof: first,
                },
                ChainLink {
                    from: body.clone(),
                    to: other.clone(),
                    proof: rest,
                },
            ],
        )))
    }

    pub(super) fn closed_standard(
        &mut self,
        one: &Term,
        other: &Term,
        where_: &Rpn,
        held: &Facts,
    ) -> Checked<Option<Route<Proof>>> {
        let (a, b) = (self.rpn(one), self.rpn(other));
        if a == b {
            return Ok(None);
        }
        // Two that differ only in the letters they bind are one claim by a
        // renaming, which is closed and asks nothing of the scope.
        if self.rebound(&a, &b) {
            let wff = self.is_wff(one);
            let renamed = if wff {
                self.renamed_apart(one, other)?
            } else {
                self.class_renamed(one, other)?
            };
            if let Some(renamed) = renamed {
                let join = if wff { "wb" } else { "wceq" };
                return Ok(Some(Built(
                    pf!(self.b; t!(a, b, join), where_, renamed, "a1i"),
                )));
            }
        }
        let (ours, theirs) = (self.standard(one), self.standard(other));
        let (said, want) = (self.rpn(&ours), self.rpn(&theirs));
        // Letters bound at two depths are paired at each by `class_alpha`
        // and not by `rebound`, which pairs them once for the whole term.
        if said != want && !self.rebound(&said, &want) {
            let unpaired =
                self.is_wff(&ours) || self.class_alpha(&ours, &theirs)?.is_none();
            if unpaired {
                return Ok(self.conditioned(one, other, where_, held)?.map(Built));
            }
        }
        // A formula's pair in no order, crossed between the two sides, is
        // exchanged at the head before the walk goes in: P and A on one side
        // of a line differ from A and P inside a product the pair spreads
        // across, Im(…P…)·Im(…A…), whose factors are exchanged only where
        // each is known to be a number.
        let crossed = self.pair_crossed(one, other);
        if crossed.is_none() && self.lifts(one, other) {
            let mut all = true;
            for (x, y) in one.children().iter().zip(other.children()) {
                if !self.alike_in_place(x, y) {
                    all = false;
                    break;
                }
            }
            if all {
                return Ok(None); // the walk goes a level in
            }
        }
        // One rewrite at the head of either side, and the walk again from
        // there, touches only what differs.
        for (x, y, forward) in [(one, other, true), (other, one, false)] {
            let turned = match &crossed {
                Some(c) if forward => Some(c.clone()),
                _ => None,
            };
            let Some((how, nxt)) = turned.or_else(|| self.standard_step(x)) else {
                continue;
            };
            let Built(made) = self.standard_proof(x, &how, &nxt, where_, held)? else {
                continue;
            };
            let mut links = vec![ChainLink {
                from: x.clone(),
                to: nxt.clone(),
                proof: made,
            }];
            if self.rpn(&nxt) != self.rpn(y) {
                let Built(rest) = self.congruence(
                    &nxt,
                    y,
                    where_,
                    held,
                    None,
                    &Leaf::Rows(vec![Row::Standard]),
                )?
                else {
                    continue;
                };
                links.push(ChainLink {
                    from: nxt,
                    to: y.clone(),
                    proof: rest,
                });
            }
            let proof = self.chained(where_, &links);
            return Ok(Some(Built(if forward {
                proof
            } else {
                self.flipped(where_, x, y, &proof)
            })));
        }
        let mut links: Vec<ChainLink> = Vec::new();
        if self.rpn(&ours) != a {
            let made = self.congruence(
                one,
                &ours,
                where_,
                held,
                None,
                &Leaf::Rows(vec![Row::Toward]),
            )?;
            let Built(made) = made else {
                return Ok(Some(made));
            };
            links.push(ChainLink {
                from: one.clone(),
                to: ours.clone(),
                proof: made,
            });
        }
        if said != want {
            let wff = self.is_wff(&ours);
            let renamed = if wff {
                self.renamed_apart(&ours, &theirs)?
            } else {
                self.class_alpha(&ours, &theirs)?
            };
            let Some(renamed) = renamed else {
                return Ok(Some(Route::no("no renaming says the two are one")));
            };
            let join = if wff { "wb" } else { "wceq" };
            links.push(ChainLink {
                from: ours.clone(),
                to: theirs.clone(),
                proof: pf!(self.b; t!(said, want, join), where_, renamed, "a1i"),
            });
        }
        if self.rpn(&theirs) != b {
            let made = self.congruence(
                other,
                &theirs,
                where_,
                held,
                None,
                &Leaf::Rows(vec![Row::Toward]),
            )?;
            let Built(made) = made else {
                return Ok(Some(made));
            };
            let flipped = self.flipped(where_, other, &theirs, &made);
            links.push(ChainLink {
                from: theirs.clone(),
                to: other.clone(),
                proof: flipped,
            });
        }
        Ok(Some(Built(self.chained(where_, &links))))
    }

    /// A closed proof that two statements differing in their bound letters
    /// are one, by way of letters neither holds; else None.
    pub fn renamed_apart(
        &mut self,
        one: &Term,
        other: &Term,
    ) -> Checked<Option<Proof>> {
        let (a, b) = (self.rpn(one), self.rpn(other));
        self.renaming_apart(&a, &b)
    }

    /// Whether two parts come to one standard form, where the walk can close
    /// them one by one below. Either may also differ in the letters it binds:
    /// a class is closed at the class itself, by `class_renamed`, and a
    /// statement is walked into, down to the classes and statements that
    /// bind the letters, each closed there. A statement whose letters a
    /// class inside it binds otherwise, `|G(m, n)|·(m + n) = …` beside the
    /// same with G's set written out, is carried in place so: carried to its
    /// standard form instead, it would be put in the order the bound letters
    /// read as blanks give, which may need a product turned round, and that
    /// asks of a size what nothing says, that it is a number.
    pub(super) fn alike_in_place(&mut self, one: &Term, other: &Term) -> bool {
        let said = self.standard(one);
        let said = self.rpn(&said);
        let want = self.standard(other);
        let want = self.rpn(&want);
        said == want || self.rebound(&said, &want)
    }

    /// Two maps differing in their letter, over a domain that binds one of
    /// the two letters itself: `cbvmptv` holds both apart from the domain,
    /// so the domain's own letter is moved to one neither map holds first
    /// (`mpteq1i`), the maps' letter renamed over the domain so spelt, and
    /// the other map carried back. g(x) = √x over D = {x ∈ ℝ : x > 0} is
    /// such a map. A set-builder is renamed the same way (`cbvrabv`,
    /// `rabeqi`): {c ∈ G(m, n) : …} read with G's rule, which binds c too.
    /// None where the domain binds neither letter.
    pub(super) fn renamed_over_a_domain_apart(
        &mut self,
        one: &Term,
        other: &Term,
    ) -> Checked<Option<Proof>> {
        // A map holds its letter first and its domain after it, and a
        // set-builder its condition, its letter and then its domain.
        let Some(label) = one.label().map(str::to_string) else {
            return Ok(None);
        };
        let (letter_at, domain_at) = if label == "crab" { (1, 2) } else { (0, 1) };
        let Some(lemma) = lookup(rules::DOMAIN, &label) else {
            return Ok(None);
        };
        let letters: Vars = [&one.children()[letter_at], &other.children()[letter_at]]
            .iter()
            .filter_map(|v| v.variable_symbol())
            .collect();
        let (domain, there) =
            (&one.children()[domain_at], &other.children()[domain_at]);
        let clashing: Vec<Symbol> = self
            .letters_bound(domain)
            .union(&self.letters_bound(there))
            .filter(|v| letters.contains(*v))
            .copied()
            .collect();
        if clashing.is_empty() {
            return Ok(None);
        }
        let Some(moved) = self.unheld_for(clashing, &[one, other]) else {
            return Ok(None);
        };
        let apart = domain.substitute(&moved);
        let to_apart = |me: &mut Self, d: &Term| -> Checked<Option<Proof>> {
            if me.rpn(d) == me.rpn(&apart) {
                let d = me.rpn(d);
                return Ok(Some(me.b.ap("eqid", &binds! {"A" => &d}, &[])));
            }
            me.class_alpha(d, &apart)
        };
        let (Some(from_one), Some(from_other)) =
            (to_apart(self, domain)?, to_apart(self, there)?)
        else {
            return Ok(None);
        };
        let over = |map: &Term| {
            let mut kids = map.children().to_vec();
            kids[domain_at] = apart.clone();
            Term::apply(&label, kids)
        };
        let (one_there, other_there) = (over(one), over(other));
        let (Some(first), Some(last)) = (
            self.by_lemma(lemma, one, &one_there, &[&from_one]),
            self.by_lemma(lemma, other, &other_there, &[&from_other]),
        ) else {
            return Ok(None);
        };
        let Some(middle) = self.class_renamed(&one_there, &other_there)? else {
            return Ok(None);
        };
        let (a, b, c, d) = (
            self.rpn(one),
            self.rpn(&one_there),
            self.rpn(&other_there),
            self.rpn(other),
        );
        let to_there = self.b.ap(
            "eqtri",
            &binds! {"A" => &a, "B" => &b, "C" => &c},
            &[&first, &middle],
        );
        Ok(Some(self.b.ap(
            "eqtr4i",
            &binds! {"A" => &a, "B" => &c, "C" => &d},
            &[&to_there, &last],
        )))
    }

    /// A closed proof that two classes differing in the letter they bind are
    /// one (`one = other`), by the letter lemma `rules::BINDERS` names for
    /// the binder of a class (`Binder::class`); else None.
    pub(super) fn class_renamed(
        &mut self,
        one: &Term,
        other: &Term,
    ) -> Checked<Option<Proof>> {
        let lemma = if one.variable().is_none() && other.label() == one.label() {
            one.label()
                .and_then(rules::binder)
                .filter(|b| b.class)
                .map(|b| b.letter_lemma)
        } else {
            None
        };
        let Some(lemma) = lemma else {
            return Ok(None);
        };
        let says = self.statement(lemma);
        let variables = names_of(&says);
        let Some(binding) = fit(&says.children()[0], one, &Binding::new(), &variables)
            .and_then(|b| fit(&says.children()[1], other, &b, &variables))
        else {
            return Ok(None);
        };
        let sig = self.sig(lemma).clone();
        // The lemma keeps pairs of its variables apart, and a class binding
        // the new letter inside, a map given for F that binds n while n is
        // the letter renamed to, would break that: renamed inside first.
        let apart = sig.disjoint.iter().all(|(a, b)| {
            let (Some(x), Some(y)) = (binding.get(a), binding.get(b)) else {
                return true;
            };
            let theirs = y.names();
            x.names().iter().all(|n| !theirs.contains(n))
        });
        if !apart {
            if let Some(made) = self.renamed_past_inner(one, other)? {
                return Ok(Some(made));
            }
            return self.class_renamed_within(one, other);
        }
        let asked = self.essential(&sig.essentials[0]).substitute(&binding);
        let said = self.prove_essential(&asked, &Rpn::default(), &Facts::new())?;
        let Built(said) = said else {
            return self.class_renamed_within(one, other);
        };
        Ok(Some(self.b.ap(lemma, &self.spelt(&binding), &[&said])))
    }

    /// `class_renamed` where a class inside either binds the letter the
    /// renaming goes to: `( i e. NN |-> ( ( n e. NN |-> B ) ` i ) )` to `( n
    /// e. NN |-> ( ( n e. NN |-> B ) ` n ) )`. The inner classes are moved
    /// to a letter nothing holds, on both sides, the outer letter renamed
    /// between them, and the three joined; None where a step does not go.
    pub(super) fn renamed_past_inner(
        &mut self,
        one: &Term,
        other: &Term,
    ) -> Checked<Option<Proof>> {
        let Some(to) = other.children()[0].variable().map(str::to_string) else {
            return Ok(None);
        };
        let Some(spare) = self.unheld(&[one, other]) else {
            return Ok(None);
        };
        let one_moved = inner_moved(one, &to, &spare);
        let other_moved = inner_moved(other, &to, &spare);
        if self.rpn(&one_moved) == self.rpn(one)
            && self.rpn(&other_moved) == self.rpn(other)
        {
            return Ok(None);
        }
        let first = if self.rpn(&one_moved) == self.rpn(one) {
            None
        } else {
            let Some(p) = self.class_alpha(one, &one_moved)? else {
                return Ok(None);
            };
            Some(p)
        };
        let Some(middle) = self.class_renamed(&one_moved, &other_moved)? else {
            return Ok(None);
        };
        let last = if self.rpn(&other_moved) == self.rpn(other) {
            None
        } else {
            let Some(p) = self.class_alpha(&other_moved, other)? else {
                return Ok(None);
            };
            Some(p)
        };
        let (a, b, c, d) = (
            self.rpn(one),
            self.rpn(&one_moved),
            self.rpn(&other_moved),
            self.rpn(other),
        );
        let mut made = middle;
        if let Some(first) = first {
            made = self.b.ap(
                "eqtri",
                &binds! {"A" => &a, "B" => &b, "C" => &c},
                &[&first, &made],
            );
        }
        if let Some(last) = last {
            made = self.b.ap(
                "eqtri",
                &binds! {"A" => &a, "B" => &c, "C" => &d},
                &[&made, &last],
            );
        }
        Ok(Some(made))
    }
}

/// The rows a walk between two terms met as the record says takes: the maps
/// `maps` lets each read, letters renamed, holes in no order put in order,
/// the build's own names written out, and what else the two were met by.
fn rows_met(maps: &MapsRead) -> Vec<Row> {
    let mut rows = Vec::new();
    if !maps.is_empty() {
        rows.push(Row::ReadOut(maps.clone()));
    }
    rows.extend([Row::Renamed, Row::InNoOrder, Row::Plainly]);
    rows.extend(maps.met_by.iter().cloned());
    rows
}
