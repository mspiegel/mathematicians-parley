//! Calculations, chains and congruences.

use std::mem;

use super::*;
use crate::checker::record::{DefineAt, OrderFact, Unfolding};
use crate::matching::{Meeting, Tree};
use crate::metamath::matcher::Reads;
use crate::metamath::tables::{Leaf, Row};

impl<'a> Elaborator<'a> {
    /// Use the lemma of the sentence the checker read the citation as
    /// taking (`cited_labels`), the way `way` says; a defect the way found
    /// on its own account is not the lemma declining, and goes past.
    #[allow(clippy::too_many_arguments)]
    pub fn trying(
        &mut self,
        item: Item<'a>,
        step: &Step,
        way: Way,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        let mut declines = Vec::new();
        let lemmas = match item {
            Item::Record(r) => self.cited_labels(step, r)?,
            Item::Theorem(_) => Vec::new(),
        };
        for lemma in lemmas {
            let found = match way {
                Way::Equivalent => {
                    self.one_equivalent(&lemma, step, term, scope, facts, lines)?
                }
                _ => self.one_unfolded(&lemma, step, term, scope, facts)?,
            };
            match found {
                Built(p) => return Ok(Built(p)),
                Declined(d) => declines.push(self.say(&d)),
            }
        }
        if declines.is_empty() {
            return Ok(Route::no(format!(
                "{} has no metamath-proof",
                qualified(item)
            )));
        }
        Ok(Route::no(declines.join("; ")))
    }

    /// Which of four ways a biconditional definition reaches a claim: the
    /// way the checker read the citation (`Concluded::way`), with the whole
    /// biconditional claimed as it stands, its right side stated first
    /// unfolded from it and its left side stated first read back to it. A
    /// lemma that is no biconditional is applied as it
    /// stands, and a left side whose right side is a "there is" no line the
    /// step cites says is shown from a witness.
    pub fn reading(&mut self, item: &'a Record, step: &Step) -> Checked<Way> {
        let Some(lemma) = self.cited_labels(step, item)?.into_iter().next() else {
            return Ok(Way::Conclude);
        };
        let mut whole = self.statement(&lemma);
        while whole.label() == Some("wi") {
            whole = whole.children()[1].clone();
        }
        if whole.label() != Some("wb") {
            return Ok(Way::Conclude);
        }
        let cited = self.cited_here(step, &item.qualified())?;
        let ways: BTreeSet<citing::Way> =
            cited.concluded.iter().map(|c| c.way).collect();
        let way = match ways.into_iter().collect::<Vec<_>>().as_slice() {
            [one] => *one,
            _ => {
                return Err(self.defect(
                    step.line,
                    format!(
                        "the checker reads the sentences {} concludes here more than one way, and one lemma is applied one way",
                        item.qualified()
                    ),
                ))
            }
        };
        Ok(match way {
            // Only an equation is read at a point, and a definition stated
            // as an equation is cited by its lemma as it stands.
            citing::Way::AsWritten | citing::Way::AtAPoint => Way::AsStated,
            citing::Way::Forward => Way::Unfolded,
            // Read backwards, a right side that is a "there is" the checker
            // shows at a witness it read (`Unfolding::Witnessed`) is
            // exhibited there; one a line states, or one with more parts
            // than its "there is", is read back part by part.
            citing::Way::Backward => {
                let shown: Vec<Unfolding> = (0..cited.unfolded.len())
                    .filter_map(|k| cited.unfolding(k))
                    .collect();
                let witnessed = !shown.is_empty()
                    && shown.iter().all(|u| *u == Unfolding::Witnessed);
                if witnessed {
                    Way::Conclude
                } else {
                    Way::Equivalent
                }
            }
        })
    }

    /// A definition with no target, read off a line the step cites that
    /// already says what the step claims, as `same` reads two claims: whole
    /// or as one of its conjuncts, taken apart to the depth of a congruence's
    /// six; over other bound letters; or with a defined name it writes read as
    /// what it names, where the step cites the define. Nothing builds it
    /// otherwise, and nothing is taken as stated.
    pub(super) fn take_definition(
        &mut self,
        step: &Step,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        let supplied = self.supplied(Some(step), scope, facts)?;
        let held = self.with_cited(Some(step), scope, &supplied, None)?;
        let want = self.to_term(term);
        for r in &step.just.refs {
            let parts = self.line_supplies(r, scope, facts, lines)?;
            for (said, proof) in parts.entries() {
                // A part that is the claim leaves `same` nothing to carry.
                if said == *term {
                    return Ok(Built(proof));
                }
                let across =
                    self.written_out_alike(&self.to_term(&said), &want, scope, &held)?;
                if let Built(across) = across {
                    return Ok(Built(
                        pf!(self.b; scope, said, term, proof, across, "mpbid"),
                    ));
                }
                // Or the claim with its identity elements dropped, as the
                // checker reads it: a ≡ 0 (mod 4) is 4 ∥ (a − 0) in the
                // kernel, and the step says 4 divides a.
                if let Some(tidy) = self.tidied(&proof, &said, term, scope, &held)? {
                    return Ok(Built(tidy));
                }
            }
        }
        let Item::Record(item) = self.item_cited(&step.just.head.to_string())? else {
            panic!("a definition of the database");
        };
        Err(self.defect(
            step.line,
            format!(
                "{}:{} has no metamath-proof, and nothing {} cites says {}",
                item_kind(Item::Record(item)),
                item.qualified(),
                step.called(),
                self.render(term)
            ),
        ))
    }

    /// A definition stated as an equation, one clause per `then` group,
    /// cited as a library record is (`cite_library`): the clause is the one
    /// the checker recorded, and its hypotheses are carried as it recorded.
    pub(super) fn unfold_equation(
        &mut self,
        step: &Step,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let head = step.just.head.to_string();
        let Item::Record(item) = self.item_cited(&head)? else {
            panic!("a definition of the database");
        };
        self.cite_library(step, term, scope, facts, item)
    }

    /// Each hypothesis line read again once the names its statement wrote
    /// out are in scope. The statement says `x ∈ {1, 2}` where the page
    /// writes `let x ∈ B` for a define B, and the steps say it with the name,
    /// so a step citing the line is given it as the steps read it: the two
    /// readings are joined by `same`, as the last line and the conclusion
    /// are. A line the two read alike is left as it is.
    pub(super) fn hypotheses_named(
        &mut self,
        hypotheses: &[Hypothesis],
        nodes: &[Node],
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<()> {
        for (h, node) in hypotheses.iter().zip(nodes) {
            let Some(label) = h.label.clone().filter(|l| !l.is_empty()) else {
                continue;
            };
            let (Some(line), Some(written)) = (
                self.lines.get(&label),
                self.line_written(&label, &self.lines),
            ) else {
                continue;
            };
            let named = self.term(node)?;
            if named == written.claim {
                continue;
            }
            let Some(held) = self.held(facts, &written.claim, scope)? else {
                continue;
            };
            // The statement means its defines written out
            // (`CheckedTheorem::statement_definitions`), so the two differ
            // only where the statement reads one at its argument, which the
            // checker places by the hypothesis's line (`domains_read`).
            let kept = self.reason_line.replace(h.line);
            let alike = self.written_out_read(
                &self.to_term(&written.claim),
                &self.to_term(&named),
                Reads::Statement,
                scope,
                facts,
            );
            self.reason_line = kept;
            let alike = alike?;
            let Built(alike) = alike else {
                continue;
            };
            let proof = pf!(self.b; scope, written.claim, named, held, alike, "mpbid");
            let proof = self.seal(proof, &label);
            self.know(facts, named.clone(), proof.clone());
            self.lines.set(label, line.restated(named, proof));
        }
        Ok(())
    }

    /// The label this theorem is written under.
    pub fn own_label(&self) -> Checked<String> {
        label_of(
            &self.thm.qualified(),
            &self.b.sigs,
            self.b.syntax(),
            &self.thm.path,
            self.thm.line,
        )
    }

    /// A chain (`METHODS.md`, transitivity), folded a line at a time by the
    /// lemmas a calculation's links fold by (`rules::folding`,
    /// `rules::order_folding`), so that the proof rests on every line the
    /// step cites. An order is held low side first, `_ > _` as `_ < _`
    /// turned, so a link going down is the same link going up, and a chain
    /// going down is its links going up taken from the last. An equation
    /// meets its neighbours from either side and is turned by `eqcomd` where
    /// it meets them from the other; what is reached is carried to the claim
    /// as the page writes it by `same`, as any method's claim is.
    pub(super) fn transitivity_chain(
        &mut self,
        step: &Step,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Proof> {
        let mut links = Vec::new();
        // The chain as the checker read it (`CheckedTheorem::links`): each
        // link's relation, whether the chain reads it from its right side,
        // where it meets the link before, and whether the chain goes down.
        let Some(recorded) = self.checked.links.get(&step.just.line).cloned() else {
            return Err(self.defect(
                step.line,
                "the checker recorded no chain for the lines the step cites",
            ));
        };
        let chosen = recorded.links.clone();
        let falls = recorded.falls;
        for (i, r) in step.just.refs.iter().enumerate() {
            let held = self
                .line_written(r, lines)
                .expect("a line the checker found in scope");
            let carried = self.carried(r, facts, lines);
            // The relation the checker read the line as giving the chain:
            // the line's own, or one of several it says.
            let (link, proof) = match chosen.get(i) {
                Some(link) => {
                    let part = self.term(&link.said)?;
                    // Where the checker placed the link (`ChainLink::at`): a
                    // define's equation, or a sentence of a cited line.
                    let define = matches!(link.at, Some(OrderFact::Define(_)));
                    if part == held.claim {
                        (part, carried)
                    } else if define {
                        // A define in the chain is the equation it makes
                        // between its neighbours, as a link citing it reads.
                        let Some(met) = &link.define_met else {
                            return Err(self.unreached(
                                step.line,
                                "the checker recorded no meeting of a define link's sides",
                            ));
                        };
                        let Built(proof) = self.define_makes(
                            step,
                            &part,
                            link.define_facing,
                            met,
                            Tree::First,
                            DefineAt {
                                line: step.just.line,
                                in_chain: Some(i),
                            },
                            r,
                            scope,
                            facts,
                        )?
                        else {
                            return Err(self.defect(
                                step.line,
                                format!(
                                    "{} is not what {r} makes it",
                                    self.render(&part)
                                ),
                            ));
                        };
                        (part, proof)
                    } else {
                        let Some(OrderFact::Line(at)) = &link.at else {
                            return Err(self.defect(
                                step.line,
                                format!(
                                    "the checker placed {} nowhere in {r}",
                                    self.render(&part)
                                ),
                            ));
                        };
                        let says = self.line_says(r, scope, facts, lines)?;
                        let Some(proof) =
                            self.placed_proof(at, None, &part, &says, scope, facts)?
                        else {
                            return Err(self.defect(
                                step.line,
                                format!(
                                    "{r} says {}, which the build does not take out of it",
                                    self.render(&part)
                                ),
                            ));
                        };
                        (part, proof)
                    }
                }
                None => (held.claim.clone(), carried),
            };
            let said = self.to_term(&link);
            let kids = said.children();
            let relation = match said.label() {
                Some("wceq") => None,
                _ => Some(self.rpn(&kids[2]).to_string()),
            };
            let mut run = ChainRun {
                left: self.rpn(&kids[0]),
                right: self.rpn(&kids[1]),
                relation,
                proof,
            };
            // An equation is read from its right side where the chain reads
            // it so; a chain going down is walked from its last link, which
            // reads each equation the other way round. An order is held low
            // side first, and walked going up, whichever way it is written.
            let turned = chosen.get(i).is_some_and(|l| l.turned);
            if run.relation.is_none() && turned != falls {
                let equation = t!(&run.left, &run.right, "wceq");
                if let Some(back) =
                    self.turned_proof(scope, &equation, run.proof.clone())
                {
                    run.proof = back.proof;
                    mem::swap(&mut run.left, &mut run.right);
                }
            }
            links.push(run);
        }
        // A chain going down is its links going up taken from the last
        // (`Chain::upward`); the meeting at each joint, in the order walked,
        // is that of the cited link after it where the chain is reversed.
        let mut joints: Vec<Meeting> = chosen.iter().map(|l| l.joint.clone()).collect();
        if falls {
            links.reverse();
            let last = joints.len();
            joints = (0..last)
                .map(|w| match w {
                    0 => Meeting::default(),
                    w => joints[last - w].clone(),
                })
                .collect();
        }
        // A term a join asks to be real is settled from the step's requires
        // lines, offered to the membership lookup, as for an inequalities
        // step.
        let known = self.supplied(Some(step), scope, facts)?;
        let Some(run) = self.writing(scope, &known, false, |me| {
            me.folded_up(step, scope, &known, links, &joints)
        })?
        else {
            return Err(self.defect(
                step.line,
                "the lines the step chains do not meet as the checker read them",
            ));
        };
        let mut reached = match &run.relation {
            None => t!(&run.left, &run.right, "wceq"),
            Some(r) => t!(&run.left, &run.right, r, "wbr"),
        };
        let mut proof = run.proof.clone();
        // The claim writes the equation the other way round from the chain
        // (`Chain::claim_turned`).
        if recorded.claim_turned && run.relation.is_none() {
            if let Some(back) = self.turned_proof(scope, &reached, run.proof.clone()) {
                proof = back.proof;
                reached = back.claim;
            }
        }
        if reached == *term {
            return Ok(proof);
        }
        // How the chain's ends meet the claim's (`Chain::ends`): with an
        // identity element dropped, n·1 ≤ n² for the claim n ≤ n²
        // (`SYNTAX.md`), carried by `tidied`; otherwise the two in other
        // words, by `same`.
        let ends = &recorded.ends;
        if ends.first.drops_identity() || ends.last.drops_identity() {
            return match self.tidied(&proof, &reached, term, scope, facts)? {
                Some(tidy) => Ok(tidy),
                None => Err(self.defect(
                    step.line,
                    format!(
                        "the chain reaches {}, which is not the claim with its identity elements dropped",
                        self.render(&reached)
                    ),
                )),
            };
        }
        let alike = match self.written_out_alike(
            &self.to_term(&reached),
            &self.to_term(term),
            scope,
            facts,
        )? {
            Built(p) => p,
            Declined(d) => {
                return Err(self.defect(
                    step.line,
                    format!(
                        "the chain reaches {}, which is not the claim: {}",
                        self.render(&reached),
                        self.say(&d)
                    ),
                ))
            }
        };
        Ok(pf!(self.b; scope, reached, term, proof, alike, "mpbid"))
    }

    /// The links of a chain folded in the order given, each oriented to go up
    /// from where the one before ends; `joints[w]` is how link `w` meets the
    /// one before it (`ChainLink::joint`). A middle term the page writes two
    /// ways, |AB| and |BA|, is joined by the equation proving them one,
    /// folded in as a link of its own. None where a link does not begin
    /// where the one before ends and the record names no bridge.
    pub(super) fn folded_up(
        &mut self,
        step: &Step,
        scope: &Rpn,
        facts: &Facts,
        links: Vec<ChainRun>,
        joints: &[Meeting],
    ) -> Checked<Option<ChainRun>> {
        let mut links = links.into_iter();
        let Some(mut run) = links.next() else {
            return Ok(None);
        };
        for (w, link) in links.enumerate() {
            let bridged = joints.get(w + 1).is_some_and(|joint| !joint.as_written());
            if bridged {
                let (from, to) = (self.to_term(&run.right), self.to_term(&link.left));
                // As the joint meets: an identity element dropped, a
                // notation's holes in the build's order, or the build's
                // writing of a definition.
                let Built(proof) = self.congruence(
                    &from,
                    &to,
                    scope,
                    facts,
                    Some(step),
                    &Leaf::Rows(vec![Row::WrittenOut, Row::InNoOrder, Row::Identity]),
                )?
                else {
                    return Ok(None);
                };
                let bridge = ChainRun {
                    left: run.right.clone(),
                    right: link.left.clone(),
                    relation: None,
                    proof,
                };
                let Some(joined) = self.folded_link(step, scope, facts, run, bridge)?
                else {
                    return Ok(None);
                };
                run = joined;
            } else if link.left != run.right {
                return Ok(None);
            }
            let Some(joined) = self.folded_link(step, scope, facts, run, link)? else {
                return Ok(None);
            };
            run = joined;
        }
        Ok(Some(run))
    }

    /// `run` and then `link`, which begins where `run` ends, folded into one
    /// by the lemma for their two relations; None where no lemma folds them.
    pub(super) fn folded_link(
        &mut self,
        step: &Step,
        scope: &Rpn,
        facts: &Facts,
        run: ChainRun,
        link: ChainRun,
    ) -> Checked<Option<ChainRun>> {
        {
            let (left, right, nxt) = (&run.left, &run.right, &link.right);
            let (proof, relation) = match (&run.relation, &link.relation) {
                (None, None) => (
                    self.b.ap(
                        "eqtrd",
                        &binds! {"ph" => scope, "A" => left, "B" => right, "C" => nxt},
                        &[&run.proof, &link.proof],
                    ),
                    None,
                ),
                (Some(above), Some(below)) => {
                    let Some(fold) = rules::order_folding(above, below) else {
                        return Ok(None);
                    };
                    // Each of the three terms is real, which the page says
                    // once or not at all (`READERS.md`), and is settled as
                    // any other membership a step needs.
                    let mut real = Vec::new();
                    for t in [left, right, nxt] {
                        let wanted = self.to_term(&t!(t, "cr", "wcel"));
                        match self.settle(&wanted, scope, facts, 3)? {
                            Built(p) => real.push(p),
                            Declined(d) => {
                                return Err(self.defect(
                                    step.line,
                                    format!(
                                        "{} chains {}, and nothing it writes or cites says it is a number: {}",
                                        step.called(),
                                        self.render(t),
                                        self.say(&d)
                                    ),
                                ))
                            }
                        }
                    }
                    let lemma = fold.lemma;
                    (
                        pf!(self.b; scope, left, right, nxt,
                            real[0], real[1], real[2], run.proof, link.proof, lemma),
                        Some(fold.folded.to_string()),
                    )
                }
                (above, below) => {
                    let (first, second) = (
                        if above.is_some() { "wbr" } else { "wceq" },
                        if below.is_some() { "wbr" } else { "wceq" },
                    );
                    let fold = rules::folding(first, second).expect(
                        "an equation folds into an order and an order into an equation",
                    );
                    let relation = above.clone().or(below.clone());
                    let r = relation.clone().expect("one of the two is an order");
                    (
                        pf!(self.b; scope, left, right, nxt, r, run.proof, link.proof, fold),
                        relation,
                    )
                }
            };
            Ok(Some(ChainRun {
                left: run.left,
                right: link.right,
                relation,
                proof,
            }))
        }
    }

    /// ( scope -> left e. RR* ) and ( scope -> right e. RR* ), from the
    /// proof that the link relates them: an order relates only extended
    /// reals (`rules::ORDER_FIELD`, `brel`).
    pub(super) fn extended_ends(
        &mut self,
        scope: &Rpn,
        link: &OrderLink,
    ) -> ExtendedEnds {
        let field = lookup(rules::ORDER_FIELD, link.relation)
            .expect("a chain folds only the orders `rules::ORDER_FOLDING` lists");
        let (a, b) = (link.left, link.right);
        let (a_in, b_in) = (t!(a, "cxr", "wcel"), t!(b, "cxr", "wcel"));
        let both = t!(a_in, b_in, "wa");
        let within = self.b.ap(field, &binds! {}, &[]);
        let ends = self.b.ap(
            "brel",
            &binds! {"A" => a, "B" => b, "R" => link.relation, "C" => "cxr", "D" => "cxr"},
            &[&within],
        );
        let pair = self.b.ap(
            "syl",
            &binds! {"ph" => scope, "ps" => t!(a, b, link.relation, "wbr"), "ch" => &both},
            &[link.proof, &ends],
        );
        let parts = binds! {"ph" => scope, "ps" => &a_in, "ch" => &b_in};
        ExtendedEnds {
            left: self.b.ap("simpld", &parts, &[&pair]),
            right: self.b.ap("simprd", &parts, &[&pair]),
        }
    }

    pub(super) fn calculation(
        &mut self,
        step: &Step,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        let Some(chain) = chain(&step.just, &self.thm.path) else {
            return Err(self.unreached(step.line, "a calculation writes no chain"));
        };
        // A chain going down is composed as the same links going up, which
        // concludes the same formula: t₀ ≥ t₂ is t₂ ≤ t₀ (`Chain::upward`).
        let chain = chain?;
        let falling = chain.falls();
        let chain = chain.upward();
        // What a line claims: the term before it, its relation, the term it
        // reaches and the modulus it says, as one formula; and the term it
        // reaches, which the next line goes on from.
        let link = |me: &Self, from: &Node, line: &ChainLine| -> Checked<LinkRead> {
            let to = me.read_one(&line.term)?;
            let modulus = match &line.modulus {
                Some(n) => Some(me.read_one(n)?),
                None => None,
            };
            let at = (line.term.path(), line.line);
            let (g, sorts) = (me.g, &me.sorts_now);
            let claim =
                related(g, sorts, &line.relation, from, &to, modulus.as_ref(), at)?;
            Ok(LinkRead { claim, to })
        };
        let start = self.read_one(&chain.start)?;
        let LinkRead {
            claim: first,
            to: mut rest,
        } = link(self, &start, &chain.lines[0])?;
        let first_term = self.term(&first)?;
        let whole = self.to_term(&first_term);
        // A congruence joins the two terms whose difference its modulus
        // divides, and the chain goes on from the second.
        let mut modulus: Option<Rpn> = None;
        let mut equated: Option<Equated> = None;
        let (left, mut right) = match self.congruence_sides(&whole) {
            Some(Congruence {
                modulus: n,
                left,
                right,
            }) => {
                modulus = Some(n);
                (left, right)
            }
            None => (
                self.rpn(&whole.children()[0]),
                self.rpn(&whole.children()[1]),
            ),
        };
        let Some(mut said) = whole.label().map(str::to_string) else {
            return Ok(Route::no("the claim is a letter, not a relation"));
        };
        let mut reached = first_term.clone();
        let mut relation = if said == "wbr" {
            self.rpn(&whole.children()[2]).to_string()
        } else {
            String::new()
        };
        let mut proof = self.link_held(
            step,
            &chain.lines[0],
            &whole,
            &chain.lines[0].quoted(&chain.start),
            scope,
            facts,
            lines,
            falling,
        )?;
        for (before, line) in chain.lines.iter().zip(&chain.lines[1..]) {
            let LinkRead {
                claim: node,
                to: added,
            } = link(self, &rest, line)?;
            let written = line.quoted(&before.term);
            let joined_term = self.term(&node)?;
            let joined = self.to_term(&joined_term);
            let Some(joined_label) = joined.label().map(str::to_string) else {
                return Ok(Route::no(
                    "a line of the chain is a letter, not a relation",
                ));
            };
            // How a chain's links may join, a congruence with an order or
            // with one of another modulus, and each link going on from the
            // term the one above reaches, is the checker's to decide
            // (`structure::check_chain`, `check_chain_congruences`); the
            // build joins them as written.
            let joined_congruence = self.congruence_sides(&joined);
            if modulus.is_some() || joined_congruence.is_some() {
                let (n, to) = match &joined_congruence {
                    Some(c) => (Some(c.modulus.clone()), c.right.clone()),
                    None => (None, self.rpn(&joined.children()[1])),
                };
                let held = self.link_held(
                    step, line, &joined, &written, scope, facts, lines, falling,
                )?;
                let m = modulus.clone().or(n.clone()).expect("a congruence");
                if modulus.is_none() && said == "wceq" {
                    equated = Some(Equated {
                        term: right.clone(),
                        proof: proof.clone(),
                    });
                }
                proof = self.congruence_joined(
                    Joining {
                        modulus: &m,
                        left: &left,
                        middle: &right,
                        right: &to,
                        before: proof,
                        before_congruent: modulus.is_some(),
                        after: held,
                        equated: equated.as_ref(),
                    },
                    scope,
                    facts,
                )?;
                modulus = Some(m.clone());
                right = to;
                rest = added;
                reached = t!(m, t!(left, right, "cmin", "co"), "cdvds", "wbr");
                continue;
            }
            if said == "wbr" && joined_label == "wbr" {
                let next_relation = self.rpn(&joined.children()[2]).to_string();
                let Some(fold) = rules::order_folding(&relation, &next_relation) else {
                    return Err(self.unreached(
                        step.line,
                        format!(
                            "no transitivity folds {relation} into {next_relation}"
                        ),
                    ));
                };
                let nxt = self.rpn(&joined.children()[1]);
                let held = self.link_held(
                    step, line, &joined, &written, scope, facts, lines, falling,
                )?;
                // A calculation only joins (`SYNTAX.md`), so it asks no
                // membership: the links fold in ℝ*, where each order puts
                // the terms it relates.
                let before = OrderLink {
                    left: &left,
                    right: &right,
                    relation: &relation,
                    proof: &proof,
                };
                let after = OrderLink {
                    left: &right,
                    right: &nxt,
                    relation: &next_relation,
                    proof: &held,
                };
                let ExtendedEnds {
                    left: first,
                    right: middle,
                } = self.extended_ends(scope, &before);
                let last = self.extended_ends(scope, &after).right;
                proof = pf!(self.b; scope, left, right, nxt,
                    first, middle, last, proof, held, fold.extended);
                right = nxt;
                rest = added;
                relation = fold.folded.to_string();
                reached = t!(left, right, relation, "wbr");
                continue;
            }
            let Some(fold) = rules::folding(&said, &joined_label) else {
                return Err(self.unreached(
                    step.line,
                    format!("no transitivity folds {said} into {joined_label}"),
                ));
            };
            let nxt = self.rpn(&joined.children()[1]);
            if joined_label == "wbr" {
                relation = self.rpn(&joined.children()[2]).to_string();
            }
            let held = self.link_held(
                step, line, &joined, &written, scope, facts, lines, falling,
            )?;
            proof = pf!(self.b; scope, left, right, nxt, relation, proof, held, fold);
            right = nxt;
            rest = added;
            said = if said == "wceq" && joined_label == "wceq" {
                "wceq".to_string()
            } else {
                "wbr".to_string()
            };
            reached = if said == "wceq" {
                t!(left, right, "wceq")
            } else {
                t!(left, right, relation, "wbr")
            };
        }
        if reached == *term {
            return Ok(Built(proof));
        }
        // How the chain's ends meet the claim, as the checker recorded it
        // (`CheckedTheorem::calculation_ends`): a listed set's members in
        // another order, a distance's ends the other way round.
        let Some(met) = self.checked.calculation_ends.get(&step.just.line).cloned()
        else {
            return Err(self.defect(
                step.line,
                "the checker recorded no meeting of the chain's ends with the claim",
            ));
        };
        let facts = self.in_hand(facts);
        match self.met_carried(
            &reached,
            proof,
            term,
            &met,
            Tree::First,
            scope,
            &facts,
        )? {
            Some(carried) => Ok(Built(carried)),
            None => Err(self.defect(
                step.line,
                "the chain's ends do not meet the claim as the checker recorded",
            )),
        }
    }

    /// A congruence's modulus and the two terms whose difference it divides,
    /// `n ∥ (a − b)` read as a ≡ b (mod n); None for any other term.
    pub(super) fn congruence_sides(&self, term: &Term) -> Option<Congruence> {
        if term.variable().is_some() || term.label() != Some("wbr") {
            return None;
        }
        let kids = term.children();
        if kids.len() != 3 || kids[2].label() != Some("cdvds") {
            return None;
        }
        let difference = &kids[1];
        let parts = difference.children();
        if difference.variable().is_some()
            || difference.label() != Some("co")
            || parts.len() != 3
            || parts[2].label() != Some("cmin")
        {
            return None;
        }
        Some(Congruence {
            modulus: self.rpn(&kids[0]),
            left: self.rpn(&parts[0]),
            right: self.rpn(&parts[1]),
        })
    }

    /// ( scope -> left ≡ right (mod n) ), from a chain's proof up to the
    /// middle term, an equation or a congruence modulo n, and its next link,
    /// a congruence modulo n: a chain that has become a congruence does not
    /// go back to = (`GRAMMAR.md`). An equation before is carried into the
    /// difference the link's modulus divides (`oveq1d`); two congruences are
    /// added, n dividing both differences and so their sum, which is the
    /// whole difference (`dvds2addd`, `npncand`).
    pub(super) fn congruence_joined(
        &mut self,
        j: Joining,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Proof> {
        let Joining {
            modulus: n,
            left,
            middle,
            right,
            before,
            before_congruent,
            after,
            equated,
        } = j;
        let differ = |a: &Rpn, b: &Rpn| t!(a, b, "cmin", "co");
        let whole = differ(left, right);
        // The first term an integer as the term its equations reach is, where
        // the step's own lines say that one is: the line the chain names,
        // and no other the scope holds for its parts.
        let mut through: Option<FirstNumber> = None;
        if let (true, Some(e)) = (before_congruent, equated) {
            if let Built(inside) = self.part(&e.term, &t!("cz"), scope, facts)? {
                let integer = self.b.ap(
                    "eqeltrd",
                    &binds! {"ph" => scope, "A" => left, "B" => &e.term, "C" => "cz"},
                    &[&e.proof, &inside],
                );
                let complex = self.b.ap(
                    "zcnd",
                    &binds! {"ph" => scope, "A" => left},
                    &[&integer],
                );
                through = Some(FirstNumber { integer, complex });
            }
        }
        Ok(if !before_congruent {
            // left = middle, and n divides middle − right.
            let moved = self.b.ap(
                "oveq1d",
                &binds! {"ph" => scope, "A" => left, "B" => middle, "C" => right, "F" => "cmin"},
                &[&before],
            );
            self.b.ap(
                "breqtrrd",
                &binds! {"ph" => scope, "A" => n, "R" => "cdvds",
                "B" => differ(middle, right), "C" => &whole},
                &[&after, &moved],
            )
        } else {
            let (first, second) = (differ(left, middle), differ(middle, right));
            let first_integer = match &through {
                Some(FirstNumber { integer, .. }) => {
                    let middle_integer = self.membership(middle, "cz", scope, facts)?;
                    self.b.ap(
                        "zsubcld",
                        &binds! {"ph" => scope, "A" => left, "B" => middle},
                        &[integer, &middle_integer],
                    )
                }
                None => self.membership(&first, "cz", scope, facts)?,
            };
            let integers = [
                self.membership(n, "cz", scope, facts)?,
                first_integer,
                self.membership(&second, "cz", scope, facts)?,
            ];
            let summed = self.b.ap(
                "dvds2addd",
                &binds! {"ph" => scope, "K" => n, "M" => &first, "N" => &second},
                &[&integers[0], &integers[1], &integers[2], &before, &after],
            );
            let left_complex = match &through {
                Some(FirstNumber { complex, .. }) => complex.clone(),
                None => self.membership(left, "cc", scope, facts)?,
            };
            let numbers = [
                left_complex,
                self.membership(middle, "cc", scope, facts)?,
                self.membership(right, "cc", scope, facts)?,
            ];
            let cancelled = self.b.ap(
                "npncand",
                &binds! {"ph" => scope, "A" => left, "B" => middle, "C" => right},
                &[&numbers[0], &numbers[1], &numbers[2]],
            );
            self.b.ap(
                "breqtrd",
                &binds! {"ph" => scope, "A" => n, "R" => "cdvds",
                "B" => t!(first, second, "caddc", "co"), "C" => &whole},
                &[&summed, &cancelled],
            )
        })
    }
}
