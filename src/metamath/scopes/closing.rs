//! Closing blocks, cases and inductions.

use std::mem;

use super::obtaining::sentence_place;
use super::*;
use crate::formula::page;
use crate::matching::{Meeting, Tree};
use crate::metamath;
use crate::metamath::elaborate::Carry;
use crate::metamath::matcher::Reads;
use crate::metamath::state::Assumed;
use crate::metamath::tables::{Leaf, Row};

impl<'a> Elaborator<'a> {
    /// What a block gives back, by the lemma its kind closes with.
    ///
    /// An `obtain` inside a block discharges where the block does, since the
    /// lemma that closes the block wants what the block holds and not what
    /// the obtain's scope holds.
    pub fn close_block(
        &mut self,
        block: &mut Block,
        facts: &Facts,
        closers: Vec<Closer>,
        deep: &Rpn,
    ) -> Checked<(Rpn, Facts, Vec<Closer>)> {
        let step = block.owner.clone();
        let inside: Vec<Closer> =
            closers[block.opened_at.min(closers.len())..].to_vec();
        // What a `proof` block owes names what the block fixed, so it is
        // read before the block gives its names back.
        let owed = if step.just.head.is(Method::Proof) {
            Some(self.owed_goal(&step)?)
        } else {
            None
        };
        // A block gives back its scope and its names together.
        block.inner = self.bound_as.clone();
        block.frames_inside = self.frames.split_off(block.frame + 1);
        block.names_inside = mem::replace(&mut self.names, block.named.clone());
        self.bound_as = block.bound.clone();
        self.block_letters.truncate(block.letters_at);
        let mut closers = closers;
        let (claim, proof) = match step.just.head.method() {
            Some(Method::Contradiction) => {
                let made = self.close_contradiction(block, facts, &inside, deep)?;
                closers.truncate(block.opened_at);
                made
            }
            Some(Method::Proof) => {
                let last = self.last.clone().expect("a block's last step");
                let held = self
                    .line_written(&last, &self.lines)
                    .expect("the block's last line");
                // How the block's last step meets what the block owes, as
                // the checker recorded it (`CheckedTheorem::ends_met`).
                let last_line = self
                    .thm
                    .steps
                    .iter()
                    .find(|s| number_of(s) == last)
                    .map(|s| s.just.line);
                block.last_meetings = last_line
                    .and_then(|line| self.checked.ends_met.get(&line))
                    .cloned()
                    .unwrap_or_default();
                block.last_line = last_line;
                let owed = owed.expect("a proof block's goal");
                let made = self.close_proof_block(block, &held, &inside, &owed)?;
                closers.truncate(block.opened_at);
                made
            }
            Some(Method::Cases) => {
                closers = self.end_case(block, closers)?;
                self.close_cases(block)?
            }
            Some(Method::BothDirections) => {
                closers = self.end_case(block, closers)?;
                self.close_both(block)?
            }
            _ => {
                closers = self.end_case(block, closers)?;
                self.close_induction(block)?
            }
        };
        let number = number_of(&step);
        // A block a part's `by` line opened is no step: what it proves is
        // its part's end, which `hand_up` gives the block around it, or for
        // a block with no parts the line that block closes on.
        if let Some(by) = block.by_part {
            block.claim = claim.clone();
            block.proof = Some(proof.clone());
            let outer = block.outside.copy();
            self.know(&outer, claim.clone(), proof.clone());
            self.lines.restore(&block.lines);
            if by.part.is_none() {
                let key = format!("{number} by");
                self.lines
                    .set(key.clone(), Line::new(claim, proof, Vec::new()));
                self.last = Some(key);
            }
            return Ok((block.outer.clone(), outer, closers));
        }
        let proof = self.tied(proof, &claim, &block.outer.clone(), &step);
        let proof = self.check_step(proof, &step, &number, true)?;
        block.claim = claim.clone();
        block.proof = Some(proof.clone());
        let outer = block.outside.copy();
        self.know(&outer, claim.clone(), proof.clone());
        // A block's claim is a line like any other, which a later step may
        // rewrite: Cantor's x ∉ B, shown by cases, becomes x ∉ f(x). The
        // block's own lines end with it.
        let said = self.said(&step)?;
        self.lines.restore(&block.lines);
        self.lines
            .set(number.clone(), Line::new(claim, proof, said));
        self.last = Some(number);
        Ok((block.outer.clone(), outer, closers))
    }

    /// A contradiction closes on its last step and the line that step
    /// contradicts: `pm2.21dd` takes the pair to the block's claim first, the
    /// obtains raised inside the block discharge that, and the supposition is
    /// dropped last.
    pub(super) fn close_contradiction(
        &mut self,
        block: &Block,
        facts: &Facts,
        inside: &[Closer],
        deep: &Rpn,
    ) -> Checked<(Rpn, Proof)> {
        let step = &block.owner;
        let scope = &block.outer;
        let supposed = block.supposed.clone().unwrap_or_default();
        // The claim and its denial the last step and the line it contradicts
        // make, as the checker recorded them (`opposed`), or a step shown
        // impossible and its denial (`denial_of`).
        let Some(pair) = self.contradicted.clone() else {
            return Err(
                self.unreached(step.line, "the block's last step contradicts no line")
            );
        };
        let claim = self.block_claim(step)?;
        let (first, one, two) = (pair.holds.claim, pair.holds.proof, pair.denial.proof);
        let mut proof = pf!(self.b; deep, first, claim, one, two, "pm2.21dd");
        for close in inside.iter().rev() {
            proof = self.close(close, proof, &claim)?;
        }
        let lifted = pf!(self.b; scope, supposed, claim, proof, "ex");
        // How the supposition stands to the claim, as the checker recorded
        // it (`CheckedTheorem::supposed`, by the `suppose` line).
        let supposition = step
            .openers
            .iter()
            .find(|o| o.kind == Intro::Suppose)
            .and_then(|o| self.checked.supposed.get(&o.line))
            .cloned();
        let Some(record::Supposition { shape, meeting, .. }) = supposition else {
            return Err(self.unreached(
                step.line,
                "the checker recorded no shape of the block's supposition",
            ));
        };
        let ends = Supposed {
            supposed: &supposed,
            claim: &claim,
            lifted: &lifted,
        };
        let made = match shape {
            // The claim is the supposition negated: shown directly.
            record::Supposed::Denial if claim == t!(supposed, "wn") => {
                Built(pf!(self.b; scope, supposed, lifted, "pm2.01d"))
            }
            record::Supposed::Denial => {
                self.denied_otherwise(&ends, &meeting, scope, facts)?
            }
            // The supposition is the claim negated: reductio.
            record::Supposed::ClaimDenied if supposed == t!(claim, "wn") => {
                Built(pf!(self.b; scope, claim, lifted, "pm2.18d"))
            }
            record::Supposed::ClaimDenied => {
                self.supposed_denial_otherwise(&ends, &meeting, scope, facts)?
            }
        };
        match made {
            Built(proof) => Ok((claim, proof)),
            Declined(_) => Err(self.unreached(
                step.line,
                "the supposition does not meet the claim as the checker recorded",
            )),
        }
    }

    /// ( scope -> claim ) where the claim is ¬X and the block supposed X
    /// written another way, as the checker reads the two alike
    /// (`Supposed::Denial`): a ≠ 1 from `suppose 1 = a`. The equivalence of
    /// the two as the checker met them (`met`, `met_equivalence`) carries
    /// the supposition to the claim's spelling, and the contradiction
    /// closes there.
    pub(super) fn denied_otherwise(
        &mut self,
        ends: &Supposed,
        met: &Meeting,
        scope: &Rpn,
        known: &Facts,
    ) -> Checked<Route<Proof>> {
        let Supposed {
            supposed,
            claim,
            lifted,
        } = *ends;
        let (claim_term, supposed_term) = (self.to_term(claim), self.to_term(supposed));
        if claim_term.label() != Some("wn") {
            return Ok(Route::no("the claim denies nothing"));
        }
        let x = self.rpn(&claim_term.children()[0]);
        // The checker met the claim first and the supposition second
        // (`Supposed::Denial`).
        let alike = take!(self.met_equivalence(
            &supposed_term,
            &claim_term.children()[0],
            met,
            Tree::Second,
            scope,
            known
        )?);
        let not_supposed = t!(supposed, "wn");
        let neg = self.b.ap(
            "notbid",
            &binds! {"ph" => scope, "ps" => supposed, "ch" => &x},
            &[&alike],
        );
        let turned = self.b.ap(
            "imbi2d",
            &binds! {"ph" => scope, "ps" => &not_supposed, "ch" => claim, "th" => supposed},
            &[&neg],
        );
        let denying = self.b.ap(
            "mpbird",
            &binds! {"ph" => scope, "ps" => t!(supposed, not_supposed, "wi"),
            "ch" => t!(supposed, claim, "wi")},
            &[lifted, &turned],
        );
        let denied = self.b.ap(
            "pm2.01d",
            &binds! {"ph" => scope, "ps" => supposed},
            &[&denying],
        );
        Ok(Built(self.b.ap(
            "mpbid",
            &binds! {"ph" => scope, "ps" => &not_supposed, "ch" => claim},
            &[&denied, &neg],
        )))
    }

    /// ( scope -> claim ) where the block supposed ¬Y and the claim is Y
    /// written another way (`Supposed::ClaimDenied`), carried across by the
    /// equivalence of the two as the checker met them (`met_equivalence`).
    pub(super) fn supposed_denial_otherwise(
        &mut self,
        ends: &Supposed,
        met: &Meeting,
        scope: &Rpn,
        known: &Facts,
    ) -> Checked<Route<Proof>> {
        let Supposed {
            supposed,
            claim,
            lifted,
        } = *ends;
        let (claim_term, supposed_term) = (self.to_term(claim), self.to_term(supposed));
        if supposed_term.label() != Some("wn") {
            return Ok(Route::no("the supposition denies nothing"));
        }
        let y = self.rpn(&supposed_term.children()[0]);
        // The checker met the supposition first (`Supposed::ClaimDenied`).
        let alike = take!(self.met_equivalence(
            &supposed_term.children()[0],
            &claim_term,
            met,
            Tree::First,
            scope,
            known
        )?);
        let turned = self.b.ap(
            "imbi2d",
            &binds! {"ph" => scope, "ps" => &y, "ch" => claim, "th" => supposed},
            &[&alike],
        );
        let back = self.b.ap(
            "mpbird",
            &binds! {"ph" => scope, "ps" => t!(supposed, y, "wi"),
            "ch" => t!(supposed, claim, "wi")},
            &[lifted, &turned],
        );
        let got = self
            .b
            .ap("pm2.18d", &binds! {"ph" => scope, "ps" => &y}, &[&back]);
        Ok(Built(self.b.ap(
            "mpbid",
            &binds! {"ph" => scope, "ps" => &y, "ch" => claim},
            &[&got, &alike],
        )))
    }

    /// A fact and every conjunct inside it, the whole one first.
    pub fn parts(&self, term: &Rpn) -> Vec<Rpn> {
        let mut out = vec![term.clone()];
        let node = self.to_term(term);
        if let Some(picks) = node.label().and_then(|l| lookup(rules::SPLIT, l)) {
            if picks.len() == node.children().len() {
                for child in node.children() {
                    out.extend(self.parts(&self.rpn(child)));
                }
            }
        }
        out
    }

    /// A fix closed by giving back everything it took: `ralrimiva` for what
    /// was proved under a fixed name, `ex` for what the block assumed, read
    /// off the claim the block states, in the order the openers widened the
    /// scope, and put back innermost first.
    /// What the `proof` block `owner` opens owes, as the checker's record has
    /// it (`record::Block::owes`): its claim with what its openers take off
    /// it taken off. It is read with the names in force where it is asked,
    /// which are the block's own while the block is open.
    pub(crate) fn owed_goal(&mut self, owner: &Step) -> Checked<Rpn> {
        if let Some(by) = self.by_part_of(owner) {
            return self.owed_end(by, owner.line);
        }
        let owed = CheckedTheorem::index_of(self.thm, owner)
            .and_then(|i| self.checked.block_of(i))
            .and_then(|b| b.owes.first())
            .and_then(|o| o.claim.first())
            .cloned();
        let Some(node) = owed else {
            return Err(self.unreached(
                owner.line,
                "the checker's record says nothing this proof block owes",
            ));
        };
        self.term(&node)
    }

    /// The block a part's `by` line names, opened where the part has opened
    /// (`Step::by_lines`): `owner`, the step whose part it is, stands at
    /// `at` in the theorem. The block's owner stands in for that step, with
    /// the `by` method and the openers after the line, in the part.
    pub fn open_by_part(
        &mut self,
        owner: &Step,
        at: usize,
        by: &PartBy,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Block> {
        let openers = owner
            .opening(by.part)
            .inner
            .into_iter()
            .map(|o| Opener {
                part: None,
                after_by: false,
                ..o.clone()
            })
            .collect();
        let standing = Step {
            just: Justification {
                head: Head::Method(by.method),
                refs: Vec::new(),
                contradicting: None,
                ..owner.just.clone()
            },
            requires: Vec::new(),
            parts: Vec::new(),
            openers,
            line: by.line,
            part: by.part,
            note: None,
            part_notes: IndexMap::new(),
            by_lines: Vec::new(),
            impossible: false,
            ..owner.clone()
        };
        let mut block = self.open_block(&standing, scope, facts)?;
        block.by_part = Some(ByPart {
            owner: at,
            part: by.part,
        });
        Ok(block)
    }

    /// The part a block opened by a `by` line serves, where `owner` stands
    /// in for its step (`open_by_part`): the stand-in is at the `by` line,
    /// which no step of the theorem is.
    pub(super) fn by_part_of(&self, owner: &Step) -> Option<ByPart> {
        self.thm.steps.iter().enumerate().find_map(|(at, s)| {
            s.by_lines
                .iter()
                .find(|b| b.line == owner.line)
                .map(|b| ByPart {
                    owner: at,
                    part: b.part,
                })
        })
    }

    /// What the checker's record says part `by` of its block owes
    /// (`record::Owed`), or a fault at `line` where it says nothing.
    pub(super) fn owed_part(&self, by: ByPart, line: usize) -> Checked<record::Owed> {
        self.checked
            .block_of(by.owner)
            .and_then(|b| b.owes.iter().find(|o| o.part == by.part))
            .cloned()
            .ok_or_else(|| {
                self.unreached(line, "the checker's record says nothing this part owes")
            })
    }

    /// What the last step of a part proved `by proof` ends on: what the part
    /// owes with the block's openers taken off (`record::Owed::ends`).
    pub(super) fn owed_end(&mut self, by: ByPart, line: usize) -> Checked<Rpn> {
        let owed = self.owed_part(by, line)?;
        match owed.ends.first() {
            Some(node) => self.term(node),
            None => {
                Err(self.unreached(line, "a part proved by contradiction owes no end"))
            }
        }
    }

    /// What a block claims: its owner's claim as written, or for a block a
    /// part's `by` line opened, what the part owes.
    pub(crate) fn block_claim(&mut self, owner: &Step) -> Checked<Rpn> {
        match self.by_part_of(owner) {
            Some(by) => {
                let owed = self.owed_part(by, owner.line)?;
                match owed.claim.as_slice() {
                    [one] => self.term(one),
                    _ => {
                        Err(self
                            .unreached(owner.line, "a part owing several sentences"))
                    }
                }
            }
            None => self.claim_of(&owner.claim),
        }
    }

    /// What a `proof` block's claim says under each of its openers, outermost
    /// first: what the block gives back as it closes. What is left once each
    /// is taken off is what the block owes (`owed_goal`).
    pub(crate) fn opener_layers(
        &mut self,
        step: &Step,
        claim: &Rpn,
    ) -> Checked<Vec<OpenerLayer>> {
        let mut layers: Vec<OpenerLayer> = Vec::new();
        let mut rest = self.to_term(claim);
        for o in step.openers.iter().filter(|o| !o.after_by) {
            if o.kind == Intro::Let && rest.label() == Some("wral") {
                let kids = rest.children().to_vec();
                layers.push(OpenerLayer {
                    how: "ralrimiva",
                    what: self.rpn(&kids[1]),
                    over: Some(self.rpn(&kids[2])),
                    line: o.line,
                });
                rest = kids[0].clone();
            } else if o.kind == Intro::Let && rest.label() == Some("wal") {
                // `let X be a set` fixes a name over nothing, so the claim
                // says its body of every set there is and `alrimiv` gives
                // that back.
                let kids = rest.children().to_vec();
                layers.push(OpenerLayer {
                    how: "alrimiv",
                    what: self.rpn(&kids[1]),
                    over: None,
                    line: o.line,
                });
                rest = kids[0].clone();
            } else if o.kind == Intro::Assume && rest.label() == Some("wi") {
                let kids = rest.children().to_vec();
                layers.push(OpenerLayer {
                    how: "ex",
                    what: self.rpn(&kids[0]),
                    over: None,
                    line: o.line,
                });
                rest = kids[1].clone();
            } else if o.kind == Intro::Let {
                return Err(self.unreached(
                    step.line,
                    "a proof block that claims nothing of every such name",
                ));
            } else {
                return Err(self.unreached(
                    step.line,
                    "a proof block whose claim supposes nothing where the block assumes",
                ));
            }
        }
        Ok(layers)
    }

    /// `owed` is what the block owes (`owed_goal`), which its last line is
    /// carried to before what each opener took off is given back.
    pub(super) fn close_proof_block(
        &mut self,
        block: &Block,
        held: &ProvedClaim,
        inside: &[Closer],
        owed: &Rpn,
    ) -> Checked<(Rpn, Proof)> {
        let step = &block.owner;
        // Read with the variables the block had, not the ones given back.
        let kept = mem::replace(&mut self.bound_as, block.inner.clone());
        let claim = self.block_claim(step);
        self.bound_as = kept;
        let claim = claim?;
        let layers = self.opener_layers(step, &claim)?;
        // The scope each layer was taken at, which is what it is given back
        // to. An assumption widened the scope as the block writes it, which
        // may be the claim's supposition said another way, `g(t) = g(s)`
        // for `g(s) = g(t)`; its steps were proved under that.
        let mut scopes = Vec::new();
        let mut scope = block.outer.clone();
        for (
            i,
            OpenerLayer {
                how, what, over, ..
            },
        ) in layers.iter().enumerate()
        {
            scopes.push(scope.clone());
            scope = if *how == "ex" {
                t!(scope, block.opened.get(i).unwrap_or(what), "wa")
            } else {
                t!(
                    scope,
                    t!(
                        what,
                        "cv",
                        over.clone().unwrap_or_else(|| t!("cvv")),
                        "wcel"
                    ),
                    "wa"
                )
            };
        }
        // An `obtain` inside the block widened the scope past what the
        // openers widened it to, and discharges where the block does.
        let mut proof = held.proof.clone();
        let said = held.claim.clone();
        for close in inside.iter().rev() {
            proof = self.close(close, proof, &said)?;
        }
        // The last line and the claim are written in different places, so a
        // name bound in both may be spelt two ways. A block a part's `by`
        // line opened claims what its last line says where that is what the
        // part owes said another way, L(p) for L(p + 0): the part's close
        // carries it there, as it carries a step's claim (`close_induction`,
        // `end_met`).
        let want = owed.clone();
        // A block a part's `by` line opened hands up what its last line
        // says, with how that meets what the part owes (`last_meetings`),
        // and the part's end carries it there under the part's own scope
        // (`end_met`): a membership the block's own letters hold stands only
        // inside it. Any other block carries its last line to what it owes
        // as the record says the two meet.
        let meetings = &block.last_meetings;
        let facts = self.in_hand(&block.facts);
        // The carry is made inside the block's own frames, which it has
        // given back: an identity law it asks of the block's letter, z·1 = z
        // of a z the block lets, is proved where that letter's membership
        // stands, not one frame out; and of a drop the record makes where
        // the last line meets what the block owes (`ended_drops`).
        let placed = block.last_line.and_then(|line| self.ended_drops(line));
        let carried =
            match (block.by_part.is_some(), meetings.is_empty() && said != want) {
                (true, _) | (false, true) => None,
                (false, false) => self.frames_kept(|me| {
                    me.frames.extend(block.frames_inside.iter().cloned());
                    let kept = match placed {
                        Some(placed) => me.drops_placed.replace(placed),
                        None => me.drops_placed.clone(),
                    };
                    // The block's own letters are named as where its last
                    // line was proved, so that what a drop leaves is spelt
                    // as there.
                    let met = me.names_kept(|me| {
                        for (name, kernel) in &block.names_inside {
                            me.names
                                .entry(name.clone())
                                .or_insert_with(|| kernel.clone());
                        }
                        me.ended_as_met(
                            &said,
                            proof.clone(),
                            &want,
                            meetings,
                            &scope,
                            &facts,
                        )
                    });
                    me.drops_placed = kept;
                    met
                })?,
            };
        let (mut proof, mut said, as_said) = match carried {
            Some(proof) => (proof, want, false),
            // Turned where the record met the last line turned, in the last
            // line's own tree, before the openers are given back over it.
            None if block.by_part.is_some() => {
                let turned =
                    self.turned_as_met(&said, proof, meetings, &scope, &facts)?;
                let Some(turned) = turned else {
                    return Err(self.defect(
                        step.line,
                        "the block's last line is not turned where the record met it turned",
                    ));
                };
                (turned.proof, turned.claim, true)
            }
            None => {
                return Err(self.defect(
                    step.line,
                    "the block does not reach what it claims of the name it fixed",
                ))
            }
        };
        for (
            i,
            (
                OpenerLayer {
                    how,
                    what,
                    over,
                    line,
                },
                outer,
            ),
        ) in layers.iter().zip(scopes.iter()).enumerate().rev()
        {
            match *how {
                "ex" => {
                    // The steps were proved under the assumption as the
                    // block writes it. Where the claim supposes it another
                    // way, what the claim supposes is carried to it as the
                    // record says the two met, and the block's proof is
                    // given back under the claim's.
                    let written = block.opened.get(i).unwrap_or(what);
                    if written != what {
                        let carried = self.assumed_as_written(
                            outer,
                            what,
                            written,
                            *line,
                            &block.outside,
                        )?;
                        let Some(carried) = carried else {
                            return Err(self.defect(
                                step.line,
                                "the block assumes other than what its claim supposes",
                            ));
                        };
                        proof = pf!(self.b; outer, what, written, said, carried, proof, "syldan");
                    }
                    proof = pf!(self.b; outer, what, said, proof, "ex");
                    said = t!(what, said, "wi");
                }
                "alrimiv" => {
                    // `let X be a set` says X ∈ _V and the claim quantifies
                    // X over nothing, so that membership is dropped before
                    // the name is given back: every setvar is a set.
                    let member = t!(what, "cv", "cvv", "wcel");
                    let vex = self.b.ap("vex", &binds! {"x" => what}, &[]);
                    proof = pf!(self.b; outer, member, said, vex, proof, "mpan2");
                    proof = pf!(self.b; outer, said, what, proof, "alrimiv");
                    said = t!(said, what, "wal");
                }
                _ => {
                    let over = over.clone().unwrap_or_default();
                    proof = pf!(self.b; outer, said, what, over, proof, "ralrimiva");
                    said = t!(said, what, over, "wral");
                }
            }
        }
        // A block a part's `by` line opened gives back what it proved, the
        // part's instance over the letters the build chose inside it, which
        // the part's end carries to the instance (`end_met`).
        if as_said || block.by_part.is_some() {
            return Ok((said, proof));
        }
        // The block's letter is a name inside it, so a binder of the claim
        // binding the same letter, σ of σ ∈ {σ ∈ F : …}, is spelt apart from
        // it there and as the claim spells it out here: one statement but
        // for the letters it binds.
        if said != claim {
            let across = self.renamed_across(&said, proof, &claim, &scopes[0])?;
            let Some(across) = across else {
                return Err(self.defect(
                    step.line,
                    "the block's end is not the claim but for its bound letters",
                ));
            };
            proof = across;
        }
        Ok((claim, proof))
    }

    /// The cases and the disjunction that says one of them holds: `jaodan`
    /// makes one case of the first two over their disjunction, and so on
    /// down, and `mpjaodan` closes on the last.
    /// "A ↔ B" from its two directions, each a case over its assumption:
    /// the first gives ( ( scope ∧ A ) → B ), the second ( ( scope ∧ B ) →
    /// A ), and `impbida` joins them.
    pub(super) fn close_both(&mut self, block: &Block) -> Checked<(Rpn, Proof)> {
        let step = &block.owner;
        let scope = &block.outer;
        let both = [0usize, 1];
        if !both
            .iter()
            .all(|p| block.parts.contains_key(p) && block.assumed.contains_key(p))
        {
            return Err(
                self.unreached(step.line, "a direction of the block proves nothing")
            );
        }
        let claim = self.claim_of(&step.claim)?;
        let sides = self.to_term(&claim);
        let [left, right] = sides.children() else {
            return Err(self.unreached(step.line, "the claim is not \"A ↔ B\""));
        };
        let (left, right) = (self.rpn(left), self.rpn(right));
        let Some(met) = self.checked.assumed_met.get(&step.line).cloned() else {
            return Err(self.unreached(
                step.line,
                "the checker recorded no meeting of the directions with the claim",
            ));
        };
        // Each direction ends on the side it does not assume, as the
        // checker met its end with that side, which may rename a bound
        // letter: a part ending on a proof block fixing t says the side over
        // the block's own t.
        let allowed = Some(self.named(step, true));
        let forward = self
            .resting_on(allowed.clone(), |me| me.end_met(&block.parts[&0], &right))?;
        let backward =
            self.resting_on(allowed, |me| me.end_met(&block.parts[&1], &left))?;
        let (Some(forward), Some(backward)) = (forward, backward) else {
            return Err(self.unreached(
                step.line,
                "a direction does not end on the side it does not assume",
            ));
        };
        // Each direction holds under its assumption as written; it is put
        // under the claim's side by the meeting the checker recorded, `3 = n
        // + 1` assumed for `n + 1 = 3`.
        let (Some(forth), Some(back)) = (
            block.assumed[&0].first().map(|a| a.node.clone()),
            block.assumed[&1].first().map(|a| a.node.clone()),
        ) else {
            return Err(self.unreached(step.line, "a direction that assumes nothing"));
        };
        let assumed = [self.term(&forth)?, self.term(&back)?];
        let ends = [(&left, &right, forward), (&right, &left, backward)];
        let mut under_sides = Vec::new();
        for ((side, other, proof), (assumed, met)) in
            ends.into_iter().zip(assumed.iter().zip(&met))
        {
            if side == assumed {
                under_sides.push(proof);
                continue;
            }
            let Some(as_assumed) =
                self.side_as_assumed(scope, &block.outside, side, assumed, met)?
            else {
                return Err(self.unreached(
                    step.line,
                    "a direction's assumption does not meet the claim's side as recorded",
                ));
            };
            under_sides.push(self.b.ap(
                "syldan",
                &binds! {"ph" => scope, "ps" => side, "ch" => assumed, "th" => other},
                &[&as_assumed, &proof],
            ));
        }
        let proof = self.b.ap(
            "impbida",
            &binds! {"ph" => scope, "ps" => &left, "ch" => &right},
            &[&under_sides[0], &under_sides[1]],
        );
        Ok((claim, proof))
    }

    /// ( ( scope ∧ side ) → assumed ): a direction's assumption as written
    /// from the claim's side it starts from, carried as the checker
    /// recorded the two meet (`met`, the assumption its first tree). None
    /// where the carry does not reach it.
    fn side_as_assumed(
        &mut self,
        scope: &Rpn,
        outside: &Facts,
        side: &Rpn,
        assumed: &Rpn,
        met: &Meeting,
    ) -> Checked<Option<Proof>> {
        let (inner, lifted) = self.widen(scope, outside, side, None);
        let held = pf!(self.b; scope, side, "simpr");
        self.met_carried(side, held, assumed, met, Tree::Second, &inner, &lifted)
    }

    /// The proof a part ends on, of what `want` says: a direction's side it
    /// does not assume, or a case's claim. Its own where it says `want` as
    /// written; otherwise carried there as the checker recorded its last
    /// step meets what it owes (`CheckedTheorem::ends_met`): with identity
    /// elements dropped (`tidied`) where a part met with them dropped, and
    /// as one fact spelt otherwise (`same`) where none did. None where the
    /// carry does not reach it.
    pub fn end_met(&mut self, end: &PartEnd, want: &Rpn) -> Checked<Option<Proof>> {
        if end.claim == *want {
            return Ok(Some(end.proof.clone()));
        }
        // An identity law the carry asks is of a drop the record makes where
        // the end meets what it owes (`ended_drops`).
        let placed = end.ended_by.and_then(|line| self.ended_drops(line));
        let kept = match placed {
            Some(placed) => self.drops_placed.replace(placed),
            None => self.drops_placed.clone(),
        };
        // The part's own letters are named as where its claim was proved,
        // so that what a drop leaves is spelt as there.
        let met = self.names_kept(|me| {
            for (name, kernel) in &end.names {
                me.names
                    .entry(name.clone())
                    .or_insert_with(|| kernel.clone());
            }
            me.end_met_as_recorded(end, want)
        });
        self.drops_placed = kept;
        met
    }

    /// `end_met` of an end that is not what it owes as it stands.
    fn end_met_as_recorded(
        &mut self,
        end: &PartEnd,
        want: &Rpn,
    ) -> Checked<Option<Proof>> {
        let meetings = end
            .ended_by
            .and_then(|line| self.checked.ends_met.get(&line));
        // A part its `by` line opened a block for ends on what that block's
        // last line says under the block's openers, carried as the record
        // says the last line meets what the part owes.
        if let Some(meetings) = end.by_block.clone() {
            let facts = self.in_hand(&end.facts);
            return self.handed_up_as_met(
                &end.claim,
                end.proof.clone(),
                want,
                &meetings,
                &end.scope,
                &facts,
            );
        }
        let Some(meetings) = meetings.cloned() else {
            return Err(self.unreached(
                end.ended_by.unwrap_or_default(),
                "the checker recorded no meeting of the part's end with what it owes",
            ));
        };
        let facts = self.in_hand(&end.facts);
        // Carried at a frame of the part's own scope: an identity law it asks
        // of the part's letter, j + 0 = j of a j the step lets, is proved
        // where that letter's membership stands, after the part has closed.
        self.frames_kept(|me| {
            me.frames.push(Frame {
                scope: end.scope.clone(),
                added: None,
                facts: Facts::new(),
            });
            me.ended_as_met(
                &end.claim,
                end.proof.clone(),
                want,
                &meetings,
                &end.scope,
                &facts,
            )
        })
    }

    /// ( scope -> want ) from `proof` of `said`, what a block a part's `by`
    /// line opened hands up, carried to the part's instance as the record
    /// says the block's last line meets what the part owes (`meetings`):
    /// where it meets with identity elements dropped, each side without
    /// them (`tidied`), the two over the bound letters each chose
    /// (`renaming`), and the instance's put back; where it meets as written,
    /// over the bound letters alone; and otherwise as one fact spelt
    /// otherwise (`same`). None where the carry does not reach it.
    fn handed_up_as_met(
        &mut self,
        said: &Rpn,
        proof: Proof,
        want: &Rpn,
        meetings: &[Meeting],
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        if said == want {
            return Ok(Some(proof));
        }
        let across = |me: &mut Self, from: &Rpn, proof: Proof, to: &Rpn| {
            if from == to {
                return Ok(Some(proof));
            }
            let Some(same) = me.renaming(&me.to_term(from), &me.to_term(to))? else {
                return Ok(None);
            };
            Ok(Some(me.b.ap(
                "sylib",
                &binds! {"ph" => scope, "ps" => from, "ch" => to},
                &[&proof, &same],
            )))
        };
        if meetings.iter().any(|m| m.drops_identity()) {
            let said_bare = self.rpn(&self.without_identities(&self.to_term(said)));
            let want_bare = self.rpn(&self.without_identities(&self.to_term(want)));
            let Some(bare) = self.tidied(&proof, said, &said_bare, scope, facts)?
            else {
                return Ok(None);
            };
            let Some(renamed) = across(self, &said_bare, bare, &want_bare)? else {
                return Ok(None);
            };
            return self.tidied(&renamed, &want_bare, want, scope, facts);
        }
        if meetings.iter().all(Meeting::as_written) {
            return across(self, said, proof, want);
        }
        self.written_out_carried(said, proof, want, scope, facts)
    }

    /// ( scope -> want ) from `proof` of `said`, what a step ending a part
    /// or a block says, carried to what it owes as the checker recorded the
    /// two meet (`meetings`, one for each part of its "and", `said` the first
    /// tree of each). An end of several parts met each its own way is
    /// carried whole: with identity elements dropped where one met so, and
    /// otherwise as one fact spelt otherwise. None where the carry does not
    /// reach it.
    /// ( scope -> want ) from `proof` of `said`, both the sentences of a
    /// claim joined by "and" as `claim_of` joins them, each sentence of
    /// `said` carried to the one of `want` by its own meeting (`meetings`,
    /// one for each, in order) and the sentences joined again by `jca`.
    /// None where the meetings are not one for each sentence, or a sentence
    /// is not carried.
    fn carried_by_sentences(
        &mut self,
        said: &Rpn,
        proof: Proof,
        want: &Rpn,
        meetings: &[Meeting],
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let count = meetings.len();
        let given = self.sentences_proved(said, proof, count, scope);
        let wanted = self.sentences_of(want, count);
        if given.len() != count || wanted.len() != count {
            return Ok(None);
        }
        let mut joined: Option<(Rpn, Proof)> = None;
        for (((part, shown), aim), met) in given.into_iter().zip(&wanted).zip(meetings)
        {
            let Some(carried) =
                self.met_carried(&part, shown, aim, met, Tree::First, scope, facts)?
            else {
                return Ok(None);
            };
            joined = Some(match joined {
                None => (aim.clone(), carried),
                Some((so_far, held)) => (
                    t!(so_far, aim, "wa"),
                    pf!(self.b; scope, so_far, aim, held, carried, "jca"),
                ),
            });
        }
        Ok(joined.map(|(_, proof)| proof))
    }

    /// The `count` sentences `whole` joins by "and", left to right, as
    /// `claim_of` joins them: fewer where it is not so many.
    fn sentences_of(&self, whole: &Rpn, count: usize) -> Vec<Rpn> {
        let node = self.to_term(whole);
        match (count > 1, node.label(), node.children()) {
            (true, Some("wa"), [rest, last]) => {
                let mut out = self.sentences_of(&self.rpn(rest), count - 1);
                out.push(self.rpn(last));
                out
            }
            _ => vec![whole.clone()],
        }
    }

    /// ( scope -> want ), the cases' assumptions joined by "or", from `proof`
    /// of `said`, the line the cases split, where the record met the two
    /// with equations turned (`Meeting::turns`, places in the assumptions'
    /// disjunction): the assumptions joined as the checker joined them
    /// (`page::disjoined`) and turned at those places, which the line meets
    /// as the rest of the meeting says, then turned back by each equation's
    /// own lemma (`Row::Turned`). None where the carry does not reach it.
    #[allow(clippy::too_many_arguments)]
    fn turned_cases_carried(
        &mut self,
        said: &Rpn,
        proof: Proof,
        want: &Rpn,
        assumed: &[Node],
        met: &Meeting,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let Some(joined) = page::disjoined(self.g, assumed.to_vec()) else {
            return Ok(None);
        };
        let Some(turned) = met.with_turned(&joined) else {
            return Ok(None);
        };
        let turned = self.term(&turned)?;
        let rest = Meeting {
            turned: false,
            turns: Vec::new(),
            ..met.clone()
        };
        let Some(on_line) =
            self.met_carried(said, proof, &turned, &rest, Tree::Second, scope, facts)?
        else {
            return Ok(None);
        };
        let across = self.congruence(
            &self.to_term(&turned),
            &self.to_term(want),
            scope,
            facts,
            None,
            &Leaf::Rows(vec![Row::Turned]),
        )?;
        Ok(across
            .built()
            .map(|alike| pf!(self.b; scope, turned, want, on_line, alike, "mpbid")))
    }

    /// ( ( outer /\ supposed ) -> written ): what a claim supposes carried
    /// to an opener that says it another way, `b ≠ 0` to `0 ≠ b`, as the
    /// record says the opener on line `line` met it (`opener_met`, the
    /// opener the first tree). None where the carry does not reach it.
    pub(in crate::metamath) fn assumed_as_written(
        &mut self,
        outer: &Rpn,
        supposed: &Rpn,
        written: &Rpn,
        line: usize,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let Some(met) = self.checked.opener_met.get(&line).cloned() else {
            return Err(self.unreached(
                line,
                "an opener the record holds no meeting with the claim for",
            ));
        };
        let scope = t!(outer, supposed, "wa");
        let held = pf!(self.b; outer, supposed, "simpr");
        self.met_carried(supposed, held, written, &met, Tree::Second, &scope, facts)
    }

    /// `said`, proved by `proof`, turned where the record met it turned
    /// (`meetings`, one for each sentence of its "and", `said` the first
    /// tree of each): a relation turned whole by its own lemma, `x ≠ y` for
    /// `y ≠ x` (`turned_claim`), and otherwise each equation at its place
    /// (`Meeting::turns`) in its sentence, the sentence at its place among
    /// those joined by "and" (`sentence_place`). As it stands where none met
    /// turned; None where a place is not followed down to an equation.
    pub(in crate::metamath) fn turned_as_met(
        &mut self,
        said: &Rpn,
        proof: Proof,
        meetings: &[Meeting],
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<ProvedClaim>> {
        if !meetings.iter().any(|m| m.turned) {
            return Ok(Some(ProvedClaim {
                claim: said.clone(),
                proof,
            }));
        }
        if let [met] = meetings {
            if met.turns.iter().all(Vec::is_empty) {
                if let Some((turned, flip)) = self.turned_claim(said) {
                    let Sides { left, right } = self.equation_sides(said);
                    return Ok(Some(ProvedClaim {
                        claim: turned,
                        proof: pf!(self.b; scope, left, right, proof, flip),
                    }));
                }
            }
        }
        let mut places = Vec::new();
        for (k, met) in meetings.iter().enumerate() {
            let Some(at) = sentence_place(k, meetings.len()) else {
                return Ok(None);
            };
            places.extend(met.turns.iter().map(|t| [at.clone(), t.clone()].concat()));
        }
        let term = self.to_term(said);
        let Some(turned) = self.turned_at_places(&term, &places) else {
            return Ok(None);
        };
        let turns = Meeting {
            turned: true,
            turns: places,
            ..Meeting::default()
        };
        let alike =
            self.met_equivalence(&term, &turned, &turns, Tree::First, scope, facts)?;
        let Built(alike) = alike else {
            return Ok(None);
        };
        let claim = self.rpn(&turned);
        Ok(Some(ProvedClaim {
            proof: pf!(self.b; scope, said, claim, proof, alike, "mpbid"),
            claim,
        }))
    }

    pub(in crate::metamath) fn ended_as_met(
        &mut self,
        said: &Rpn,
        proof: Proof,
        want: &Rpn,
        meetings: &[Meeting],
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        if said == want {
            return Ok(Some(proof));
        }
        match meetings {
            [met] => {
                self.met_carried(said, proof, want, met, Tree::First, scope, facts)
            }
            // A part taken the other way round is carried by its own
            // meeting, each part apart, and the parts joined again.
            many if many.iter().any(|m| m.turned) => {
                self.carried_by_sentences(said, proof, want, many, scope, facts)
            }
            many if many.iter().any(|m| m.drops_identity()) => {
                self.tidied(&proof, said, want, scope, facts)
            }
            // Parts met with defines read out are carried whole, each define
            // read where the two still differ.
            many if many.iter().any(Meeting::reads_out) => {
                let read = Meeting {
                    first: many
                        .iter()
                        .flat_map(|m| m.read_out_changes(Tree::First))
                        .collect(),
                    second: many
                        .iter()
                        .flat_map(|m| m.read_out_changes(Tree::Second))
                        .collect(),
                    ..Meeting::default()
                };
                self.met_written_out(
                    said,
                    proof,
                    want,
                    &read,
                    Tree::First,
                    scope,
                    facts,
                )
            }
            _ => self.written_out_carried(said, proof, want, scope, facts),
        }
    }

    /// ( scope -> want ) from `proof` of `said`, carried as the checker
    /// recorded the two meet (`met`, `said` in the tree `said_in`): as it
    /// stands where the two are one; with identity elements dropped
    /// (`tidied`); turned back by its relation's own lemma, `x ≠ y` for
    /// `y ≠ x` (`turned_claim`); with places swapped by the notation's own
    /// swap, a segment's ends (`met_as`); and otherwise as one fact spelt
    /// otherwise, over other bound letters too (`turned_written_out`).
    /// None where the carry does not reach it.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::metamath) fn met_carried(
        &mut self,
        said: &Rpn,
        proof: Proof,
        want: &Rpn,
        met: &Meeting,
        said_in: Tree,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        if said == want {
            return Ok(Some(proof));
        }
        let carry = Carry {
            said,
            wanted: want,
            met,
            said_in,
        };
        if let Some(form) = self.noted_at_top(&carry) {
            return self.other_forms_crossed(
                form,
                &carry,
                proof,
                scope,
                facts,
                Self::met_carried,
            );
        }
        // Identities dropped and defines read out, both where the record
        // places them, are carried in one walk.
        if met.drops_identity() && met.reads_out() {
            // Turned first where the record met it turned, `d(1) = d(0) +
            // 2` for `2·0 + 2 = 2·1`.
            if met.turned {
                if let Some((turned, flip)) = self.turned_claim(said) {
                    let Sides { left, right } = self.equation_sides(said);
                    let proof = pf!(self.b; scope, left, right, proof, flip);
                    let unturned = Meeting {
                        turned: false,
                        ..met.clone()
                    };
                    return self.met_carried(
                        &turned, proof, want, &unturned, said_in, scope, facts,
                    );
                }
            }
            let (given, wanted) = (self.to_term(said), self.to_term(want));
            let reads = Reads::Met { met, said_in };
            let across = self.written_out_read(&given, &wanted, reads, scope, facts)?;
            return Ok(across
                .built()
                .map(|alike| pf!(self.b; scope, said, want, proof, alike, "mpbid")));
        }
        // Identities dropped, and turned where the record met it turned: the
        // whole claim, `2^1 − 1 = S(0)` for `S(0) = 2^(0 + 1) − 1`, tidied to
        // the wanted turned round and turned back by its relation's own
        // lemma; an equation inside it where it stands (`met_as`).
        if met.drops_identity() {
            if !met.turned {
                return self.tidied(&proof, said, want, scope, facts);
            }
            if met.turns.iter().all(Vec::is_empty) {
                if let Some((turned, flip)) = self.turned_claim(want) {
                    let tidied = self.tidied(&proof, said, &turned, scope, facts)?;
                    let Some(tidied) = tidied else {
                        return Ok(None);
                    };
                    let Sides { left, right } = self.equation_sides(&turned);
                    return Ok(Some(pf!(self.b; scope, left, right, tidied, flip)));
                }
            }
            return self.met_as(said, proof, want, met, said_in, scope, facts);
        }
        if met.turned && met.flips.is_empty() {
            if let Some((turned, flip)) = self.turned_claim(want) {
                if turned == *said {
                    let Sides { left, right } = self.equation_sides(&turned);
                    return Ok(Some(pf!(self.b; scope, left, right, proof, flip)));
                }
            }
        }
        if !met.flips.is_empty() {
            return self.met_as(said, proof, want, met, said_in, scope, facts);
        }
        // The two one claim as the page writes them: they differ by the
        // definitions the build writes out in one of them, and by bound
        // letters renamed, which the written-out comparison takes up to
        // renaming.
        self.turned_written_out(said, proof, want, met, said_in, scope, facts)
    }

    /// ( scope -> want ) from `proof` of `said`, turned round where the
    /// record says the two met turned (`met`), by the relation's own lemma
    /// or, an equation under a "for all" or a "there is", where it stands
    /// (`Row::Turned`); and the rest, letters renamed and definitions
    /// written out, as one claim but for the build's writing of it
    /// (`written_out_carried`), `said` in the tree `said_in`. None where the
    /// carry does not reach it.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::metamath) fn turned_written_out(
        &mut self,
        said: &Rpn,
        proof: Proof,
        want: &Rpn,
        met: &Meeting,
        said_in: Tree,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        if !met.turned {
            return self.met_written_out(said, proof, want, met, said_in, scope, facts);
        }
        if let Some((turned, flip)) = self.turned_claim(said) {
            let Sides { left, right } = self.equation_sides(said);
            let proof = pf!(self.b; scope, left, right, proof, flip);
            return self
                .met_written_out(&turned, proof, want, met, said_in, scope, facts);
        }
        // An equation turned under a "for all" or a "there is".
        let (given, wanted) = (self.to_term(said), self.to_term(want));
        Ok(self
            .met_equivalence(&given, &wanted, met, said_in, scope, facts)?
            .built()
            .map(|alike| pf!(self.b; scope, said, want, proof, alike, "mpbid")))
    }

    /// ( scope -> want ) from `proof` of `said`, the two met as `met` says
    /// but for how the build spells them: with each define or map the
    /// checker read out read at its argument where `met` records one
    /// (`Meeting::reads_out`, `written_out_read`), and each fact in its
    /// other form crossed where `met` reads one so
    /// (`Meeting::crosses_other_form`), `said` in the tree
    /// `said_in`, and otherwise by the build's spelling alone
    /// (`written_out_carried`). None where they differ otherwise.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::metamath) fn met_written_out(
        &mut self,
        said: &Rpn,
        proof: Proof,
        want: &Rpn,
        met: &Meeting,
        said_in: Tree,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        if said == want || !(met.reads_out() || met.crosses_other_form()) {
            return self.written_out_carried(said, proof, want, scope, facts);
        }
        let (given, wanted) = (self.to_term(said), self.to_term(want));
        let reads = Reads::Met { met, said_in };
        let across = self.written_out_read(&given, &wanted, reads, scope, facts)?;
        Ok(across
            .built()
            .map(|alike| pf!(self.b; scope, said, want, proof, alike, "mpbid")))
    }

    /// ( scope -> want ) from `proof` of `said`, the two one claim but for
    /// how the build spells them (`written_out_alike`). None where they
    /// differ otherwise.
    pub(in crate::metamath) fn written_out_carried(
        &mut self,
        said: &Rpn,
        proof: Proof,
        want: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        if said == want {
            return Ok(Some(proof));
        }
        let (given, wanted) = (self.to_term(said), self.to_term(want));
        let across = self.written_out_alike(&given, &wanted, scope, facts)?;
        Ok(across
            .built()
            .map(|alike| pf!(self.b; scope, said, want, proof, alike, "mpbid")))
    }

    /// The cases of a `cases` block joined into its claim over the "or" of
    /// each line it splits (`nested`).
    pub(super) fn close_cases(&mut self, block: &Block) -> Checked<(Rpn, Proof)> {
        let step = &block.owner;
        let scope = &block.outer;
        let parts: BTreeSet<usize> = block.parts.keys().copied().collect();
        let assumed_parts: BTreeSet<usize> = block.assumed.keys().copied().collect();
        if parts != assumed_parts {
            return Err(self.unreached(step.line, "a case of the block proves nothing"));
        }
        let claim = self.claim_of(&step.claim)?;
        let order: Vec<usize> = assumed_parts.into_iter().collect();
        // Each case's assumptions, one for each line split.
        let assumed: Vec<Vec<Assumed>> =
            order.iter().map(|p| block.assumed[p].clone()).collect();
        let mut read: Vec<Vec<Node>> = Vec::new();
        for case in &assumed {
            let mut nodes = Vec::new();
            for a in case {
                nodes.push(self.case_as_read(step, a)?);
            }
            read.push(nodes);
        }
        // The lines the cases split, where the checker recorded the "or" in
        // each (`CheckedTheorem::cases_from`).
        let Some(splits) = self.checked.cases_from.get(&step.just.line).cloned() else {
            return Err(self
                .unreached(step.line, "the checker recorded no line the cases split"));
        };
        // Each case assumes one side of each line, and the cases run
        // through every combination, the first line's sides varying
        // slowest (`CasesSplit::sides`): side i of line j is what case
        // i × (the combinations of the lines after j) assumes of it.
        let counts: Vec<usize> = splits.iter().map(|s| s.sides).collect();
        let total: usize = counts.iter().product();
        if splits.is_empty()
            || total != read.len()
            || read.iter().any(|a| a.len() != splits.len())
        {
            return Err(self.unreached(
                step.line,
                "the cases are not every combination of the sides the checker recorded",
            ));
        }
        let strides: Vec<usize> = (0..counts.len())
            .map(|j| counts[j + 1..].iter().product())
            .collect();
        // A case may end on the claim written another way, `x ≠ y` for
        // `y ≠ x`, as the checker reads it; it is carried to the claim.
        // A case is carried to the sides its lines' "or"s take, which the
        // cases are joined over (`case_carried`): an assumption the step
        // reads with an identity element dropped, x = 0 + 1 read as x = 1,
        // and one the record meets with its side spelt otherwise, 1 = x
        // where the side is x = 1 (`CasesSplit::met`).
        let mut said: Vec<Proof> = Vec::new();
        for (k, (p, written)) in order.iter().zip(&assumed).enumerate() {
            let Some(shown) = self.end_met(&block.parts[p], &claim)? else {
                return Err(self
                    .unreached(step.line, "a case does not end on the block's claim"));
            };
            let mut sides = Vec::new();
            for (j, stride) in strides.iter().enumerate() {
                let first = ((k / stride) % counts[j]) * stride;
                sides.push(self.term(&read[first][j])?);
            }
            let met: Vec<Option<Meeting>> = written
                .iter()
                .zip(&splits)
                .map(|(a, split)| split.met.get(&a.line).cloned())
                .collect();
            let shown = self.case_carried(
                step,
                scope,
                &block.outside,
                written,
                &sides,
                &met,
                shown,
                &claim,
            )?;
            said.push(shown);
        }
        let assumed = read;
        let mut ors = Vec::new();
        for (j, split) in splits.iter().enumerate() {
            let stride = strides[j];
            let sides: Vec<Node> = (0..counts[j])
                .map(|i| assumed[i * stride][j].clone())
                .collect();
            let proof = self.split_carried(block, split, &sides)?;
            let sides = self.terms(&sides)?;
            ors.push(SplitOr {
                said: joined_or(&sides),
                sides,
                proof,
            });
        }
        let proof = self.nested(step, scope, &ors, &said, &claim)?;
        Ok((claim, proof))
    }

    /// ( scope -> claim ) from a proof of it under each combination of a
    /// side of each line, in order, the first line's sides varying slowest,
    /// and the lines' "or"s under `scope`. The cases sharing a side A of
    /// the first line are joined under ( scope ∧ A ), the later lines'
    /// "or"s weakened there by `adantr`, and those are joined over the
    /// first line's "or" (`joined`).
    fn nested(
        &mut self,
        step: &Step,
        scope: &Rpn,
        ors: &[SplitOr],
        shown: &[Proof],
        claim: &Rpn,
    ) -> Checked<Proof> {
        let Some((head, rest)) = ors.split_first() else {
            return Err(self.unreached(step.line, "a split on no line"));
        };
        if rest.is_empty() {
            return self.joined(step, scope, &head.sides, shown, claim, &head.proof);
        }
        let m = shown.len() / head.sides.len();
        let mut each = Vec::new();
        for (i, side) in head.sides.iter().enumerate() {
            let under = t!(scope, side, "wa");
            let mut weakened = Vec::new();
            for line in rest {
                let proof = self.b.ap(
                    "adantr",
                    &binds! {"ph" => scope, "ps" => &line.said, "ch" => side},
                    &[&line.proof],
                );
                weakened.push(SplitOr {
                    proof,
                    ..line.clone()
                });
            }
            let cases = &shown[i * m..(i + 1) * m];
            each.push(self.nested(step, &under, &weakened, cases, claim)?);
        }
        self.joined(step, scope, &head.sides, &each, claim, &head.proof)
    }

    /// Each node read as a term.
    fn terms(&mut self, nodes: &[Node]) -> Checked<Vec<Rpn>> {
        nodes.iter().map(|n| self.term(n)).collect()
    }

    /// ( scope -> claim ) from one proof ( ( scope ∧ side ) -> claim ) for
    /// each side, in order, and `disjunction`, ( scope -> the sides joined
    /// by "or" from the left ): `jaodan` makes one case of the first two
    /// over their disjunction, and so on down, and `mpjaodan` closes on the
    /// last.
    fn joined(
        &mut self,
        step: &Step,
        scope: &Rpn,
        sides: &[Rpn],
        shown: &[Proof],
        claim: &Rpn,
        disjunction: &Proof,
    ) -> Checked<Proof> {
        if sides.len() < 2 || sides.len() != shown.len() {
            return Err(self.unreached(step.line, "a split into fewer than two cases"));
        }
        let mut which = sides[0].clone();
        let mut proof = shown[0].clone();
        let last = sides.len() - 1;
        for (one, case) in sides[1..last].iter().zip(&shown[1..last]) {
            proof = self.b.ap(
                "jaodan",
                &binds! {"ph" => scope, "ps" => &which, "ch" => claim, "th" => one},
                &[&proof, case],
            );
            which = t!(which, one, "wo");
        }
        Ok(self.b.ap(
            "mpjaodan",
            &binds! {"ph" => scope, "ps" => &which, "ch" => claim, "th" => &sides[last]},
            &[&proof, &shown[last], disjunction],
        ))
    }

    /// ( scope -> the cases' sides of one line joined by "or" from the
    /// left ), from the line where the checker recorded the "or"
    /// (`CasesSplit::at`): its sentence, or that sentence read at a
    /// block's letter.
    fn split_carried(
        &mut self,
        block: &Block,
        split: &record::CasesSplit,
        sides: &[Node],
    ) -> Checked<Proof> {
        let step = &block.owner;
        let scope = &block.outer;
        let terms = self.terms(sides)?;
        let wanted = joined_or(&terms);
        let lines = self.lines.clone();
        let Some((split_said, held)) =
            self.line_fact(&split.at, scope, &block.outside, &lines)?
        else {
            return Err(self.unreached(
                step.line,
                "the line the checker recorded the cases split does not say it",
            ));
        };
        // A case may write its disjunct another way, `0 = b(k)` for
        // `b(k) = 0`, as the record's meeting says (`CasesSplit::meeting`,
        // the cases' disjunction its first tree and the line its second);
        // the line is carried across to the cases' spelling by it.
        let outside = self.in_hand(&block.outside);
        let carried = match split.meeting.turns.is_empty() {
            true => self.met_carried(
                &split_said,
                held,
                &wanted,
                &split.meeting,
                Tree::Second,
                scope,
                &outside,
            )?,
            false => self.turned_cases_carried(
                &split_said,
                held,
                &wanted,
                sides,
                &split.meeting,
                scope,
                &outside,
            )?,
        };
        let Some(disjunction) = carried else {
            return Err(self.unreached(
                step.line,
                "the line the cases split does not meet the cases as the checker recorded",
            ));
        };
        Ok(disjunction)
    }

    /// Induction closes with the lemma for the set it runs over. It wants the
    /// claim's statement five ways and the text writes three of them, so the
    /// statement is read as a function of the letter and instantiated, and
    /// each instance is tied to the general one by congruence.
    ///
    /// The claim is "for all k ∈ X, P(k)". The base part ends on P at the
    /// start; the step part fixes k, assumes P(k) and ends on P(k + 1), which
    /// is the lemma's step as it asks it, `((ph ∧ k ∈ X) ∧ P(k)) → P(k + 1)`.
    /// The lemma is applied at the step part's k, and `ralrimiva` says it of
    /// every k.
    pub(super) fn close_induction(&mut self, block: &Block) -> Checked<(Rpn, Proof)> {
        let step = &block.owner;
        let scope = &block.outer;
        // A base part and a step part, as the checker holds.
        let base_end = block
            .parts
            .get(&0)
            .expect("an induction's base part")
            .clone();
        let step_end = block
            .parts
            .get(&1)
            .expect("an induction's step part")
            .clone();
        let under = step_end.scope.clone();
        let name = block.over.clone().unwrap_or_default();
        let general = t!(block.base.clone().unwrap_or_default(), "cv");
        let Some(variable) = block.variable.clone() else {
            return Err(self.unreached(
                step.line,
                format!("the step part of the induction does not fix {name}"),
            ));
        };
        let claim = self.claim_of(&step.claim)?;
        let over = self.rpn(&self.to_term(&claim).children()[2]);
        // Over the parts of a set X, `gfinind` closes it from ∅ and Y ∪ {a};
        // over numbers, the set's lemma from its first element and k + 1.
        let parent = self.parts_over(&over);
        let (lemma, start, next_one) = match (&parent, &block.added) {
            (Some(_), Some(added)) => (
                "gfinind",
                t!("c0"),
                t!(variable, "cv", added, "cv", "csn", "cun"),
            ),
            (Some(_), None) => {
                return Err(self.unreached(
                    step.line,
                    "the step part of the induction adds no member",
                ));
            }
            (None, _) => {
                let Some((lemma, begins)) =
                    lookup(rules::INDUCTION, over.alone().unwrap_or_default())
                else {
                    return Err(self.unreached(
                        step.line,
                        format!("nothing here inducts over {}", self.render(&over)),
                    ));
                };
                // The start the page writes is the set's first element, as
                // the checker holds (`check_induction_runs`).
                (lemma, t!(begins), t!(variable, "cv", "c1", "caddc", "co"))
            }
        };
        let written = step.claim.clone();
        // The statement after "for all k ∈ X,", with k the general name.
        let pattern = self.names_kept(|me| -> Checked<Node> {
            me.names.insert(name.clone(), general.clone());
            let node = me.claim_node(&written)?;
            me.freeze(&node.children()[2])
        })?;
        // The lemma is applied at the claim's own letter, which `nn0indd`
        // keeps apart only from its x, and `ralrimiva` then gives the claim as
        // written. The step part's letter is the lemma's y.
        // A hypothesis binding the claim's letter, "for all m ∈ ℕ₀, m ≥ 0",
        // keeps it out of `ralrimiva`'s reach, so the claim is proved over a
        // letter of its own and read back as written.
        let written_bound = self.rpn(&self.to_term(&claim).children()[1]);
        let apart = if written_bound.alone().is_some_and(|b| scope.has(b)) {
            let whole_claim = self.to_term(&claim);
            let Some(letter) = self.unheld(&[&self.to_term(scope), &whole_claim])
            else {
                return Err(self.defect(
                    step.line,
                    "no letter left to prove the induction's claim apart from what the theorem assumes",
                ));
            };
            let var = self
                .sig(written_bound.alone().unwrap_or_default())
                .statement[1];
            let moved = Binding::from([(var, letter)]);
            Some(self.rpn(&whole_claim.substitute(&moved)))
        } else {
            None
        };
        let target = apart.clone().unwrap_or_else(|| claim.clone());
        let bound = self.rpn(&self.to_term(&target).children()[1]);
        if bound.alone().is_some_and(|b| scope.has(b)) {
            return Err(self.defect(
                step.line,
                format!(
                    "the induction's letter {name} is used in what the theorem assumes"
                ),
            ));
        }
        let named = t!(bound, "cv");
        let shapes = [start.clone(), t!(variable, "cv"), next_one, named.clone()];
        let mut instances = Vec::new();
        let mut ties = Vec::new();
        for value in &shapes {
            let here = t!(general, value, "wceq");
            let identity = pf!(self.b; here, "id");
            match self.rewrite(&pattern, &general, value, &here, &identity)? {
                Built((built, proof)) => {
                    instances.push(built);
                    ties.push(proof);
                }
                Declined(d) => {
                    return Err(self.defect(
                        step.line,
                        format!(
                            "the claim is not about the induction variable: {}",
                            self.say(&d)
                        ),
                    ));
                }
            }
        }
        let (claimed, held, reached, whole) = (
            instances[0].clone(),
            instances[1].clone(),
            instances[2].clone(),
            instances[3].clone(),
        );
        let body = self.term(&pattern)?;
        // The step part's scope is the block's with k ∈ X and the induction
        // hypothesis conjoined, in that order, which is the antecedent the
        // lemma asks its step under.
        // Over the parts of X it ends with the member added, a ∈ X ∖ Y.
        let member = t!(variable, "cv", over, "wcel");
        let mut asked = t!(t!(scope, member, "wa"), held, "wa");
        if let (Some(parent), Some(added)) = (&parent, &block.added) {
            let outside = t!(added, "cv", parent, variable, "cv", "cdif", "wcel");
            asked = t!(asked, outside, "wa");
        }
        if under != asked {
            return Err(self.unreached(
                step.line,
                "the step part does not assume the claim's statement at its letter",
            ));
        }
        // Each part ends on its instance as the text writes it, which may
        // rename a bound letter or leave out an identity element (`SYNTAX.md`).
        // What an identity element asks, x ∈ ℂ, is answered from what the
        // induction's own lines name and nothing else in scope.
        let allowed = Some(self.named(step, true));
        let base =
            self.resting_on(allowed.clone(), |me| me.end_met(&base_end, &claimed))?;
        let stepped = self.resting_on(allowed, |me| me.end_met(&step_end, &reached))?;
        let Some(stepped) = stepped else {
            return Err(
                self.defect(step.line, "the step does not reach the next instance")
            );
        };
        let Some(base) = base else {
            return Err(
                self.defect(step.line, "the base does not reach the first instance")
            );
        };
        // `( ( scope ∧ k ∈ X ) → P(k) )`, and so P of every k in X.
        let run = match (&parent, &block.added) {
            (Some(parent), Some(added)) => {
                let finite = t!(parent, "cfn", "wcel");
                let known = self.supplied(Some(step), scope, &block.outside)?;
                let Some(finite) = self.held(&known, &finite, scope)? else {
                    return Err(self.defect(
                        step.line,
                        format!(
                            "nothing the induction's requires lines say gives {}",
                            self.render(&finite)
                        ),
                    ));
                };
                let x = t!(block.base.clone().unwrap_or_default());
                self.b.ap(
                    lemma,
                    &binds! {"ph" => scope, "ps" => &body, "ch" => &claimed,
                    "th" => &held, "ta" => &reached, "et" => &whole, "x" => &x,
                    "y" => &t!(variable), "z" => &t!(added), "w" => &bound,
                    "A" => parent},
                    &[
                        &ties[0], &ties[1], &ties[2], &ties[3], &base, &stepped,
                        &finite,
                    ],
                )
            }
            _ => {
                let mut all: Vec<crate::metamath::spell::Part> = Vec::new();
                let pieces = [
                    scope.clone(),
                    body,
                    claimed,
                    held,
                    reached,
                    whole.clone(),
                    t!(block.base.clone().unwrap_or_default()),
                    t!(variable),
                    named,
                ];
                all.extend(pieces.iter().map(|p| metamath::part(p)));
                all.extend(ties.iter().map(|p| metamath::part(p)));
                all.push(metamath::part(&base));
                all.push(metamath::part(&stepped));
                all.push(metamath::part(lemma));
                self.b.proof(&all)
            }
        };
        let every = t!(whole, bound, over, "wral");
        if every != target {
            return Err(self.defect(
                step.line,
                "the induction does not reach its claim over the claim's letter",
            ));
        }
        let proved = pf!(self.b; scope, whole, bound, over, run, "ralrimiva");
        let Some(apart) = apart else {
            return Ok((claim, proved));
        };
        let Some(back) = self.renaming(&self.to_term(&apart), &self.to_term(&claim))?
        else {
            return Err(self.defect(
                step.line,
                "the claim proved apart does not read back as the claim",
            ));
        };
        let carried = self.b.ap(
            "sylib",
            &binds! {"ph" => scope, "ps" => &apart, "ch" => &claim},
            &[&proved, &back],
        );
        Ok((claim, carried))
    }
}

/// One line a `cases` block splits, as `Elaborator::nested` joins its cases
/// over it.
#[derive(Clone)]
struct SplitOr {
    /// The sides the cases take, in order.
    sides: Vec<Rpn>,
    /// The sides joined by "or" from the left (`joined_or`).
    said: Rpn,
    /// ( scope -> said ), under the scope it is joined at.
    proof: Proof,
}

/// The sides joined by "or" from the left, ( ( A ∨ B ) ∨ C ), as `jaodan`
/// and `mpjaodan` join cases.
fn joined_or(sides: &[Rpn]) -> Rpn {
    let mut which = sides[0].clone();
    for one in &sides[1..] {
        which = t!(which, one, "wo");
    }
    which
}
