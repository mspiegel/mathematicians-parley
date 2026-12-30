//! Unfolding definitions and hypotheses.

use std::mem;
use std::slice;

use super::running::Folded;
use super::*;
use crate::checker::record::{
    ConditionBy, First, HeldByLines, InDomain, MatrixPointwise, ObtainedPart, OrSide,
    Pointwise, Shown, ShownPart, Sign, SubsetLine, Supplied, SuppliedPart, Unfolded,
};
use crate::citing::{HypothesisAt, Implication};
use crate::corpus::records::LemmaReading;
use crate::formula::{page, Sort};
use crate::matching::{substitute_apart_by, Meeting, Tree};
use crate::metamath::calculators::{RecordedTerms, SpaceHeld, TermsBy};
use crate::metamath::cited::Subset;
use crate::metamath::matcher::{Held, ItemFact, Reads, RecordedHypotheses};
use crate::metamath::provenance::MEMBERSHIP as SAID_ONCE;
use crate::metamath::reading::structure_of;
use crate::metamath::tables::{self, Row};
use crate::notations::{APPLICATION, FOR_ALL, PROPERTY_OF};
use crate::rules::System;
use crate::sorts::introduction::Entries;

/// A codomain inside the one a function's type is wanted into, and what
/// puts it there (`Elaborator::type_widened`).
struct Narrower {
    codomain: Rpn,
    inclusion: Inclusion,
}

/// What puts a narrower codomain inside a wider one.
enum Inclusion {
    /// A number system inside another, by the lemma `rules::INSIDE` names.
    Systems(&'static str),
    /// The real matrices over these indices inside the complex ones
    /// (`gmrcmapss`).
    RealMatrices(Rpn),
}

/// A square real matrix term held under a scope
/// (`Elaborator::real_matrix_held`).
pub(in crate::metamath) struct HeldMatrix {
    /// ( scope -> M e. space ).
    pub proof: Proof,
    /// `( RR ^m ( ( 1 ... n ) X. ( 1 ... n ) ) )`.
    pub space: Rpn,
    /// n, the number of its rows and of its columns.
    pub size: Rpn,
}

/// The real n × n matrices, `( RR ^m ( ( 1 ... n ) X. ( 1 ... n ) ) )`.
fn real_square_space(size: &Rpn) -> Rpn {
    let range = t!("c1", size, "cfz", "co");
    t!("cr", &range, &range, "cxp", "cmap", "co")
}

/// A rule as a map (`Elaborator::rule_map`): the map, and its letter,
/// domain and term as the kernel spells them.
pub(in crate::metamath) struct RuleMap {
    pub map: Rpn,
    pub letter: Term,
    pub domain: Term,
    pub body: Term,
}

/// A rule's letter fixed in its domain (`Elaborator::rule_letter_within`): the
/// letter, the domain, and the scope that fixes the one in the other.
#[derive(Clone, Copy)]
pub(in crate::metamath) struct LetterAt<'a> {
    pub letter: &'a Rpn,
    pub set: &'a Rpn,
    pub inner: &'a Rpn,
}

/// A rule's term held in the codomain of a cited function's type at every
/// point of its domain, as the checker recorded it: in a number system by
/// the one membership rule (`SuppliedBy::Pointwise`), or in a set of
/// matrices by the matrix rule (`SuppliedBy::MatrixPointwise`).
#[derive(Clone, Copy)]
pub(in crate::metamath) enum RuleHeld<'r> {
    Numbers(&'r Pointwise),
    Matrices(&'r MatrixPointwise),
}

impl RuleHeld<'_> {
    fn letter(&self) -> &str {
        match self {
            RuleHeld::Numbers(rule) => &rule.letter,
            RuleHeld::Matrices(rule) => &rule.letter,
        }
    }

    fn term(&self) -> &Node {
        match self {
            RuleHeld::Numbers(rule) => &rule.term,
            RuleHeld::Matrices(rule) => &rule.term,
        }
    }

    fn domain(&self) -> &Node {
        match self {
            RuleHeld::Numbers(rule) => &rule.domain,
            RuleHeld::Matrices(rule) => &rule.domain,
        }
    }
}

/// A cited function's type whose function is a rule, as set.mm asks it
/// both ways (`Elaborator::derived_membership_of_rule`).
pub(in crate::metamath) struct RuleTyped {
    /// A. x e. D e e. S: the rule's term at every point of the domain.
    pub each: Rpn,
    /// Its proof under the scope.
    pub every: Proof,
    /// ( x e. D |-> e ) : D --> S: the rule as a map.
    pub map_type: Rpn,
    /// Its proof under the scope.
    pub typed: Proof,
}

/// One part of a definition's right side as the page reads it, shown as
/// the checker recorded it (`unfolded_proof`).
struct ShownPiece {
    term: Rpn,
    proof: Proof,
    /// For a fact a line supplies, its record (`Unfolded::Fact`), from which
    /// it is shown at the lemma's place in the lemma's letters
    /// (`assembled`). None for a "there is" shown at its witness.
    record: Option<Supplied>,
}

/// What the checker recorded as supplying a fact (`Supplied`), with the
/// values its hypothesis is read at: the citation's (`binding_with_written`)
/// or an exhibit's. The hypothesis at those values and the line's fact are
/// the two trees its meeting is of (`Supplied::meeting`), whose places a
/// carry follows.
#[derive(Clone, Copy)]
pub(in crate::metamath) struct RecordedSupply<'r> {
    pub supplied: &'r Supplied,
    pub values: &'r NodeBinding,
}

/// The two trees a recorded meeting is of, as the record gives them: the
/// one `said`, the fact a proof is in hand for, is the meeting's `said_in`
/// tree, and `wanted` is the other (`carried_at_places`).
pub(in crate::metamath) struct PlacedTrees {
    pub(in crate::metamath) said: Node,
    pub(in crate::metamath) wanted: Node,
    pub(in crate::metamath) said_in: Tree,
}

/// One carry between a term the build writes and a tree of a meeting
/// (`carried_in_tree`): the fact in hand, the one wanted, and the tree of
/// the meeting whose read-outs one of them has made.
struct CarriedIn<'t> {
    said: &'t Rpn,
    want: &'t Rpn,
    tree: Tree,
}

/// The side of a substitution's equation put for the other, the term that
/// stands in the line and the term put in its place
/// (`SubstitutionPlaces::turned`).
#[derive(Clone, Copy)]
pub(super) struct PutFor<'t> {
    pub(super) was: &'t Rpn,
    pub(super) now: &'t Rpn,
}

/// An equation put in at every place of a term, as `put_held` makes it.
struct PutHeld {
    /// The term with the equation put in, identity elements it makes kept.
    made: Term,
    /// `made` in reverse Polish.
    literal: Rpn,
    /// ( scope -> start = made ), or the same as a biconditional where the
    /// term is a formula: the equation alone carrying the term across.
    proof: Proof,
}

impl<'a> Elaborator<'a> {
    /// A hypothesis of the theorem as its one sentence reads in the proof,
    /// carried from the hypothesis as it is held. Where the theorem is
    /// stated over a define, the hypothesis is held written out, as the
    /// statement says it, while the steps speak of the name (`METAMATH.md`,
    /// a definition from outside the theorem); `written_out_alike` carries
    /// one to the other, reading the name as its rule where the facts put
    /// each argument in the define's domain. The step reads the defines the hypothesis
    /// names without citing them, as a step citing a theorem stated over them
    /// does (`sorts::stated_over`), and rests on them so (`named`). A decline
    /// where the two are one term, the line says several sentences, or the
    /// facts do not carry it.
    pub(super) fn hypothesis_by_its_names(
        &mut self,
        label: &str,
        lines: &Lines,
        held: &Proof,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Line>> {
        let (Some(line), Some(as_held)) =
            (lines.get(label), self.line_written(label, lines))
        else {
            return Ok(Route::no("the label names no line"));
        };
        let sentences = self.line_sentences(label, lines);
        let [sentence] = sentences.as_slice() else {
            return Ok(Route::no("the line says several sentences"));
        };
        let named = self.term(sentence)?;
        if named == as_held.claim {
            return Ok(Route::no("the line is held as it reads"));
        }
        // The domains are the step's requires lines' to say, laid over the
        // scope's facts as an identity law's operand is (`identity_law`).
        let written = Facts::new();
        for (k, w) in self.written.entries() {
            if let Some(lifted) = self.lifted_to(&k, &w.proof, &w.at, scope) {
                self.know(&written, k, lifted);
            }
        }
        let offered = facts.with(&written);
        let kept = self.resting.clone();
        let over = self.hypothesis_defines(label);
        if let Some(allowed) = &mut self.resting {
            allowed.extend(over);
        }
        let offered = self.in_hand(&offered);
        // The statement means its defines written out
        // (`CheckedTheorem::statement_definitions`), so the two differ only
        // where the hypothesis reads one at its argument.
        let alike = self.written_out_read(
            &self.to_term(&as_held.claim),
            &self.to_term(&named),
            Reads::Statement,
            scope,
            &offered,
        );
        self.resting = kept;
        let alike = take!(alike?);
        let proof = pf!(self.b; scope, as_held.claim, named, held, alike, "mpbid");
        Ok(Built(line.restated(named, proof)))
    }

    /// ( scope -> start = other ), where `other` is `start` with the
    /// equation put in and an identity element it makes left out:
    /// C(0, 0)·x^0 with C(0, 0) = 1 put in is 1·x^0, written x^0
    /// (`substituted_tidied` for a line put into).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn replaced_tidied(
        &mut self,
        start: &Rpn,
        other: &Rpn,
        put: PutFor<'_>,
        scope: &Rpn,
        equation: &Facts,
        facts: &Facts,
        step: &Step,
    ) -> Checked<Option<Proof>> {
        let Some(held) = self.put_held(start, other, put, scope, equation, step)?
        else {
            return Ok(None);
        };
        let Built(across) = self.congruence(
            &held.made,
            &self.to_term(other),
            scope,
            facts,
            None,
            &Leaf::Rows(vec![super::super::tables::Row::Identity]),
        )?
        else {
            return Ok(None);
        };
        Ok(Some(self.chained(
            scope,
            &[
                ChainLink {
                    from: self.to_term(start),
                    to: held.made.clone(),
                    proof: held.proof,
                },
                ChainLink {
                    from: held.made,
                    to: self.to_term(other),
                    proof: across,
                },
            ],
        )))
    }

    /// The equation `put` put in at every place of `start`, and the
    /// congruence carrying `start` across to what that makes by the equation
    /// alone (`Row::Held`): the first half of `replaced_tidied` and
    /// `substituted_tidied`. None where putting it in changes nothing, makes
    /// something other than `goal` once identity elements are dropped from
    /// both, or the congruence is not reached.
    fn put_held(
        &mut self,
        start: &Rpn,
        goal: &Rpn,
        put: PutFor<'_>,
        scope: &Rpn,
        equation: &Facts,
        step: &Step,
    ) -> Checked<Option<PutHeld>> {
        let bare =
            |me: &Self, rpn: &Rpn| me.rpn(&me.without_identities(&me.to_term(rpn)));
        let goal = bare(self, goal);
        let now_term = self.to_term(put.now);
        let made = self.replaced(&self.to_term(start), put.was, &now_term);
        let literal = self.rpn(&made);
        if literal == *start || bare(self, &literal) != goal {
            return Ok(None);
        }
        let Built(proof) = self.congruence(
            &self.to_term(start),
            &made,
            scope,
            equation,
            Some(step),
            &Leaf::Rows(vec![super::super::tables::Row::Held]),
        )?
        else {
            return Ok(None);
        };
        Ok(Some(PutHeld {
            made,
            literal,
            proof,
        }))
    }

    /// A substitution whose claim leaves out an identity element it makes
    /// (`SYNTAX.md`): p(a) = 0 put into p(x) = (x − a)·q(x) + p(a) makes
    /// p(x) = (x − a)·q(x) + 0, and the claim says p(x) = (x − a)·q(x). The
    /// equation is put in at every place, that line is reached by the
    /// equation alone as any substitution is, and it is carried to the claim
    /// by dropping its identity elements (`tidied`). None where the two
    /// differ in anything else.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn substituted_tidied(
        &mut self,
        start: &Rpn,
        aim: &Rpn,
        given: &Proof,
        put: PutFor<'_>,
        scope: &Rpn,
        equation: &Facts,
        facts: &Facts,
        step: &Step,
    ) -> Checked<Option<Proof>> {
        let Some(held) = self.put_held(start, aim, put, scope, equation, step)? else {
            return Ok(None);
        };
        let PutHeld { literal, proof, .. } = held;
        let reached = pf!(self.b; scope, start, literal, given, proof, "mpbid");
        self.tidied(&reached, &literal, aim, scope, facts)
    }

    /// A definition whose right side is not an existence claim, read the way
    /// the text reads it: right to left.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn one_equivalent(
        &mut self,
        lemma: &str,
        step: &Step,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Route<Proof>> {
        let mut whole = self.statement(lemma);
        while whole.label() == Some("wi") {
            whole = whole.children()[1].clone();
        }
        // An equation claimed the other way round than the definition says
        // it, `1 = (a | p)`, is reached as the definition has it and turned.
        let turned = self.citation_read(step).is_some_and(|c| {
            c.meetings
                .iter()
                .flatten()
                .any(|m| m.turns.iter().any(Vec::is_empty))
        });
        if turned && !self.faces(&whole, term) {
            if let Some((as_said, _)) = self.turned_claim(term) {
                if self.faces(&whole, &as_said) {
                    let made = take!(self
                        .one_equivalent(lemma, step, &as_said, scope, facts, lines)?);
                    let Some(back) = self.turned_proof(scope, &as_said, made) else {
                        return Err(self.unreached(
                            step.line,
                            "an equation turned round does not turn back",
                        ));
                    };
                    return Ok(Built(back.proof));
                }
            }
        }
        // A claim the lemma's left side fits only as the standard form reads
        // it is reached at the lemma's own instance and carried by `same`.
        let binding = if whole.label() == Some("wb") {
            let variables = names_of(&whole);
            self.fits_as(&whole.children()[0], &self.to_term(term), &variables, None)
        } else {
            None
        };
        let instance = match &binding {
            Some(b) => self.rpn(&whole.children()[0].substitute(b)),
            None => term.clone(),
        };
        if instance != *term {
            let made = take!(
                self.one_equivalent(lemma, step, &instance, scope, facts, lines)?
            );
            let held = self.known_implied(Some(step), scope, facts)?;
            // The claim names the defines the lemma's instance has written
            // out, as the checker read the reason (`defines_read`).
            let alike = take!(self.written_out_read(
                &self.to_term(&instance),
                &self.to_term(term),
                Reads::Reason { side: Tree::Second },
                scope,
                &held,
            )?);
            return Ok(Built(
                pf!(self.b; scope, instance, term, made, alike, "mpbid"),
            ));
        }
        // What a lemma's right side says beyond what its left fixes comes
        // from the facts the checker read the folding from, each as its line
        // states it where the record places it (`Cited::firsts`).
        let firsts: Vec<First> = self
            .citation_read(step)
            .map(|c| c.firsts.iter().flatten().cloned().collect())
            .unwrap_or_default();
        let mut said: Option<Rpn> = None;
        for first in &firsts {
            let SuppliedBy::Line(at) = &first.by else {
                continue;
            };
            if let Some((fact, _)) = self.line_fact(at, scope, facts, lines)? {
                said = Some(match said {
                    None => fact,
                    Some(before) => t!(before, fact, "wa"),
                });
            }
        }
        let identities = firsts
            .iter()
            .any(|f| f.meeting.as_ref().is_some_and(Meeting::drops_identity));
        let hint = said.map(|facts| Folded { facts, identities });
        // The right side is what the step supplies, and not whatever the
        // scope would give; and what the lemma asks is asked of the same,
        // its requires lines included, as where a definition unfolds.
        let known = self.known_implied(Some(step), scope, facts)?;
        let (says, right) = take!(self.unfolding(
            step,
            lemma,
            term,
            None,
            None,
            None,
            scope,
            &known,
            hint.as_ref()
        )?);
        // The right side's parts as the page reads them, each shown as the
        // checker recorded it shown (`Cited::unfolded`), put together in the
        // lemma's grouping and spelling of them.
        let pieces = take!(self.unfolded_proof(step, scope, &known)?);
        let mut next = 0;
        let assembled =
            self.assembled(step, &right, &pieces, &mut next, scope, &known)?;
        let Some(under) = assembled.filter(|_| next == pieces.len()) else {
            return Ok(self.no(
                "the parts the checker recorded do not make the lemma's {}",
                &[&right],
            ));
        };
        Ok(Built(
            pf!(self.b; scope, term, right, under, says, "mpbird"),
        ))
    }

    /// Whether the left side of the biconditional `whole` states `term` as
    /// it stands, at some values of the lemma's variables.
    fn faces(&self, whole: &Term, term: &Rpn) -> bool {
        whole.label() == Some("wb")
            && fit(
                &whole.children()[0],
                &self.to_term(term),
                &Binding::new(),
                &names_of(whole),
            )
            .is_some()
    }

    /// The parts of the right side of the definition a step folds, as the
    /// page reads it at the citation's values and the checker took it apart
    /// (`citing::conjuncts`), in order, each with its proof, shown as the
    /// checker recorded it (`Cited::unfolded`): a fact from what supplies
    /// it, a "there is" at the witness it was unfolded at
    /// (`unfolded_witness`).
    fn unfolded_proof(
        &mut self,
        step: &Step,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Vec<ShownPiece>>> {
        let Some(cited) = self.citation_read(step).cloned() else {
            return Err(self.unreached(
                step.line,
                "the checker recorded no reading of this citation",
            ));
        };
        let unfolded = cited
            .unfolded
            .iter()
            .enumerate()
            .find_map(|(k, u)| u.as_ref().map(|parts| (k, parts.clone())));
        let Some((k, parts)) = unfolded else {
            return Err(self.unreached(
                step.line,
                "the checker recorded no unfolding of the right side",
            ));
        };
        // The right side's parts as the checker took it apart: its tree at
        // the citation's values, split as `citing::conjuncts` splits it.
        let sentence = cited.concluded[k].sentence;
        let read = self.reading_node(step, &cited, sentence, citing::Way::AsWritten)?;
        let [_, right] = read.children() else {
            return Err(self.unreached(
                step.line,
                "the checker read backwards a sentence that is no ↔",
            ));
        };
        let library = self.item_library();
        let binding: NodeBinding = cited.binding_with_written().into_iter().collect();
        let right = filled(right, &binding, &library.ctx);
        let mut asked = Vec::new();
        for piece in citing::conjuncts(&right, &library) {
            let read = self.read_apart(step, &piece)?;
            asked.push(self.rpn(&read));
        }
        if asked.len() != parts.len() {
            return Err(self.unreached(
                step.line,
                "the checker recorded another number of parts than the right side joins",
            ));
        }
        // A fact is met as the record says its supplier met it, and read at
        // no item's values: the right side is the citation's already.
        let values = NodeBinding::new();
        let mut shown = Vec::new();
        for (part, piece) in parts.iter().zip(&asked) {
            let mut record = None;
            let proof = match part {
                Unfolded::Fact { fact, by, meeting } => {
                    let supplied = Supplied {
                        want: fact.clone(),
                        by: by.clone(),
                        at: None,
                        meeting: meeting.as_deref().cloned(),
                        met_trees: None,
                        narrowed: None,
                        witnesses: Vec::new(),
                    };
                    record = Some(supplied.clone());
                    // Read apart from the step's names, as a hypothesis is
                    // (`recorded_hypotheses`), so that its bound letter is
                    // spelt with a variable no name holds.
                    let read = self.read_apart(step, fact)?;
                    let wanted = self.rpn(&read);
                    let recorded = RecordedSupply {
                        supplied: &supplied,
                        values: &values,
                    };
                    let Some(p) = self.supplied_proof(
                        step,
                        by,
                        Some(recorded),
                        &wanted,
                        scope,
                        facts,
                    )?
                    else {
                        return Ok(self.no(
                            "what the checker recorded as supplying {} does not give it",
                            &[&wanted],
                        ));
                    };
                    if wanted == *piece {
                        p
                    } else {
                        let carried = self
                            .carried_to(step, &wanted, &p, piece, None, scope, facts)?;
                        let Some(c) = carried else {
                            return Ok(self.no(
                                "the recorded fact {} does not carry to {}",
                                &[&wanted, piece],
                            ));
                        };
                        c
                    }
                }
                Unfolded::Witness { .. } => take!(self.unfolded_witness(
                    step,
                    slice::from_ref(part),
                    &self.to_term(piece),
                    false,
                    scope,
                    facts,
                )?),
            };
            shown.push(ShownPiece {
                term: piece.clone(),
                proof,
                record,
            });
        }
        Ok(Built(shown))
    }

    /// ( scope -> target ) for the lemma's right side, built in its own
    /// grouping of "and"s (`jca`, `3jca`) from `pieces`, the parts the
    /// checker took the page's right side apart into, in order from
    /// `next`: each place a piece fills taken as it stands where the lemma
    /// spells it alike; where it spells it otherwise, one whose line leaves
    /// an identity element out, as the lemma then does, shown at the
    /// lemma's place from its supplier as the record says the two met, and
    /// any other carried by `same`. None where the pieces do not fill it.
    #[allow(clippy::too_many_arguments)]
    fn assembled(
        &mut self,
        step: &Step,
        target: &Rpn,
        pieces: &[ShownPiece],
        next: &mut usize,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        if let Some(piece) = pieces.get(*next).filter(|p| p.term == *target) {
            *next += 1;
            return Ok(Some(piece.proof.clone()));
        }
        let node = self.to_term(target);
        match (node.label(), node.children()) {
            (Some("wa"), [left, right]) => {
                let (left, right) = (self.rpn(left), self.rpn(right));
                let Some(l) =
                    self.assembled(step, &left, pieces, next, scope, facts)?
                else {
                    return Ok(None);
                };
                let Some(r) =
                    self.assembled(step, &right, pieces, next, scope, facts)?
                else {
                    return Ok(None);
                };
                Ok(Some(pf!(self.b; scope, left, right, l, r, "jca")))
            }
            (Some("w3a"), [a, b, c]) => {
                let (a, b, c) = (self.rpn(a), self.rpn(b), self.rpn(c));
                let mut made = Vec::new();
                for one in [&a, &b, &c] {
                    let Some(p) =
                        self.assembled(step, one, pieces, next, scope, facts)?
                    else {
                        return Ok(None);
                    };
                    made.push(p);
                }
                Ok(Some(self.b.ap(
                    "3jca",
                    &binds! {"ph" => scope, "ps" => &a, "ch" => &b, "th" => &c},
                    &[&made[0], &made[1], &made[2]],
                )))
            }
            _ => {
                let Some(piece) = pieces.get(*next) else {
                    return Ok(None);
                };
                *next += 1;
                let (term, proof) = (piece.term.clone(), piece.proof.clone());
                // A fact a line supplies is shown at the lemma's place from
                // the line, in the letters the lemma took from it, as the
                // record says the two met: the identity elements the line
                // leaves out put back where the place keeps them, |a(n) − 0|
                // for |a(n)|, and left out where it leaves them out too.
                let keeps = self.rpn(&self.without_identities(&node)) != *target;
                if let Some(record) = &piece.record {
                    let supplied = match keeps {
                        true => record.clone(),
                        false => Supplied {
                            meeting: record
                                .meeting
                                .as_ref()
                                .map(|m| m.clone().without_drops()),
                            ..record.clone()
                        },
                    };
                    let values = NodeBinding::new();
                    let recorded = RecordedSupply {
                        supplied: &supplied,
                        values: &values,
                    };
                    let given = self.supplied_proof(
                        step,
                        &supplied.by,
                        Some(recorded),
                        target,
                        scope,
                        facts,
                    )?;
                    if given.is_some() {
                        return Ok(given);
                    }
                    // The line's fact as the page writes it, spelt as set.mm
                    // writes the lemma, as the item's record says
                    // (`metamath-reads`).
                    let spelt = self
                        .citation_read(step)
                        .cloned()
                        .map(|c| self.lemma_reading(&c))
                        .unwrap_or_default();
                    let lines = self.lines.clone();
                    let Some((said, shown)) =
                        self.recorded_fact(&supplied.by, scope, facts, &lines)?
                    else {
                        return Ok(None);
                    };
                    let Some((at, proof)) =
                        self.spelt_back(&said, shown, target, spelt, scope, facts)?
                    else {
                        return Ok(None);
                    };
                    // Left over its own letters, renamed to the lemma's.
                    return self.written_out_carried(&at, proof, target, scope, facts);
                }
                // Spelt as set.mm writes the lemma, as the item's record says
                // (`metamath-reads`).
                let spelt = self
                    .citation_read(step)
                    .cloned()
                    .map(|c| self.lemma_reading(&c))
                    .unwrap_or_default();
                let (term, proof) = match self.spelt_back(
                    &term,
                    proof.clone(),
                    target,
                    spelt,
                    scope,
                    facts,
                )? {
                    Some(back) => back,
                    None => (term, proof),
                };
                if term == *target {
                    return Ok(Some(proof));
                }
                let across =
                    self.written_out_alike(&self.to_term(&term), &node, scope, facts)?;
                Ok(match across {
                    Built(across) => {
                        Some(pf!(self.b; scope, term, target, proof, across, "mpbid"))
                    }
                    Declined(_) => None,
                })
            }
        }
    }

    /// How the cited item's definition is written in its lemma, as its
    /// record says (`metamath-reads`): a definition says one sentence. As
    /// stated where the record says nothing.
    pub(in crate::metamath) fn lemma_reading(&self, cited: &Cited) -> LemmaReading {
        let Some(Item::Record(record)) = self.items.get(&cited.item) else {
            return LemmaReading::default();
        };
        match record.metamath_reads() {
            Ok(all) => all.first().copied().unwrap_or_default(),
            Err(_) => LemmaReading::default(),
        }
    }

    /// The fact a definition is unfolded from, as the checker recorded it
    /// (`Cited::firsts`), with the binding of the lemma's left side `left`
    /// to it and its proof: the line, or the sentence of one, it stands in,
    /// or the membership a `let` says once (`supplied_proof`); or the membership
    /// a step said of every member is proved at (`Elaborator::member`).
    /// The lemma's left side is fitted to the fact as set.mm writes it, or,
    /// where the checker met the two with the line's defined names read out
    /// (`Cited::firsts_meetings`), to the fact read through them, a defined
    /// function where it is applied read as its rule there (`read_out`),
    /// carried there by `same`: u ∈
    /// I(k), I a define, says u is in what I's rule gives at k, which is
    /// set.mm's spelling and none of the page's. Declined where the left side is
    /// not the fact, as a clause of a definition by cases is not.
    fn unfolded_from(
        &mut self,
        step: &Step,
        left: &Term,
        variables: &Vars,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<(Binding, Proof)>> {
        let Some(cited) = self.citation_read(step).cloned() else {
            return Err(self.unreached(
                step.line,
                "the checker recorded no reading of this citation",
            ));
        };
        let Some(First {
            by: first, meeting, ..
        }) = cited.firsts.first().and_then(|reading| reading.first())
        else {
            return Err(self.unreached(
                step.line,
                "the checker recorded nothing the definition is unfolded from",
            ));
        };
        let found = match first {
            SuppliedBy::Line(at) | SuppliedBy::SaidOnce(at) => {
                let said = self.recorded_statement(at)?;
                self.supplied_proof(step, first, None, &said, scope, facts)?
                    .map(|p| (said, p))
            }
            SuppliedBy::Bound { .. } => match self.member.clone() {
                Some(member) => self.held(facts, &member, scope)?.map(|p| (member, p)),
                None => None,
            },
            _ => None,
        };
        let Some((said, shown)) = found else {
            return Err(self.unreached(
                step.line,
                "the fact the checker recorded the definition as unfolded from is not in hand",
            ));
        };
        let met = meeting.as_ref();
        // A line the record met in its other form, `A ⊆ A` with the side
        // `A ∈ 𝒫A`, is carried there by the form's lemma first.
        let noted = met.and_then(|m| self.noted_form(m, Tree::Second, &said));
        let (said, shown) = match noted.and_then(|form| self.crossing(form, &said)) {
            Some(crossing) => {
                match self.crossed(&crossing, &said, &shown, scope, facts)? {
                    Some(crossed) => crossed,
                    None => {
                        return Ok(Route::no(format!(
                            "{} does not carry to its other form",
                            self.render(&said)
                        )))
                    }
                }
            }
            _ => (said, shown),
        };
        // The line met the definition's side with each define the record
        // places read out there (`Meeting::unfolded`); the member a claim's
        // "for all" gives is read as the claim is, through them.
        let read = match (first, met) {
            (SuppliedBy::Bound { .. }, _) => {
                let written = self.to_term(&said);
                self.read_out(&written)
            }
            (SuppliedBy::Line(at) | SuppliedBy::SaidOnce(at), Some(met))
                if met.reads_out_define() =>
            {
                let ctx = &self.item_library().ctx;
                let Some(node) = met.with_unfolded(&at.written, Tree::Second, ctx)
                else {
                    return Err(self.unreached(
                        step.line,
                        "the checker placed a define read out where the line has none",
                    ));
                };
                // A letter the define's body binds that a name of the
                // proof holds is read apart from it (`read_apart`).
                self.read_apart(step, &node)?
            }
            _ => self.to_term(&said),
        };
        let fitted = |to: &Term| {
            fit(left, to, &Binding::new(), variables).filter(|b| !b.is_empty())
        };
        // An equation the record met the other way round than the definition
        // says it, `1 = (a | p)` in the line, is turned to face as it does.
        if fitted(&read).is_none()
            && met.is_some_and(|m| m.turns.iter().any(Vec::is_empty))
        {
            let read = self.rpn(&read);
            if let Some(back) = (read == said)
                .then(|| self.turned_proof(scope, &said, shown.clone()))
                .flatten()
            {
                if let Some(binding) = fitted(&self.to_term(&back.claim)) {
                    return Ok(Built((binding, back.proof)));
                }
            }
        }
        let Some(binding) = fitted(&read) else {
            return Ok(Route::no(format!(
                "{} is not what the lemma unfolds",
                self.render(&said)
            )));
        };
        let read_rpn = self.rpn(&read);
        if read_rpn == said {
            return Ok(Built((binding, shown)));
        }
        // `said` names what `read` has read out: the meeting's read-outs in
        // the line, its second tree, or for a member a "for all" gives, the
        // defines the checker read the reason with.
        let reads = match (first, met) {
            (SuppliedBy::Line(_) | SuppliedBy::SaidOnce(_), Some(met)) => Reads::Met {
                met,
                said_in: Tree::Second,
            },
            _ => Reads::Reason { side: Tree::First },
        };
        match self.written_out_read(&self.to_term(&said), &read, reads, scope, facts)? {
            Built(alike) => Ok(Built((
                binding,
                pf!(self.b; scope, said, read_rpn, shown, alike, "mpbid"),
            ))),
            Declined(_) => Err(self.unreached(
                step.line,
                "the fact read through its defined names is not the fact",
            )),
        }
    }

    /// ( scope -> wanted ), a function's membership in a set of maps, from
    /// its type as the line `at` the checker recorded writes it, held among
    /// the facts as each step types its functions: a function from A to B
    /// is a member of the functions from A to B (`elmapg`), A and B being
    /// sets, carried to `wanted` where that spells the sets otherwise
    /// (`written_out_carried`). None where `wanted` is no membership in a set of
    /// maps, or the line writes no type that is held.
    pub(in crate::metamath) fn member_of_maps(
        &mut self,
        at: &FirstAt,
        wanted: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let whole = self.to_term(wanted);
        let (Some("wcel"), [_, maps]) = (whole.label(), whole.children()) else {
            return Ok(None);
        };
        if !self.rpn(maps).ends_with(&["cmap", "co"]) {
            return Ok(None);
        }
        let typed = self.recorded_statement(at)?;
        if self.to_term(&typed).label() != Some("wf") {
            return Ok(None);
        }
        let (typed, type_proof) = match self.held(facts, &typed, scope)? {
            Some(proof) => (typed, proof),
            None => match self.type_on_line(at, scope, facts)? {
                Some(found) => found,
                None => return Ok(None),
            },
        };
        let said = self.to_term(&typed);
        let [domain, codomain, f] = said.children() else {
            return Ok(None);
        };
        let (domain, codomain, f) = (self.rpn(domain), self.rpn(codomain), self.rpn(f));
        let member = t!(f, t!(codomain, domain, "cmap", "co"), "wcel");
        let mut sets = Vec::new();
        for set in [&codomain, &domain] {
            let said = t!(set, "cvv", "wcel");
            let proof = match self.held(facts, &said, scope)? {
                Some(p) => p,
                None => match self.made_a_set(&self.to_term(&said), scope, facts)? {
                    Built(p) => p,
                    Declined(_) => return Ok(None),
                },
            };
            sets.push((said, proof));
        }
        let [(set_b, proof_b), (set_a, proof_a)] = [sets[0].clone(), sets[1].clone()];
        let both = pf!(self.b; scope, set_b, set_a, proof_b, proof_a, "jca");
        let law = self.b.ap(
            "elmapg",
            &binds! {"A" => &codomain, "B" => &domain, "C" => &f, "V" => "cvv", "W" => "cvv"},
            &[],
        );
        let iff = pf!(self.b; scope, t!(set_b, set_a, "wa"), t!(member, typed, "wb"), both, law, "syl");
        let made = pf!(self.b; scope, member, typed, type_proof, iff, "mpbird");
        self.written_out_carried(&member, made, wanted, scope, facts)
    }

    /// The function's type the line `at` places says, one that is one-to-one
    /// or onto read as the function's type (`as_function_type`), with its
    /// proof under `scope`. None where the line does not say it.
    fn type_on_line(
        &mut self,
        at: &FirstAt,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<(Rpn, Proof)>> {
        let lines = self.lines.clone();
        let (Some(Implication::FunctionType { .. }), Some(implying)) =
            (at.implied, at.implying.as_deref())
        else {
            return self.line_fact(at, scope, facts, &lines);
        };
        let implying = self.term(implying)?;
        let says = self.line_says(&at.line, scope, facts, &lines)?;
        let fact = self.said_on_line(&implying, &says)?;
        Ok(fact.map(|fact| self.as_function_type(&fact, scope)))
    }

    /// A cited function's type whose function the citation's values give
    /// as a rule (`SuppliedBy::Pointwise`, `SuppliedBy::MatrixPointwise`),
    /// read both ways set.mm asks it: ( scope -> A. x e. D e e. S ), its
    /// term in S at each x in D, each by the derivation the checker
    /// recorded (`derived_membership_as`) or, in a set of matrices, by the
    /// matrix engine (`matrix_member`), the letter put in D as a sum's index
    /// is (`fixed`); and the rule as a map, ( scope -> ( x e. D |-> e ) : D
    /// --> S ), by `fmptd`. None where the derivation does not build.
    pub(in crate::metamath) fn derived_membership_of_rule(
        &mut self,
        step: &Step,
        rule: RuleHeld<'_>,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<RuleTyped>> {
        let sort = rule
            .term()
            .walk()
            .into_iter()
            .find(|n| n.is_name() && n.text() == rule.letter())
            .map(|n| n.sort().clone())
            .or_else(|| rule.domain().sort().held())
            .unwrap_or_else(Sort::unknown);
        // The map binds a letter of its own, apart from every letter the
        // step holds, the domain and the term write, as `rule_as_map`'s does.
        let used: BTreeSet<String> = rule
            .term()
            .names()
            .into_iter()
            .chain(rule.domain().names())
            .chain(self.names.keys().cloned())
            .collect();
        let mut made_map = None;
        for fresh in MAP_LETTERS.iter().filter(|l| !used.contains(**l)) {
            let Some(built) = self.rule_map(rule, sort.clone(), fresh)? else {
                return Ok(None);
            };
            // A letter the scope binds, a hypothesis's "for all u ∈ U", is
            // one `ralrimiva` keeps apart from the map's.
            if self
                .rpn(&built.letter)
                .alone()
                .is_some_and(|l| scope.has(l))
            {
                continue;
            }
            made_map = Some(built);
            break;
        }
        let Some(RuleMap {
            map,
            letter: x,
            domain,
            body,
        }) = made_map
        else {
            return Ok(None);
        };
        let codomain = match rule {
            RuleHeld::Numbers(r) => t!(r.system.label()),
            RuleHeld::Matrices(r) => self.term(&r.set)?,
        };
        // The term at the letter, the letter put in the domain as a sum's
        // index is (`fixed`, the range's systems among its facts), and named
        // as the map's own letter while its derivation is read.
        self.in_family += 1;
        let each = self.frames_kept(|me| {
            let (inner, lifted) = me.fixed(scope, facts, &x, &domain)?;
            me.know_domain_read(step, &x, rule.domain(), &inner, &lifted)?;
            if let RuleHeld::Numbers(Pointwise {
                within: Some(within),
                ..
            }) = rule
            {
                let letter = me.rpn(&x);
                let set = me.rpn(&domain);
                let at = LetterAt {
                    letter: &letter,
                    set: &set,
                    inner: &inner,
                };
                if !me.rule_letter_within(step, within, at, scope, facts, &lifted)? {
                    return Ok(None);
                }
            }
            let said = me.rpn(&body);
            me.names_kept(|me| {
                me.names
                    .insert(rule.letter().to_string(), t!(me.rpn(&x), "cv"));
                match rule {
                    RuleHeld::Numbers(r) => me.derived_membership_as(
                        Some(step),
                        &said,
                        r.system,
                        &r.shown,
                        &inner,
                        &lifted,
                    ),
                    RuleHeld::Matrices(_) => {
                        Ok(me.matrix_member(&said, &codomain, &inner, &lifted)?.built())
                    }
                }
            })
        });
        self.in_family -= 1;
        let Some(each) = each? else {
            return Ok(None);
        };
        let (x, domain, body) = (self.rpn(&x), self.rpn(&domain), self.rpn(&body));
        let every = self.b.ap(
            "ralrimiva",
            &binds! {"ph" => scope, "ps" => t!(body, codomain, "wcel"), "x" => &x, "A" => &domain},
            &[&each],
        );
        let named = pf!(self.b; map, "eqid");
        let typed = self.b.ap(
            "fmptd",
            &binds! {"ph" => scope, "x" => &x, "A" => &domain, "B" => &body, "C" => &codomain, "F" => &map},
            &[&each, &named],
        );
        Ok(Some(RuleTyped {
            each: t!(t!(body, codomain, "wcel"), x, domain, "wral"),
            every,
            map_type: t!(domain, codomain, map, "wf"),
            typed,
        }))
    }

    /// A cited function's type whose function is a rule, as the item asks
    /// it (`supplied_proof`): its term at every point of the domain, or the
    /// rule as a map, under the map's own letter or the one the step writes
    /// (`renaming`). None where the derivation does not build.
    fn rule_supplied(
        &mut self,
        step: &Step,
        rule: RuleHeld<'_>,
        wanted: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let Some(read) = self.derived_membership_of_rule(step, rule, scope, facts)?
        else {
            return Ok(None);
        };
        if *wanted == read.each {
            return Ok(Some(read.every));
        }
        if *wanted == read.map_type {
            return Ok(Some(read.typed));
        }
        let (made, want) = (self.to_term(&read.map_type), self.to_term(wanted));
        let Some(iff) = self.renaming(&made, &want)? else {
            return Ok(None);
        };
        let tied = pf!(self.b; t!(read.map_type, wanted, "wb"), scope, iff, "a1i");
        Ok(Some(
            pf!(self.b; scope, read.map_type, wanted, read.typed, tied, "mpbid"),
        ))
    }

    /// A rule as a map over its domain, `( x e. D |-> e )`, its letter
    /// spelt `fresh` (`derived_membership_of_rule`). None where the map
    /// notation does not build it.
    fn rule_map(
        &mut self,
        rule: RuleHeld<'_>,
        sort: Sort,
        fresh: &str,
    ) -> Checked<Option<RuleMap>> {
        let letter = Node::name(sort, fresh);
        let mut put = NodeBinding::new();
        put.insert(rule.letter().into(), letter.clone());
        let term = substitute_apart_by(rule.term(), &put, &self.g.binders());
        let Some(map_node) = page::made_as(
            self.g,
            "the map sending _ ∈ _ to _",
            vec![letter, rule.domain().clone(), term],
        ) else {
            return Ok(None);
        };
        let map = self.term(&map_node)?;
        let made = self.to_term(&map);
        let (Some("cmpt"), [x, domain, body]) = (made.label(), made.children()) else {
            return Ok(None);
        };
        Ok(Some(RuleMap {
            letter: x.clone(),
            domain: domain.clone(),
            body: body.clone(),
            map,
        }))
    }

    /// Holds among `lifted` ( inner -> x ∈ N ) for a rule's letter over a
    /// set that is no range, `inner` fixing x in the set: the line the
    /// record names putting the set inside N (`Pointwise::within`), `U ⊆ ℤ`
    /// or `U ∈ 𝒫ℤ` (`subset_said`), carried in to `inner`, and x's place in
    /// the set, by `sseldd`. False where the line is not in hand, or puts
    /// another set inside N.
    fn rule_letter_within(
        &mut self,
        step: &Step,
        within: &SubsetLine,
        at: LetterAt<'_>,
        scope: &Rpn,
        facts: &Facts,
        lifted: &Facts,
    ) -> Checked<bool> {
        let LetterAt { letter, set, inner } = at;
        let line = self.term(&within.line)?;
        let Some(held) = self.named_line(Some(step), &line, scope, facts)? else {
            return Ok(false);
        };
        let Some(Subset {
            part,
            whole,
            inside,
        }) = self.subset_said(&line, &held, scope)
        else {
            return Ok(false);
        };
        if part != *set || whole.alone() != Some(within.system.label()) {
            return Ok(false);
        }
        let contained = t!(part, whole, "wss");
        let Some(inside) = self.lifted_to(&contained, &inside, scope, inner) else {
            return Ok(false);
        };
        let x = t!(letter, "cv");
        let place = t!(x, part, "wcel");
        let Some(placed) = self.held(lifted, &place, inner)? else {
            return Ok(false);
        };
        let member = t!(x, whole, "wcel");
        let proof = pf!(self.b; inner, part, whole, x, inside, placed, "sseldd");
        self.know(lifted, member, proof);
        Ok(true)
    }

    /// ( scope -> term ∈ system ) by its derivation as the one membership
    /// rule gives it (`Shown`): a line it names stated, carried up to
    /// `system`; an equation it names with its other side by that side's
    /// own derivation (`eqeltrd`); or the walk, each part it took as it
    /// stands by its own derivation. A line it names is among `facts`, the
    /// lines the step cites, or is one of `step`'s requires lines
    /// (`named_line`). None for a row of the closure, or where a line it
    /// names is neither.
    pub(in crate::metamath) fn derived_membership(
        &mut self,
        step: Option<&Step>,
        term: &Node,
        system: System,
        shown: &Shown,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let said = self.term(term)?;
        self.derived_membership_as(step, &said, system, shown, scope, facts)
    }

    /// `derived_membership` of the term `said` as the kernel spells it,
    /// where the page's term the derivation is of is that term.
    pub(in crate::metamath) fn derived_membership_as(
        &mut self,
        step: Option<&Step>,
        said: &Rpn,
        system: System,
        shown: &Shown,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        // A term already being derived is not derived again inside its own
        // derivation, where finding a line it names works a fact out that
        // asks the term once more.
        if self.equating.contains(said) {
            return Ok(None);
        }
        self.equating.insert(said.clone());
        let made = self.derived_membership_of(step, said, system, shown, scope, facts);
        self.equating.shift_remove(said);
        made
    }

    /// ( scope -> line ) for a line a derivation names: one of `step`'s
    /// requires lines, proved as that line is (`required`), or else one in
    /// hand (`line_in_hand`). None where it is neither.
    pub(in crate::metamath) fn named_line(
        &mut self,
        step: Option<&Step>,
        line: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        if let Some(step) = step {
            for r in &step.requires {
                let node = self.read_one(&r.fact)?;
                if self.term(&node)? == *line {
                    return Ok(Some(self.required(step, line, scope, facts)?));
                }
            }
        }
        self.line_in_hand(line, scope, facts)
    }

    /// `derived_membership` of the term `said`.
    fn derived_membership_of(
        &mut self,
        step: Option<&Step>,
        said: &Rpn,
        system: System,
        shown: &Shown,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let said = said.clone();
        let set = t!(system.label());
        // A walk that took the term itself as it stands is how that part is
        // held (`Shown::as_held`).
        let shown = shown.as_held();
        match shown {
            Shown::Stated { line } => {
                let line = self.stated_as_read(line)?;
                let Some(proof) = self.named_line(step, &line, scope, facts)? else {
                    return Ok(None);
                };
                self.held_as_stated(&said, line, proof, &set, scope, facts)
            }
            Shown::Beside {
                equation,
                other,
                term_left,
                other_shown,
            } => {
                let equation = self.term(equation)?;
                let Some(equal) = self.named_line(step, &equation, scope, facts)?
                else {
                    return Ok(None);
                };
                let sides = self.to_term(&equation);
                let [left, right] = sides.children() else {
                    return Ok(None);
                };
                let (left, right) = (self.rpn(left), self.rpn(right));
                let (side, beside, equal) = match term_left {
                    true => (left, right, equal),
                    false => {
                        let turned = self.b.ap(
                            "eqcomd",
                            &binds! {"ph" => scope, "A" => &left, "B" => &right},
                            &[&equal],
                        );
                        (right, left, turned)
                    }
                };
                if side != said {
                    return Ok(None);
                }
                let Some(inner) = self.derived_membership(
                    step,
                    other,
                    system,
                    other_shown,
                    scope,
                    facts,
                )?
                else {
                    return Ok(None);
                };
                Ok(Some(
                    pf!(self.b; scope, said, beside, set, equal, inner, "eqeltrd"),
                ))
            }
            Shown::Walked { taken, .. } => {
                let known = facts.copy();
                let mut held = Vec::new();
                for part in taken {
                    let library = self.item_library();
                    let Some(member_node) =
                        citing::system_member(&part.term, part.system, &library)
                    else {
                        return Ok(None);
                    };
                    let Some(proof) = self.derived_membership(
                        step,
                        &part.term,
                        part.system,
                        &part.shown,
                        scope,
                        facts,
                    )?
                    else {
                        return Ok(None);
                    };
                    let member = self.term(&member_node)?;
                    self.know(&known, member, proof);
                    // Proved here, on no page line.
                    held.push(HeldByLines {
                        term: part.term.clone(),
                        system: part.system,
                        shown: Shown::Stated { line: member_node },
                        stated_at: None,
                        spelt: Vec::new(),
                    });
                }
                let kept = self.reason_held.replace(held);
                let made = self.said_once_proof(
                    &self.to_term(&t!(&said, &set, "wcel")),
                    scope,
                    &known,
                );
                self.reason_held = kept;
                Ok(made?.built())
            }
            Shown::Valued { typed, at } => {
                self.derived_value(step, &said, typed, at, &set, scope, facts)
            }
            Shown::Entry { matrix, entries } => {
                self.derived_entry(&said, matrix, *entries, &set, scope, facts)
            }
            Shown::Determinant { matrix, .. } => {
                self.derived_determinant(&said, matrix, &set, scope, facts)
            }
            Shown::Trace { matrix, entries } => {
                self.derived_trace(&said, matrix, *entries, &set, scope, facts)
            }
            // A sum by its terms at each index, each as the derivation has
            // it.
            Shown::Summed {
                index,
                pointwise,
                body,
            } => {
                let recorded = RecordedTerms {
                    index,
                    pointwise: pointwise.as_ref(),
                    body: body.as_deref(),
                };
                Ok(self
                    .summed_by(
                        &self.to_term(&said),
                        &set,
                        scope,
                        facts,
                        step,
                        &TermsBy::Recorded(recorded),
                    )?
                    .built())
            }
            // A whole number's row, a power, a term by cases: built from its
            // parts, each derived as the record has it and held for the
            // closure, which takes each part from what is held.
            Shown::Whole { .. } | Shown::Powered { .. } | Shown::Cased { .. } => {
                let known = facts.copy();
                for part in recorded_parts(shown) {
                    let Some(proof) = self.derived_membership(
                        step,
                        &part.term,
                        part.system,
                        &part.shown,
                        scope,
                        facts,
                    )?
                    else {
                        return Ok(None);
                    };
                    let member =
                        t!(self.term(&part.term)?, part.system.label(), "wcel");
                    self.know(&known, member, proof);
                }
                let named = facts.clone();
                Ok(self
                    .built(
                        &said,
                        &set,
                        scope,
                        &mut |me, part, into| {
                            me.recorded_part(part, into, scope, &known)
                        },
                        Some(&mut |me, divisor| {
                            me.divisor_written(divisor, scope, &named)
                        }),
                    )?
                    .built())
            }
        }
    }

    /// ( scope -> part ∈ into ) for a part of a term a derivation builds,
    /// as `known` holds it: each part the derivation records is derived and
    /// held there first. Declined where it is held in no system the closure
    /// asks, which the record's derivation does not give.
    fn recorded_part(
        &mut self,
        part: &Rpn,
        into: &Rpn,
        scope: &Rpn,
        known: &Facts,
    ) -> Checked<Route<Proof>> {
        let goal = t!(part, into, "wcel");
        match self.held(known, &goal, scope)? {
            Some(proof) => Ok(Built(proof)),
            None => Ok(self.no("the derivation records no part {}", &[&goal])),
        }
    }

    /// ( scope -> summand ∈ system ) for a sum's term at its index, `scope`
    /// fixing `index` in the range, as the checker's derivation says
    /// (`RecordedTerms`): the line it names read at the index (`rspcv`), the
    /// index put in the line's set as `fixed` laid it down; or else the
    /// term's own derivation, the page's index read as the sum's letter.
    /// Either is carried up to `system`. Declined where what it names is not
    /// held, or the line read at the index is not the term.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::metamath) fn term_by_record(
        &mut self,
        recorded: &RecordedTerms,
        summand: &Term,
        index: &Term,
        system: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        step: Option<&Step>,
    ) -> Checked<Route<Proof>> {
        let said = self.rpn(summand);
        let letter = t!(self.rpn(index), "cv");
        if let Some(line) = recorded.pointwise {
            return self.term_by_line(line, &said, &letter, system, scope, facts, step);
        }
        let Some(part) = recorded.body else {
            return Ok(self.no("the derivation shows the sum {} by nothing", &[&said]));
        };
        let derived = self.names_kept(|me| {
            me.names
                .insert(recorded.index.text().to_string(), letter.clone());
            let term = me.term(&part.term)?;
            let proof = me.derived_membership(
                step,
                &part.term,
                part.system,
                &part.shown,
                scope,
                facts,
            )?;
            Ok(proof.map(|proof| (term, proof)))
        })?;
        let Some((term, proof)) = derived else {
            return Ok(self.no("the derivation's term {} does not build", &[&said]));
        };
        if term != said {
            return Ok(self.no("the derivation is of a term other than {}", &[&said]));
        }
        self.carried_within(&said, part.system.label(), system, proof, scope)
    }

    /// ( scope -> said ∈ system ) for a sum's term at `letter`, its index,
    /// from `line`, ( for all x ∈ D, value ∈ into ), read at the index:
    /// the index in D as the facts hold it, which `fixed` laid down with
    /// what its range implies; and the value carried from `into` up to
    /// `system`.
    #[allow(clippy::too_many_arguments)]
    fn term_by_line(
        &mut self,
        line: &Node,
        said: &Rpn,
        letter: &Rpn,
        system: &Rpn,
        scope: &Rpn,
        facts: &Facts,
        step: Option<&Step>,
    ) -> Checked<Route<Proof>> {
        let line = self.term(line)?;
        let Some(held) = self.named_line(step, &line, scope, facts)? else {
            return Ok(
                self.no("the line the derivation names is not in hand: {}", &[&line])
            );
        };
        let whole = self.to_term(&line);
        let (Some("wral"), [body, _, domain]) = (whole.label(), whole.children())
        else {
            return Ok(
                self.no("the line the derivation names is no for all: {}", &[&line])
            );
        };
        let (Some("wcel"), [_, into]) = (body.label(), body.children()) else {
            return Ok(self.no(
                "the line the derivation names is no membership: {}",
                &[&line],
            ));
        };
        let (domain, into) = (self.rpn(domain), self.rpn(into));
        let member = t!(letter, domain, "wcel");
        let Some(inside) = self.held(facts, &member, scope)? else {
            return Ok(self.no("the sum's index is not held in {}", &[&domain]));
        };
        let wanted = t!(said, into, "wcel");
        let Some(proof) = self.read_at_member(
            Held {
                said: &line,
                proof: &held,
            },
            Held {
                said: &member,
                proof: &inside,
            },
            &wanted,
            scope,
            facts,
        )?
        else {
            return Ok(self.no("the line read at the index is not {}", &[&wanted]));
        };
        let Some(label) = into.alone().map(String::from) else {
            return Ok(
                self.no("the line puts the term in no number system: {}", &[&into])
            );
        };
        self.carried_within(said, &label, system, proof, scope)
    }

    /// ( scope -> said ∈ set ) for a function's value f(x) by the type the
    /// derivation names (`Shown::Valued`), f : D → E, one-to-one or onto
    /// read as a function (`as_function_type`): the type a line the
    /// derivation names, x in D as the derivation has it (`InDomain`), and
    /// the value in E (`ffvelcdm`), carried to `set` (`value_carried`). None
    /// where the type is not of `said`'s function, or what it names is not
    /// held.
    #[allow(clippy::too_many_arguments)]
    fn derived_value(
        &mut self,
        step: Option<&Step>,
        said: &Rpn,
        typed: &Node,
        at: &InDomain,
        set: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let typed = self.term(typed)?;
        let Some(held) = self.named_line(step, &typed, scope, facts)? else {
            return Ok(None);
        };
        // A one-to-one or onto type read as the function's type, which
        // `ffvelcdm` asks.
        let (typed, held) = self.as_function_type(&(typed, held), scope);
        let term = self.to_term(said);
        let t = self.to_term(&typed);
        let ([point, function], [domain, codomain, typed_function]) =
            (term.children(), t.children())
        else {
            return Ok(None);
        };
        let (point, function) = (self.rpn(point), self.rpn(function));
        let (domain, codomain, typed_function) = (
            self.rpn(domain),
            self.rpn(codomain),
            self.rpn(typed_function),
        );
        if function != typed_function {
            return Ok(None);
        }
        let inside = t!(&point, &domain, "wcel");
        let in_domain = match at {
            InDomain::Within(part) => {
                if self.term(&part.term)? != point {
                    return Ok(None);
                }
                self.derived_membership(
                    step,
                    &part.term,
                    part.system,
                    &part.shown,
                    scope,
                    facts,
                )?
            }
            InDomain::Stated { line } => {
                let line = self.term(line)?;
                self.named_line(step, &line, scope, facts)?
            }
            // The point is a letter running over the range the domain writes:
            // a line in hand says so, or the line introducing it.
            InDomain::Ranged => match self.held(facts, &inside, scope)? {
                Some(p) => Some(p),
                None => {
                    let letter = self
                        .sets
                        .iter()
                        .find(|(letter, s)| {
                            s.set == domain
                                && self.names.get(*letter).is_some_and(|k| *k == point)
                        })
                        .map(|(letter, _)| letter.clone());
                    match letter {
                        Some(letter) => self
                            .introduced_held(&point, &letter, &domain, scope, facts)?,
                        None => None,
                    }
                }
            },
        };
        let Some(in_domain) = in_domain else {
            return Ok(None);
        };
        let law = self.b.ap(
            "ffvelcdm",
            &binds! {"F" => &function, "A" => &domain, "B" => &codomain, "C" => &point},
            &[],
        );
        let made = self.b.ap(
            "syl2anc",
            &binds! {"ph" => scope, "ps" => &typed, "ch" => &inside, "th" => t!(said, &codomain, "wcel")},
            &[&held, &in_domain, &law],
        );
        self.value_carried(said, &codomain, set, made, scope)
    }

    /// `said ∈ set` for an entry of a matrix or a vector, `( i A j )`, or a
    /// 1 × 1 product or a dot product, `( 1 M 1 )` (`Shown::Entry`), by the
    /// set its `let` line puts it in, `( RR ^m ( ( 1 ... n ) X. ( 1 ... m )
    /// ) )`, or, for a matrix built from others or a function's value, the
    /// set the matrix engine holds it in (`matrix_in_space`): `elmapi`
    /// makes it a function on its indices, whose value there is in RR
    /// (`fovcdmd`). Each index is in its range by a line in hand, a sum's
    /// or a binder's, or by the `let` introducing it, as the checker shows
    /// the entry's condition; a vector's one column, and both indices of a
    /// 1 × 1 product, are 1 (`index_held`).
    fn derived_entry(
        &mut self,
        said: &Rpn,
        matrix: &Node,
        entries: System,
        set: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let written = self.term(matrix)?;
        // A 1 × 1 product is the entry the record shows, and the matrix is
        // the product inside it.
        let a = match self.to_term(&written).children() {
            [_, _, inside] if written == *said => self.rpn(inside),
            _ => written,
        };
        let letter = matrix.is_name().then(|| matrix.text().to_string());
        let space = letter
            .as_ref()
            .and_then(|l| self.sets.get(l).map(|s| s.set.clone()));
        let (space, held) = match (letter, space) {
            (Some(letter), Some(space)) => {
                let Some(held) =
                    self.introduced_held(&a, &letter, &space, scope, facts)?
                else {
                    return Ok(None);
                };
                (space, held)
            }
            _ => {
                let numbers = Rpn::read(match entries {
                    System::R => "cr",
                    _ => "cc",
                });
                let Built(held) = self.matrix_in_space(&a, &numbers, scope, facts)?
                else {
                    return Ok(None);
                };
                (held.space, held.proof)
            }
        };
        let in_space = SpaceHeld { space, proof: held };
        self.entry_in_space(said, &a, in_space, set, scope, facts)
    }

    /// `said ∈ set` for an entry of a matrix letter, A(g, h), or of a matrix
    /// the page writes as a function's value, C(k)(x, y) with `C : {0, …,
    /// d} → the n × n matrices over ℂ`, where no record names the entry: a
    /// part of a term the build took apart at a letter it fixed, as a
    /// define's map is held at letters of its own (`map_held`). By the set
    /// the matrix engine holds the matrix in, as `derived_entry` builds an
    /// entry the record shows.
    pub(in crate::metamath) fn entry_of_value(
        &mut self,
        said: &Rpn,
        set: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let term = self.to_term(said);
        let ([_, _, matrix], Some("co")) = (term.children(), term.label()) else {
            return Ok(None);
        };
        if matrix.variable().is_none() && matrix.label() != Some("cfv") {
            return Ok(None);
        }
        let a = self.rpn(matrix);
        let numbers = match self.to_term(set).label() {
            Some("cr") => ["cr"].as_slice(),
            Some("cc") => ["cc", "cr"].as_slice(),
            _ => return Ok(None),
        };
        for field in numbers {
            if let Built(held) = self.matrix_in_space(&a, &t!(*field), scope, facts)? {
                return self.entry_in_space(said, &a, held, set, scope, facts);
            }
        }
        Ok(None)
    }

    /// `said ∈ set` for an entry of the matrix `a`, from `a` held in its set
    /// of matrices: `elmapi` makes it a function on its indices, whose value
    /// at the entry's indices is in the entries' numbers, carried to `set`.
    fn entry_in_space(
        &mut self,
        said: &Rpn,
        a: &Rpn,
        in_space: SpaceHeld,
        set: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let SpaceHeld { space, proof: held } = in_space;
        let a = a.clone();
        let space_term = self.to_term(&space);
        let [codomain, domain, _] = space_term.children() else {
            return Ok(None);
        };
        let (codomain, domain) = (self.rpn(codomain), self.rpn(domain));
        let mapped = t!(&domain, &codomain, &a, "wf");
        let as_map = self.b.ap(
            "elmapi",
            &binds! {"A" => &a, "B" => &codomain, "C" => &domain},
            &[],
        );
        let typed = self.b.ap(
            "syl",
            &binds! {"ph" => scope, "ps" => t!(&a, &space, "wcel"), "ch" => &mapped},
            &[&held, &as_map],
        );
        let term = self.to_term(said);
        let domain_term = self.to_term(&domain);
        let made = match (term.children(), domain_term.children()) {
            ([i, j, _], [rows, columns]) => {
                let (i, j) = (self.rpn(i), self.rpn(j));
                let (rows, columns) = (self.rpn(rows), self.rpn(columns));
                let Some(in_rows) = self.index_held(&i, &rows, scope, facts)? else {
                    return Ok(None);
                };
                let Some(in_columns) = self.index_held(&j, &columns, scope, facts)?
                else {
                    return Ok(None);
                };
                self.b.ap(
                    "fovcdmd",
                    &binds! {"ph" => scope, "A" => &i, "B" => &j, "C" => &codomain, "F" => &a, "R" => &rows, "S" => &columns},
                    &[&typed, &in_rows, &in_columns],
                )
            }
            ([i, _], _) => {
                let i = self.rpn(i);
                let Some(in_range) = self.index_held(&i, &domain, scope, facts)? else {
                    return Ok(None);
                };
                let law = self.b.ap(
                    "ffvelcdm",
                    &binds! {"F" => &a, "A" => &domain, "B" => &codomain, "C" => &i},
                    &[],
                );
                self.b.ap(
                    "syl2anc",
                    &binds! {"ph" => scope, "ps" => &mapped, "ch" => t!(&i, &domain, "wcel"), "th" => t!(said, &codomain, "wcel")},
                    &[&typed, &in_range, &law],
                )
            }
            _ => return Ok(None),
        };
        self.value_carried(said, &codomain, set, made, scope)
    }

    /// ( scope -> index ∈ range ) for an index of an entry: a line in hand
    /// says it, a sum's or a binder's; numerals decide it, where the
    /// checker recorded the entry's condition so (`ConditionBy::Numerals`),
    /// by `elfzd`; or the `let` introducing the index.
    pub(in crate::metamath) fn index_held(
        &mut self,
        index: &Rpn,
        range: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let inside = t!(index, range, "wcel");
        if let Some(p) = self.held(facts, &inside, scope)? {
            return Ok(Some(p));
        }
        // A vector is an n × 1 matrix, so its entry x(i) is ( i x 1 ): the
        // page writes no column, and the one column is in ( 1 ... 1 )
        // (`elfz1end`).
        if *index == t!("c1") && *range == t!("c1", "c1", "cfz", "co") {
            let one = self.b.ap("elfz1end", &binds! {"A" => "c1"}, &[]);
            let column = self.b.ap(
                "mpbi",
                &binds! {"ph" => t!("c1", "cn", "wcel"), "ps" => &inside},
                &[&self.b.step("1nn"), &one],
            );
            return Ok(Some(self.b.ap(
                "a1i",
                &binds! {"ph" => &inside, "ps" => scope},
                &[&column],
            )));
        }
        if self.numerals_place(&inside)? {
            let range_term = self.to_term(range);
            let [low, high, _] = range_term.children() else {
                return Ok(None);
            };
            let (low, high) = (self.rpn(low), self.rpn(high));
            let what = format!("an entry's index asks {}", self.render(&inside));
            let mut asked = Vec::new();
            for fact in [
                t!(&low, "cz", "wcel"),
                t!(&high, "cz", "wcel"),
                t!(index, "cz", "wcel"),
                t!(&low, index, "cle", "wbr"),
                t!(index, &high, "cle", "wbr"),
            ] {
                asked.push(self.real_fact(&fact, scope, facts, &what)?);
            }
            let refs: Vec<&Proof> = asked.iter().collect();
            return Ok(Some(self.b.ap(
                "elfzd",
                &binds! {"ph" => scope, "M" => &low, "N" => &high, "K" => index},
                &refs,
            )));
        }
        if let Some(p) = self.permuted_index(index, range, scope, facts)? {
            return Ok(Some(p));
        }
        let letter = self
            .names
            .iter()
            .find(|(_, k)| *k == index)
            .map(|(letter, _)| letter.clone());
        match letter {
            Some(letter) => self.introduced_held(index, &letter, range, scope, facts),
            None => Ok(None),
        }
    }

    /// ( scope -> ( F ` x ) ∈ range ) for an index σ(x) where σ is a
    /// permutation of the range, as the checker shows the entry's condition
    /// (`ConditionBy::Permuted`): σ in the permutations as its `map` says
    /// (`condition_held`), x in the range as an index is, by `gpermval`.
    /// None for any other index.
    fn permuted_index(
        &mut self,
        index: &Rpn,
        range: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let term = self.to_term(index);
        let ([argument, map], Some("cfv")) = (term.children(), term.label()) else {
            return Ok(None);
        };
        let (argument, map) = (self.rpn(argument), self.rpn(map));
        let asked = t!(index, range, "wcel");
        let Some(shown) = self.permuted_condition(&asked)? else {
            return Ok(None);
        };
        let permutations = t!(range, "csymg", "cfv", "cbs", "cfv");
        let in_permutations = t!(&map, &permutations, "wcel");
        let Some(held) = self.condition_held(&in_permutations, &shown, scope, facts)?
        else {
            return Ok(None);
        };
        let Some(inside) = self.index_held(&argument, range, scope, facts)? else {
            return Ok(None);
        };
        Ok(Some(self.b.ap(
            "gpermval",
            &binds! {"ph" => scope, "F" => &map, "A" => range, "B" => &argument},
            &[&held, &inside],
        )))
    }

    /// How the checker shows the permutation of the index condition
    /// `asked`, σ(x) ∈ X, is in the permutations of X
    /// (`ConditionBy::Permuted`). That is said of σ and X, whatever the
    /// argument: a define's `P(x, a(x))` is recorded at its own x, and its
    /// map is held at a letter the build fixes. A condition of another line
    /// speaking of a letter not in scope here, a sum's τ, is not the one
    /// asked. None where it recorded that condition otherwise, or not at
    /// all.
    fn permuted_condition(&mut self, asked: &Rpn) -> Checked<Option<ConditionBy>> {
        let recorded: Vec<(Node, ConditionBy)> = self
            .checked
            .conditions
            .values()
            .flatten()
            .flat_map(|c| &c.parts)
            .filter(|p| p.sign == Sign::Member)
            .filter_map(|p| match &p.by {
                ConditionBy::Permuted { map, .. } => {
                    Some((p.term.clone(), (**map).clone()))
                }
                _ => None,
            })
            .collect();
        let whole = self.to_term(asked);
        let [index, range] = whole.children() else {
            return Ok(None);
        };
        let ([_, permutation], range) = (index.children(), self.rpn(range)) else {
            return Ok(None);
        };
        let permutation = self.rpn(permutation);
        for (fact, map) in recorded {
            let [value, set] = fact.children() else {
                continue;
            };
            let (APPLICATION, [function, _]) = (value.notation(), value.children())
            else {
                continue;
            };
            if !self.in_scope_here(function, &mut Vec::new())
                || !self.in_scope_here(set, &mut Vec::new())
            {
                continue;
            }
            if self.term(function)? == permutation && self.term(set)? == range {
                return Ok(Some(map));
            }
        }
        Ok(None)
    }

    /// ( scope -> claim ) for a membership `claim`, x ∈ S, shown as `by`
    /// says: from a member of a part of S (`ConditionBy::Within`), carried
    /// to S by the part's being within it (`part_within`, `sseldd`); else
    /// in hand, by a line or the `let` introducing x (`member_in_hand`).
    fn condition_held(
        &mut self,
        claim: &Rpn,
        by: &ConditionBy,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let ConditionBy::Within { member, .. } = by else {
            return self.member_in_hand(claim, scope, facts);
        };
        let member = self.term(member)?;
        let (Some(part), Some(whole)) = (
            self.to_term(&member).children().get(1).map(|c| self.rpn(c)),
            self.to_term(claim).children().get(1).map(|c| self.rpn(c)),
        ) else {
            return Ok(None);
        };
        let x = self.rpn(&self.to_term(claim).children()[0]);
        let Some(held) = self.member_in_hand(&member, scope, facts)? else {
            return Ok(None);
        };
        let Some(within) = self.part_within(&part, &whole, scope, facts)? else {
            return Ok(None);
        };
        Ok(Some(self.b.ap(
            "sseldd",
            &binds! {"ph" => scope, "A" => &part, "B" => &whole, "C" => &x},
            &[&within, &held],
        )))
    }

    /// ( scope -> part ⊆ whole ) by the form of `part`, as the checker
    /// reads a part of a set (`ConditionBy::Within`): a difference of the
    /// whole (`difssd`), a union of parts within it (`unssd`), a singleton
    /// of a member (`snssd`), or a subset a line or a `let` says.
    fn part_within(
        &mut self,
        part: &Rpn,
        whole: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let term = self.to_term(part);
        let kids: Vec<Rpn> = term.children().iter().map(|c| self.rpn(c)).collect();
        match (term.label(), kids.as_slice()) {
            (Some("cdif"), [a, b]) if a == whole => Ok(Some(self.b.ap(
                "difssd",
                &binds! {"ph" => scope, "A" => a, "B" => b},
                &[],
            ))),
            (Some("cun"), [a, b]) => {
                let Some(left) = self.part_within(a, whole, scope, facts)? else {
                    return Ok(None);
                };
                let Some(right) = self.part_within(b, whole, scope, facts)? else {
                    return Ok(None);
                };
                Ok(Some(self.b.ap(
                    "unssd",
                    &binds! {"ph" => scope, "A" => a, "B" => b, "C" => whole},
                    &[&left, &right],
                )))
            }
            (Some("csn"), [a]) => {
                let Some(member) = self.member_of_whole(a, whole, scope, facts)? else {
                    return Ok(None);
                };
                Ok(Some(self.b.ap(
                    "snssd",
                    &binds! {"ph" => scope, "A" => a, "B" => whole},
                    &[&member],
                )))
            }
            _ => self.held(facts, &t!(part, whole, "wss"), scope),
        }
    }

    /// ( scope -> a ∈ whole ) for the member of a singleton part: in hand,
    /// or from a membership in hand of a difference of the whole
    /// (`eldifad`), a ∈ S ∖ Y of `let a ∈ S ∖ Y`.
    fn member_of_whole(
        &mut self,
        a: &Rpn,
        whole: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let claim = t!(a, whole, "wcel");
        if let Some(p) = self.member_in_hand(&claim, scope, facts)? {
            return Ok(Some(p));
        }
        let letter = self
            .names
            .iter()
            .find(|(_, k)| *k == a)
            .map(|(letter, _)| letter.clone());
        let Some(set) = letter
            .as_ref()
            .and_then(|l| self.sets.get(l))
            .map(|s| s.set.clone())
        else {
            return Ok(None);
        };
        let set_term = self.to_term(&set);
        let (Some("cdif"), [from, without]) = (set_term.label(), set_term.children())
        else {
            return Ok(None);
        };
        let (from, without) = (self.rpn(from), self.rpn(without));
        if from != *whole {
            return Ok(None);
        }
        let Some(held) = self.member_in_hand(&t!(a, &set, "wcel"), scope, facts)?
        else {
            return Ok(None);
        };
        Ok(Some(self.b.ap(
            "eldifad",
            &binds! {"ph" => scope, "A" => a, "B" => &from, "C" => &without},
            &[&held],
        )))
    }

    /// ( scope -> x ∈ S ) for a membership `claim` a line in hand says, or
    /// the `let` introducing the letter x.
    fn member_in_hand(
        &mut self,
        claim: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        if let Some(p) = self.held(facts, claim, scope)? {
            return Ok(Some(p));
        }
        let term = self.to_term(claim);
        let [x, set] = term.children() else {
            return Ok(None);
        };
        let (x, set) = (self.rpn(x), self.rpn(set));
        let letter = self
            .names
            .iter()
            .find(|(_, k)| **k == x)
            .map(|(letter, _)| letter.clone());
        match letter {
            Some(letter) => self.introduced_held(&x, &letter, &set, scope, facts),
            None => Ok(None),
        }
    }

    /// `said ∈ set` for det(M) (`Shown::Determinant`): M is a real matrix
    /// (`real_matrix_held`), whose determinant, written over ℂ as the build
    /// writes every determinant, is real (`gmcdetre`).
    fn derived_determinant(
        &mut self,
        said: &Rpn,
        matrix: &Node,
        set: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let Some(held) = self.real_matrix_held(matrix, scope, facts)? else {
            return Ok(None);
        };
        let m = self.term(matrix)?;
        let reals = Rpn::read("cr");
        let law = self
            .b
            .ap("gmcdetre", &binds! {"M" => &m, "N" => &held.size}, &[]);
        let made = self.b.ap(
            "syl",
            &binds! {"ph" => scope, "ps" => t!(&m, &held.space, "wcel"), "ch" => t!(said, &reals, "wcel")},
            &[&held.proof, &law],
        );
        self.value_carried(said, &reals, set, made, scope)
    }

    /// `said ∈ set` for tr(M) (`Shown::Trace`): M held with entries in the
    /// numbers its `let` lines give, whose trace is in them too
    /// (`trace_in_numbers`).
    fn derived_trace(
        &mut self,
        said: &Rpn,
        matrix: &Node,
        entries: System,
        set: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let m = self.term(matrix)?;
        let numbers = Rpn::read(match entries {
            System::R => "cr",
            _ => "cc",
        });
        let Built(made) = self.trace_in_numbers(&m, &numbers, scope, facts)? else {
            return Ok(None);
        };
        self.value_carried(said, &numbers, set, made, scope)
    }

    /// ( scope -> M ∈ ( RR ^m ( ( 1 ... n ) X. ( 1 ... n ) ) ) ) for a
    /// square matrix term the checker records as real (`Shapes::entries_of`),
    /// as the matrix engine holds it over ℝ (`matrix_in_space`): an
    /// operation the build writes over ℂ is held real by the real ring's
    /// closure law and its rule of `rules::STANDARD`. None for a term the
    /// record does not say is real, and for one that is not square.
    pub(in crate::metamath) fn real_matrix_held(
        &mut self,
        matrix: &Node,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<HeldMatrix>> {
        if self.shapes_now().entries_of(matrix) != Some(Entries::Real) {
            return Ok(None);
        }
        let m = self.term(matrix)?;
        let Built(held) = self.matrix_in_space(&m, &Rpn::read("cr"), scope, facts)?
        else {
            return Ok(None);
        };
        let Some(size) = self.real_square_size(&held.space) else {
            return Ok(None);
        };
        Ok(Some(HeldMatrix {
            proof: held.proof,
            space: held.space,
            size,
        }))
    }

    /// n, where `space` is the real n × n matrices,
    /// `( RR ^m ( ( 1 ... n ) X. ( 1 ... n ) ) )`.
    fn real_square_size(&self, space: &Rpn) -> Option<Rpn> {
        let term = self.to_term(space);
        let [reals, domain, _] = term.children() else {
            return None;
        };
        let [rows, columns] = domain.children() else {
            return None;
        };
        if self.rpn(reals) != Rpn::read("cr") || self.rpn(rows) != self.rpn(columns) {
            return None;
        }
        let [_, n, _] = rows.children() else {
            return None;
        };
        let size = self.rpn(n);
        (real_square_space(&size) == *space).then_some(size)
    }

    /// Whether the checker recorded that numerals alone show `inside`, an
    /// index in its range, as an entry's condition asks it
    /// (`CheckedTheorem::conditions`).
    fn numerals_place(&mut self, inside: &Rpn) -> Checked<bool> {
        let placed: Vec<Node> = self
            .checked
            .conditions
            .values()
            .flatten()
            .flat_map(|c| &c.parts)
            .filter(|p| p.sign == Sign::Member && matches!(p.by, ConditionBy::Numerals))
            .map(|p| p.term.clone())
            .collect();
        for fact in &placed {
            if self.term(fact)? == *inside {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// ( scope -> wanted ) for a membership the page says once
    /// (`SuppliedBy::SaidOnce`). The membership a `let` writes, x ∈ X for
    /// `let x ∈ X`, is its own, whatever set X is; any other is built as a
    /// said-once membership is (`said_once_proof`). None where neither gives
    /// it.
    pub(in crate::metamath) fn said_once_supplied(
        &mut self,
        wanted: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        if let Some(letter) = self.let_letter(wanted) {
            let member = self.to_term(wanted);
            let (said, set) = (
                self.rpn(&member.children()[0]),
                self.rpn(&member.children()[1]),
            );
            return self.introduced_held(&said, &letter, &set, scope, facts);
        }
        Ok(self
            .said_once_proof(&self.to_term(wanted), scope, facts)?
            .built())
    }

    /// ( scope -> wanted ) for a hypothesis of a cited item, from what the
    /// checker recorded as supplying it (`SuppliedBy`): a line, as the
    /// record places the fact in it (`placed_proof`), or a "for all" of it
    /// over a wider set; one of the step's requires lines; a membership
    /// said once or walked to; one a function's type or a subset carries;
    /// the membership the claim's "for all" gives; an identity, or a fact
    /// the values make true, which hold by the values alone; an "and",
    /// part by part. `meeting` is how the line's fact met the hypothesis
    /// (`Supplied::meeting`). None where what the record names does not
    /// give it.
    pub(in crate::metamath) fn supplied_proof(
        &mut self,
        step: &Step,
        by: &SuppliedBy,
        recorded: Option<RecordedSupply>,
        wanted: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let meeting = recorded.and_then(|r| r.supplied.meeting.as_ref());
        // A "there is" no line states whole, at the witnesses the checker
        // supplied it at.
        if let Some(r) = recorded.filter(|r| !r.supplied.witnesses.is_empty()) {
            return self
                .supplied_at_witness(step, r.supplied, r.values, wanted, scope, facts);
        }
        let lines = self.lines.clone();
        // A function's type the line or the `let` writes is kept among the
        // step's facts, as each step types its functions, and not in the
        // line's claim; one the line gives a narrower codomain is that type
        // widened (`type_widened`).
        let typed = self.to_term(wanted).label() == Some("wf");
        if let (true, SuppliedBy::Line(at) | SuppliedBy::SaidOnce(at)) = (typed, by) {
            if at.implied == Some(Implication::WiderCodomain) {
                return self.type_widened(wanted, facts, scope);
            }
            if let Some(p) = self.held(facts, wanted, scope)? {
                return Ok(Some(p));
            }
            // A type the step's facts lack, or one asked over a set the
            // line writes by a define's name, {0, …, 2m + 1} for the line's
            // {0, …, N}: the line's own, carried as the record met the two.
            let Some((said, proof)) = self.type_on_line(at, scope, facts)? else {
                return Ok(None);
            };
            return self.line_met(&said, proof, wanted, meeting, scope, facts);
        }
        // set.mm asks a function's membership in the set of maps where the
        // page writes its type: "there is g : {1, …, n} → ℕ" is a "there
        // is" over ℕ ↑m (1 ... n).
        if let SuppliedBy::Line(at) = by {
            if let Some(member) = self.member_of_maps(at, wanted, scope, facts)? {
                return Ok(Some(member));
            }
        }
        match by {
            SuppliedBy::Line(at) => {
                // What the line says, and what rests on it alone: the domain
                // an obtain on it put in the scope, and the membership of a
                // point or a function it obtains, which rests on the line's
                // sort (`{line}∈`) as a `let` does.
                let held = self.line_supplies(&at.line, scope, facts, &lines)?;
                self.know_on_line(&at.line, facts, &held);
                // The identity elements the record says the line or the
                // hypothesis leaves out, |x| for |x − 0|, are dropped where
                // it places them (`met_at_places`); places it says the line
                // swaps, the ends of a segment between, are turned by the
                // notation's own swap (`met_as`).
                if let (Some(r), Some(met)) = (recorded, meeting) {
                    if !met.flips.is_empty() || met.drops_identity() {
                        if let Some((said, proof)) =
                            self.line_fact(at, scope, facts, &lines)?
                        {
                            if !met.drops_identity() {
                                return self.met_as(
                                    &said,
                                    proof,
                                    wanted,
                                    met,
                                    Tree::Second,
                                    scope,
                                    facts,
                                );
                            }
                            return self.met_at_places(
                                step, &said, proof, wanted, at, r, scope, facts,
                            );
                        }
                    }
                }
                // A fact the record met in its other form at the top, X ⊆ A
                // for X ∈ 𝒫A, is the line's carried there by the row of the
                // form's family the record notes (`other_forms_crossed`).
                if let Some(met) = meeting {
                    if let Some((said, proof)) =
                        self.line_fact(at, scope, facts, &lines)?
                    {
                        let carry = Carry {
                            said: &said,
                            wanted,
                            met,
                            said_in: Tree::Second,
                        };
                        if let Some(form) = self.noted_at_top(&carry) {
                            return self.other_forms_crossed(
                                form,
                                &carry,
                                proof,
                                scope,
                                facts,
                                Self::met_as,
                            );
                        }
                    }
                }
                if let Some(p) =
                    self.placed_proof(at, meeting, wanted, &held, scope, facts)?
                {
                    return Ok(Some(p));
                }
                let narrowed = recorded.is_some_and(|r| r.supplied.narrowed.is_some());
                Ok(self
                    .line_for_all(at, wanted, narrowed, scope, facts)?
                    .and_then(Route::built))
            }
            SuppliedBy::SaidOnce(_) => self.said_once_supplied(wanted, scope, facts),
            // A walk's parts taken from lines, each from where the checker
            // placed it (`SaidOnceFact::stated`), among what the walk builds
            // on.
            SuppliedBy::Walked(walked) => {
                let known = facts.copy();
                // The parts the walk took as they stand are what it holds
                // stated while it walks (`reason_held`), each as the one rule
                // derived it (`SaidOnceFact::shown`): from where the checker
                // placed a stated one, and otherwise by its derivation.
                let taken: &[ShownPart] = match &walked.shown {
                    Shown::Walked { taken, .. } => taken,
                    _ => &[],
                };
                let mut held = Vec::new();
                for (k, part) in walked.stated.iter().enumerate() {
                    let library = self.item_library();
                    let Some(member_node) =
                        citing::system_member(&part.term, part.system, &library)
                    else {
                        return Ok(None);
                    };
                    let member = self.term(&member_node)?;
                    let proof = match taken.get(k).map(|t| &t.shown) {
                        Some(shown) if !matches!(shown, Shown::Stated { .. }) => self
                            .derived_membership(
                            Some(step),
                            &part.term,
                            part.system,
                            shown,
                            scope,
                            facts,
                        )?,
                        _ => self.supplied_proof(
                            step, &part.by, None, &member, scope, facts,
                        )?,
                    };
                    let Some(proof) = proof else {
                        return Ok(None);
                    };
                    self.know(&known, member, proof);
                    // Proved here, on no page line.
                    held.push(HeldByLines {
                        term: part.term.clone(),
                        system: part.system,
                        shown: Shown::Stated { line: member_node },
                        stated_at: None,
                        spelt: Vec::new(),
                    });
                }
                // The walk's own fact, a define the step cites written out
                // as the checker read it, carried to the hypothesis.
                let walk = self.term(&walked.fact)?;
                let kept = self.reason_held.replace(held);
                let walked_proof =
                    self.said_once_proof(&self.to_term(&walk), scope, &known);
                self.reason_held = kept;
                let Built(proof) = walked_proof? else {
                    return Ok(None);
                };
                if walk == *wanted {
                    return Ok(Some(proof));
                }
                self.carried_to(step, &walk, &proof, wanted, None, scope, facts)
            }
            SuppliedBy::Through { .. } => Ok(self
                .through_proof(by, wanted, scope, facts)?
                .and_then(Route::built)),
            SuppliedBy::Bound { .. } => self.bound_supplied(wanted, scope, facts),
            SuppliedBy::Identity(met) => self.identity_proof(wanted, met, scope, facts),
            SuppliedBy::Pointwise(rule) => {
                self.rule_supplied(step, RuleHeld::Numbers(rule), wanted, scope, facts)
            }
            SuppliedBy::MatrixPointwise(rule) => {
                self.rule_supplied(step, RuleHeld::Matrices(rule), wanted, scope, facts)
            }
            // A type asked on a part of the domain is no function's type in
            // set.mm, whose domain is fixed; an item's is read from the
            // declared type (`recorded_hypotheses`).
            // An "or" from the side the checker found supplied, widened by
            // the other.
            SuppliedBy::Either { side, by } => {
                let whole = self.to_term(wanted);
                let (Some("wo"), [left, right]) = (whole.label(), whole.children())
                else {
                    return Ok(None);
                };
                let (left, right) = (self.rpn(left), self.rpn(right));
                let part = match side {
                    OrSide::Left => &left,
                    OrSide::Right => &right,
                };
                let Some(proof) =
                    self.supplied_proof(step, by, None, part, scope, facts)?
                else {
                    return Ok(None);
                };
                Ok(Some(match side {
                    OrSide::Left => pf!(self.b; scope, left, right, proof, "orcd"),
                    OrSide::Right => pf!(self.b; scope, right, left, proof, "olcd"),
                }))
            }
            // Numerals alone decide it, as they decide a step citing `real
            // arithmetic`, by the decider the checker asked
            // (`citing::numerals_hold`).
            // Two pairs apart are shown at the coordinate the checker
            // recorded for this fact, not the step's reason's.
            SuppliedBy::Numerals { apart } => {
                let what = format!("{} asks {}", step.called(), step.claim.text());
                let kept = mem::replace(&mut self.reason_apart, *apart);
                let made = self.real_fact(wanted, scope, facts, &what);
                self.reason_apart = kept;
                Ok(Some(made?))
            }
            // A defined function's type, asked on the set its values line
            // says them on, is the define's function on the set with that
            // line (`defined_type_from_values`), as a library item's is.
            SuppliedBy::DefinedValues {
                values,
                by,
                over: None,
            } if self.to_term(wanted).label() == Some("wf") => {
                let said = self.term(values)?;
                let values_proof = match self.held(facts, &said, scope)? {
                    Some(p) => p,
                    None => {
                        let Some(p) =
                            self.supplied_proof(step, by, None, &said, scope, facts)?
                        else {
                            return Ok(None);
                        };
                        p
                    }
                };
                // A rule's type, `(u ↦ u·c) : X → ℤ`, is no define's: it is
                // settled as any unstated fact is.
                match self.defined_type_from_values(
                    values,
                    &values_proof,
                    scope,
                    facts,
                )? {
                    Built(made) if made.typed == *wanted => Ok(Some(made.proof)),
                    _ => Ok(self
                        .settle_or_bare(&self.to_term(wanted), scope, facts)?
                        .built()),
                }
            }
            SuppliedBy::OnAPart { .. }
            | SuppliedBy::DefinedValues { .. }
            | SuppliedBy::Unstated => Ok(self
                .settle_or_bare(&self.to_term(wanted), scope, facts)?
                .built()),
            SuppliedBy::Parts(parts) => {
                self.parts_supplied(step, parts, wanted, scope, facts)
            }
        }
    }

    /// ( scope -> wanted ) for an "and" no one line says, from the parts the
    /// checker placed (`SuppliedBy::Parts`), in the order they are written.
    /// `wanted` groups them in twos or threes, (x > 0 ∧ y > 0) ∧ z > 0, and
    /// is taken apart only as far as leaves a part for each: a part may be
    /// an "and" of set.mm's too, as a chain 0 < x ≤ 1 is. "A and B and C"
    /// is grouped from the left, so the parts are shared out from there.
    /// None where a supplier does not give its part, or `wanted` has fewer.
    fn parts_supplied(
        &mut self,
        step: &Step,
        parts: &[SuppliedPart],
        wanted: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        if let [only] = parts {
            return self.supplied_proof(step, &only.by, None, wanted, scope, facts);
        }
        let node = self.to_term(wanted);
        let Some(join) = node.label().and_then(|l| lookup(rules::JOIN, l)) else {
            return Ok(None);
        };
        let sides: Vec<Rpn> = node.children().iter().map(|c| self.rpn(c)).collect();
        let Some(shares) = self.parts_shared(&sides, parts.len()) else {
            return Ok(None);
        };
        let mut rest = parts;
        let mut proofs = Vec::new();
        for (side, share) in sides.iter().zip(shares) {
            let (own, after) = rest.split_at(share);
            rest = after;
            match self.parts_supplied(step, own, side, scope, facts)? {
                Some(p) => proofs.push(p),
                None => return Ok(None),
            }
        }
        let mut given = binds! {"ph" => scope};
        for (letter, side) in ["ps", "ch", "th"].iter().zip(&sides) {
            given.insert(String::from(*letter), side.clone());
        }
        let proofs: Vec<&Proof> = proofs.iter().collect();
        Ok(Some(self.b.ap(join, &given, &proofs)))
    }

    /// How many of `count` parts each of `sides` is, the first taking as
    /// many as it can; None where they do not come to `count`.
    fn parts_shared(&self, sides: &[Rpn], count: usize) -> Option<Vec<usize>> {
        let [first, rest @ ..] = sides else {
            return (count == 0).then(Vec::new);
        };
        let most = self.conjuncts_at_most(first).min(count);
        (1..=most).rev().find_map(|own| {
            let mut shares = vec![own];
            shares.extend(self.parts_shared(rest, count - own)?);
            Some(shares)
        })
    }

    /// How many parts `term` comes to, taken apart as far as it goes.
    fn conjuncts_at_most(&self, term: &Rpn) -> usize {
        let node = self.to_term(term);
        match node.label().and_then(|l| lookup(rules::JOIN, l)) {
            Some(_) => {
                let sides = node.children().iter();
                sides.map(|c| self.conjuncts_at_most(&self.rpn(c))).sum()
            }
            None => 1,
        }
    }

    /// ( scope -> premise ) for what a reading asks first, from its parts
    /// where the checker recorded them standing (`Cited::firsts`): each part
    /// as the item writes it at the citation's values (`First::asked`), from
    /// its supplier as the record says the two met, the parts joined by
    /// "and" in order and carried to `premise` where it groups or spells
    /// them otherwise. None where a supplier does not give its part.
    pub(in crate::metamath) fn firsts_proof(
        &mut self,
        step: &Step,
        firsts: &[First],
        premise: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let values = NodeBinding::new();
        let mut joined: Option<(Rpn, Proof)> = None;
        for first in firsts {
            let read = self.read_apart(step, &first.asked)?;
            let part = self.rpn(&read);
            let supplied = Supplied {
                want: first.asked.clone(),
                by: first.by.clone(),
                at: None,
                meeting: first.meeting.clone(),
                met_trees: None,
                narrowed: None,
                witnesses: Vec::new(),
            };
            let recorded = RecordedSupply {
                supplied: &supplied,
                values: &values,
            };
            let Some(proof) = self.supplied_proof(
                step,
                &first.by,
                Some(recorded),
                &part,
                scope,
                facts,
            )?
            else {
                return Ok(None);
            };
            joined = Some(match joined {
                None => (part, proof),
                Some((left, q)) => (
                    t!(left, part, "wa"),
                    pf!(self.b; scope, left, part, q, proof, "jca"),
                ),
            });
        }
        let Some((made, proof)) = joined else {
            return Ok(None);
        };
        if made == *premise {
            return Ok(Some(proof));
        }
        // An "or" asks one of its sides, which the part is.
        let whole = self.to_term(premise);
        if let (Some("wo"), [left, right]) = (whole.label(), whole.children()) {
            let (left, right) = (self.rpn(left), self.rpn(right));
            if made == left {
                return Ok(Some(pf!(self.b; scope, left, right, proof, "orcd")));
            }
            if made == right {
                return Ok(Some(pf!(self.b; scope, right, left, proof, "olcd")));
            }
        }
        Ok(
            match self.written_out_alike(
                &self.to_term(&made),
                &self.to_term(premise),
                scope,
                facts,
            )? {
                Built(across) => {
                    Some(pf!(self.b; scope, made, premise, proof, across, "mpbid"))
                }
                Declined(_) => None,
            },
        )
    }

    /// The letter a membership said once (`SuppliedBy::SaidOnce`) is of,
    /// where it is the letter's membership in the set its `let` put it in:
    /// x for x ∈ X from `let x ∈ X`. None for any other fact said once,
    /// which the said-once walk reaches from the `let`.
    fn let_letter(&self, wanted: &Rpn) -> Option<String> {
        let member = self.to_term(wanted);
        if member.label() != Some("wcel") || member.children().len() != 2 {
            return None;
        }
        let (said, set) = (
            self.rpn(&member.children()[0]),
            self.rpn(&member.children()[1]),
        );
        self.sets
            .iter()
            .find(|(letter, own)| {
                own.set == set && self.names.get(*letter) == Some(&said)
            })
            .map(|(letter, _)| letter.clone())
    }

    /// ( scope -> wanted ) for an equation whose two sides are one at the
    /// citation's values (`SuppliedBy::Identity`): its left side equal to
    /// itself (`eqidd`), carried to the equation as the record says the
    /// two sides met (`met_as`), `1 · P = P` with the identity element
    /// dropped. None where `wanted` is no equation.
    fn identity_proof(
        &mut self,
        wanted: &Rpn,
        met: &Meeting,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let whole = self.to_term(wanted);
        let (Some("wceq"), [left, _]) = (whole.label(), whole.children()) else {
            return Ok(None);
        };
        let left = self.rpn(left);
        let same = t!(left, left, "wceq");
        let proof = self
            .b
            .ap("eqidd", &binds! {"ph" => scope, "A" => &left}, &[]);
        self.met_as(&same, proof, wanted, met, Tree::First, scope, facts)
    }

    /// ( scope -> wanted ) from `proof` of `said`, the fact the line `at`
    /// writes, through the two trees its meeting is of (`RecordedSupply`):
    /// the line's fact, the second, and the hypothesis at the citation's
    /// values, the first (`carried_at_places`).
    #[allow(clippy::too_many_arguments)]
    fn met_at_places(
        &mut self,
        step: &Step,
        said: &Rpn,
        proof: Proof,
        wanted: &Rpn,
        at: &FirstAt,
        recorded: RecordedSupply,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let Some(met) = recorded.supplied.meeting.as_ref() else {
            return self.written_out_carried(said, proof, wanted, scope, facts);
        };
        let library = self.item_library();
        let ctx = &library.ctx;
        let asked = filled(&recorded.supplied.want, recorded.values, ctx);
        // A line narrowed to the set asked is met over that set, as the
        // checker met it (`Supplied::narrowed`).
        let written = match (&recorded.supplied.narrowed, at.written.children()) {
            (Some(n), [letter, _, body]) if at.written.notation() == FOR_ALL => at
                .written
                .with_children(vec![letter.clone(), n.to.clone(), body.clone()]),
            _ => at.written.clone(),
        };
        let trees = PlacedTrees {
            said: written,
            wanted: asked,
            said_in: Tree::Second,
        };
        self.carried_at_places(step, said, proof, wanted, &trees, met, scope, facts)
    }

    /// ( scope -> wanted ) from `proof` of `said`, through the two trees
    /// `met` is a meeting of (`PlacedTrees`), each in its standard form and
    /// with the changes the record makes to it made where it places them
    /// (`Meeting::with_changes`). `said` is
    /// carried to its tree, its elements are dropped (`tidied`), what is
    /// left meets the other tree's as the rest of the meeting says
    /// (`met_as`), that tree's elements are put back (`tidied`), and that
    /// is carried to `wanted`. None where a step does not carry.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::metamath) fn carried_at_places(
        &mut self,
        step: &Step,
        said: &Rpn,
        proof: Proof,
        wanted: &Rpn,
        trees: &PlacedTrees,
        met: &Meeting,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let library = self.item_library();
        let ctx = &library.ctx;
        let wanted_in = trees.said_in.other();
        // Each define the record reads out is put as what it reads as, at
        // its place (`Meeting::with_unfolded`), before the identities go.
        let (Some(said_tree), Some(wanted_tree)) = (
            met.with_unfolded(&trees.said, trees.said_in, ctx),
            met.with_unfolded(&trees.wanted, wanted_in, ctx),
        ) else {
            return Err(self.unreached(
                step.line,
                "the checker placed a define read out where one of the two it met has none",
            ));
        };
        // Each tree with every change the record makes to it made in turn,
        // read-outs and dropped identity elements in the order made
        // (`Meeting::with_changes`): the two the comparison met.
        let (Some(said_bare), Some(wanted_bare)) = (
            met.with_changes(&trees.said, trees.said_in, ctx),
            met.with_changes(&trees.wanted, wanted_in, ctx),
        ) else {
            return Err(self.unreached(
                step.line,
                "the checker placed a change where one of the two it met has nothing it applies to",
            ));
        };
        let four = self.cited_rules_as_maps(
            step,
            [said_tree, said_bare, wanted_bare, wanted_tree],
        )?;
        // A letter a define read out binds that a name of the proof holds
        // is read as one nothing holds, the same in all four trees, so that
        // the two the meeting is of spell it alike (`read_apart_together`).
        let read = self.read_apart_together(step, &four)?;
        // Where the record reads a map applied as its rule, the trees with
        // every change made have it read and the ones with the elements
        // kept do not, `|A/n|` against `|(n ∈ ℕ ↦ A/n)(n) − 0|`. It is
        // read in all four, so that `tidied` has the elements alone to
        // cross; `carried_in_tree` reads the maps `said` and `wanted` write.
        let read: Vec<Term> = match met.applies_map() {
            true => read.iter().map(|t| self.page_maps_read(t)).collect(),
            false => read,
        };
        let [said_tree, said_bare, wanted_bare, wanted_tree] =
            <[Term; 4]>::try_from(read)
                .map_err(|_| {
                    self.defect(step.line, "four trees read as other than four")
                })?
                .map(|t| self.rpn(&t));
        // The trees have the record's read-outs made, so each is reached by
        // reading those defines out (`met_written_out`).
        let Some(p) = self.carried_in_tree(
            CarriedIn {
                said,
                want: &said_tree,
                tree: trees.said_in,
            },
            proof,
            met,
            trees.said_in,
            scope,
            facts,
        )?
        else {
            return Ok(None);
        };
        // A tree the record reads in its other form is carried there by the
        // form's lemma, c ⊆ {1, …, m} to c ∈ 𝒫{1, …, m}, and the other is
        // carried back from it by the reverse one.
        let said_noted = self.noted_form(met, trees.said_in, &said_tree);
        let (said_tree, p) = match said_noted {
            Some(form) => {
                let crossed = match self.crossing(form, &said_tree) {
                    Some(crossing) => {
                        self.crossed(&crossing, &said_tree, &p, scope, facts)?
                    }
                    None => None,
                };
                match crossed {
                    Some(crossed) => crossed,
                    None => return Ok(None),
                }
            }
            None => (said_tree, p),
        };
        let crossed_back = self.noted_form(met, wanted_in, &wanted_tree);
        let wanted_other = match crossed_back {
            Some(form) => match self.crossing(form, &wanted_tree) {
                Some(crossing) => self.rpn(&crossing.link.reached),
                None => return Ok(None),
            },
            None => wanted_tree.clone(),
        };
        let Some(p) = self.tidied(&p, &said_tree, &said_bare, scope, facts)? else {
            return Ok(None);
        };
        let rest = met.clone().without_drops();
        let Some(p) = self.met_as(
            &said_bare,
            p,
            &wanted_bare,
            &rest,
            trees.said_in,
            scope,
            facts,
        )?
        else {
            return Ok(None);
        };
        // A claim the step reads with its elements dropped is met there.
        if wanted_bare == *wanted {
            return Ok(Some(p));
        }
        let Some(p) = self.tidied(&p, &wanted_bare, &wanted_other, scope, facts)?
        else {
            return Ok(None);
        };
        let p = match crossed_back {
            Some(form) => {
                let back = match self.crossing(form, &wanted_other) {
                    Some(crossing) => {
                        self.crossed(&crossing, &wanted_other, &p, scope, facts)?
                    }
                    None => None,
                };
                match back {
                    Some((_, back)) => back,
                    None => return Ok(None),
                }
            }
            None => p,
        };
        // `wanted` names what its tree reads out, so the record's read-outs
        // in that tree are read in it, the second term here.
        self.carried_in_tree(
            CarriedIn {
                said: &wanted_tree,
                want: wanted,
                tree: wanted_in,
            },
            p,
            met,
            trees.said_in,
            scope,
            facts,
        )
    }

    /// ( scope -> want ) from `proof` of `said`, one of them a term the
    /// build writes and the other the tree `tree` of the meeting with its
    /// read-outs made. Where the record reads something out in that tree,
    /// or reads it in its other form, the two are met by reading those
    /// (`met_written_out`); where it reads nothing there, by the build's
    /// spelling alone (`written_out_carried`), which reads a map applied
    /// as the checker's tree writes its rule. Which tree is read is
    /// decided by that tree's own changes: a read-out in the other tree,
    /// `b` of `b ≡ ∏(x ∈ L) 1` met by a cited item, asks nothing of this
    /// one.
    #[allow(clippy::too_many_arguments)]
    fn carried_in_tree(
        &mut self,
        carried: CarriedIn<'_>,
        proof: Proof,
        met: &Meeting,
        said_in: Tree,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let CarriedIn { said, want, tree } = carried;
        let read_here = met.read_out_changes(tree).next().is_some()
            || met.other_forms(tree).next().is_some();
        match read_here {
            true => self.met_written_out(said, proof, want, met, said_in, scope, facts),
            false => self.written_out_carried(said, proof, want, scope, facts),
        }
    }

    /// ( scope -> wanted ) from `proof` of `said`, the fact a line writes,
    /// where the two are one fact spelt otherwise (`same`) or with an
    /// identity element dropped (`tidied`); where the record says the two
    /// met with their members in another order (`Meeting::permuted`), a
    /// triangle's points, worked out from it (`settle`).
    #[allow(clippy::too_many_arguments)]
    fn carried_to(
        &mut self,
        step: &Step,
        said: &Rpn,
        proof: &Proof,
        wanted: &Rpn,
        meeting: Option<&Meeting>,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        // The hypothesis is at the checker's values, which read out a
        // define the step cites where the line names it, `g : S → T` for
        // S's set: each place the two differ is one spelling of a term, or
        // one an equation the step cites makes equal (`Row::Held`).
        let supplied = self.supplied(Some(step), scope, facts)?;
        let held = self.with_cited(Some(step), scope, &supplied, None)?;
        if let Built(alike) = self.congruence(
            &self.to_term(said),
            &self.to_term(wanted),
            scope,
            &held,
            None,
            &Leaf::Rows(vec![Row::Standard, Row::Held]),
        )? {
            return Ok(Some(
                pf!(self.b; scope, said, wanted, proof, alike, "mpbid"),
            ));
        }
        if !meeting.is_some_and(|m| m.permuted) {
            return self.tidied(proof, said, wanted, scope, facts);
        }
        let held = facts.copy();
        self.know(&held, said.clone(), proof.clone());
        Ok(self.settle(&self.to_term(wanted), scope, &held, 3)?.built())
    }

    /// ( scope -> wanted ) for the membership a step's claim "for all t ∈ A,
    /// …" gives its member (`SuppliedBy::Bound`), with each map applied in
    /// it read as its rule at the value, as the checker reads the
    /// hypothesis (`SYNTAX.md`, a map): (the map sending p ∈ D to p)(x) ∈ D
    /// is x ∈ D, which the claim's binder holds. None where the binder's
    /// membership is not in hand.
    fn bound_supplied(
        &mut self,
        wanted: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let whole = self.to_term(wanted);
        let read = self.maps_read(&whole);
        let read_rpn = self.rpn(&read);
        let Some(held) = self.held(facts, &read_rpn, scope)? else {
            return Ok(None);
        };
        if read_rpn == *wanted {
            return Ok(Some(held));
        }
        let across =
            self.written_out_read(&read, &whole, Reads::Written, scope, facts)?;
        Ok(across
            .built()
            .map(|alike| pf!(self.b; scope, read_rpn, wanted, held, alike, "mpbid")))
    }

    /// What the line `at` names says there, as the checker read it
    /// (`FirstAt::written`): the sentence, the part of one, or a "for all"
    /// of it read at a block's letter.
    pub(in crate::metamath) fn recorded_statement(
        &mut self,
        at: &FirstAt,
    ) -> Checked<Rpn> {
        self.term(&at.written)
    }

    /// Each hypothesis of the step's citation of `item`, in set.mm at the
    /// citation's values, with the proof of the fact the checker recorded
    /// as supplying it (`Cited::supplied`, `supplied_proof`), carried to the
    /// hypothesis the way the record says the two met (`Supplied::meeting`).
    /// Only a fact a line or a requires line writes is among them, and not
    /// one what the record names does not give. Each is also kept by its
    /// place among the item's hypotheses (`RecordedHypotheses::items`).
    pub(in crate::metamath) fn recorded_hypotheses(
        &mut self,
        step: &Step,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<RecordedHypotheses> {
        let given = Facts::new();
        let mut items: Vec<ItemFact> = Vec::new();
        let Some(cited) = self.citation_read(step).cloned() else {
            return Ok(RecordedHypotheses {
                facts: given,
                items,
            });
        };
        // The values the checker read each hypothesis at, the citation's
        // own pairs among them (`citations::with_seed`).
        let binding = cited.binding_with_written();
        let library = self.item_library();
        // A function's type, and a finite group's `let`, are held among
        // the step's facts, as each step types its functions, and the
        // group the binding is read from leaves out the letters only they
        // name.
        let typed: Vec<HypothesisAt> = library
            .function_type_lines(&cited.item)
            .into_iter()
            .chain(library.group_assertion_lines(&cited.item))
            .map(|w| w.at)
            .collect();
        // The step's requires lines, each proved from what its reason names
        // (`supplied`), which a hypothesis the record places in one is
        // carried from.
        let facts = &facts.with(&self.supplied(Some(step), scope, facts)?);
        for supplied in &cited.supplied {
            let node = filled(&supplied.want, &binding, &library.ctx);
            // A function's type, or a finite group's, is proved from where
            // the record places it, a wider codomain than its line's by the
            // inclusion (`type_widened`). One naming a letter the
            // binding leaves out, the W of `f : X → W`, or binds to a rule,
            // which stands for no term alone, says nothing at the values
            // (`citing::asked`).
            if supplied.at.is_some_and(|at| typed.contains(&at)) {
                // A type whose function the citation's values give as a rule
                // is its term at every point of the domain, by the derivation
                // the checker recorded (`SuppliedBy::Pointwise`, or
                // `SuppliedBy::MatrixPointwise` into a set of matrices): what a
                // lemma asks of the values, under its own letter or at a
                // point; and the rule as a map, held for a lemma asking the
                // type.
                let rule = match &supplied.by {
                    SuppliedBy::Pointwise(rule) => Some(RuleHeld::Numbers(rule)),
                    SuppliedBy::MatrixPointwise(rule) => Some(RuleHeld::Matrices(rule)),
                    _ => None,
                };
                if let Some(rule) = rule {
                    let made =
                        self.derived_membership_of_rule(step, rule, scope, facts)?;
                    // Both are the item's hypothesis: the "for all" first, which
                    // an entry naming it takes (`by_entry`).
                    if let (Some(read), Some(at)) = (made, supplied.at) {
                        items.push(ItemFact {
                            place: at.line,
                            sentence: at.sentence,
                            said: read.each.clone(),
                            proof: read.every.clone(),
                        });
                        items.push(ItemFact {
                            place: at.line,
                            sentence: at.sentence,
                            said: read.map_type.clone(),
                            proof: read.typed.clone(),
                        });
                        self.know(&given, read.each, read.every);
                        self.know(&given, read.map_type, read.typed);
                    }
                    continue;
                }
                // A page function asked on a part of its domain is its type
                // as the page declares it, from where the checker records it
                // stands (`SuppliedBy::OnAPart`): what a lemma asks of its
                // values is read from it at the lemma's letter or at a value.
                // A defined function's or a rule's values said on the set by
                // a line are that line's "for all", read as any is
                // (`DefinedValues`), and carried to the domain the citation
                // asks where the line's set is it once identity elements are
                // dropped (`over`).
                let source = match &supplied.by {
                    SuppliedBy::OnAPart {
                        declared, typed, ..
                    } => Some((declared, typed, None)),
                    SuppliedBy::DefinedValues { values, by, over } => {
                        Some((values, by, over.as_ref()))
                    }
                    _ => None,
                };
                if let Some((said, by, over)) = source {
                    let wanted = self.term(said)?;
                    let proof = match self.held(facts, &wanted, scope)? {
                        Some(p) => Some(p),
                        None => {
                            self.supplied_proof(step, by, None, &wanted, scope, facts)?
                        }
                    };
                    if let (Some(proof), Some(at)) = (proof, supplied.at) {
                        // A define's values on the domain the item asks are
                        // its type there (`defined_type_from_values`), the
                        // hypothesis as the item states it, which an entry
                        // naming the hypothesis takes first (`by_entry`).
                        let defined_on_it =
                            matches!(supplied.by, SuppliedBy::DefinedValues { .. })
                                && over.is_none();
                        if defined_on_it {
                            let typed = self
                                .defined_type_from_values(said, &proof, scope, facts)?;
                            if let Built(made) = typed {
                                items.push(ItemFact {
                                    place: at.line,
                                    sentence: at.sentence,
                                    said: made.typed.clone(),
                                    proof: made.proof.clone(),
                                });
                                self.know(&given, made.typed, made.proof);
                            }
                        }
                        // Otherwise the line over the asked domain first, which
                        // an entry naming the hypothesis takes.
                        if let Some(domain) = over {
                            let carried = self.values_over(
                                said, domain, &wanted, &proof, scope, facts,
                            )?;
                            if let Some((over_said, over_proof)) = carried {
                                items.push(ItemFact {
                                    place: at.line,
                                    sentence: at.sentence,
                                    said: over_said.clone(),
                                    proof: over_proof.clone(),
                                });
                                self.know(&given, over_said, over_proof);
                            }
                        }
                        items.push(ItemFact {
                            place: at.line,
                            sentence: at.sentence,
                            said: wanted.clone(),
                            proof: proof.clone(),
                        });
                        self.know(&given, wanted, proof);
                    }
                    continue;
                }
                let unfixed = supplied.want.names().iter().any(|n| {
                    let fixed = binding
                        .get(n.as_str())
                        .is_some_and(|v| v.notation() != PROPERTY_OF);
                    !fixed && !library.env.g.functions.contains_key(n)
                });
                if unfixed {
                    continue;
                }
                let wanted = self.term(&node)?;
                if let Some(proof) = self.supplied_proof(
                    step,
                    &supplied.by,
                    None,
                    &wanted,
                    scope,
                    facts,
                )? {
                    if let Some(at) = supplied.at {
                        items.push(ItemFact {
                            place: at.line,
                            sentence: at.sentence,
                            said: wanted.clone(),
                            proof: proof.clone(),
                        });
                    }
                    self.know(&given, wanted, proof);
                }
                continue;
            }
            // Read as the reading the lemma is applied at is (`read_apart`),
            // so that a value's bound letter is spelt alike in both.
            let wanted = self.read_apart(step, &node)?;
            let wanted = self.rpn(&wanted);
            let recorded = RecordedSupply {
                supplied,
                values: &binding,
            };
            let carried = self.supplied_proof(
                step,
                &supplied.by,
                Some(recorded),
                &wanted,
                scope,
                facts,
            )?;
            // The checker accepts the step and names what supplies the
            // hypothesis; a build that cannot use it has a gap.
            let Some(proof) = carried else {
                return Err(self.defect(
                    step.line,
                    format!(
                        "what the checker recorded as supplying {} does not give it",
                        self.render(&wanted),
                    ),
                ));
            };
            if let Some(at) = supplied.at {
                items.push(ItemFact {
                    place: at.line,
                    sentence: at.sentence,
                    said: wanted.clone(),
                    proof: proof.clone(),
                });
            }
            self.know(&given, wanted, proof);
        }
        Ok(RecordedHypotheses {
            facts: given,
            items,
        })
    }

    /// The groups the step's citation gives the item's, `G := K`: of each,
    /// that its structure is one. Of two groups a proof has, a lemma whose
    /// conclusion says neither, `grplcan`'s a = b, is read of these
    /// (`fit_open_antecedents`).
    pub(super) fn groups_cited(
        &mut self,
        step: &Step,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Facts> {
        let groups = Facts::new();
        let Some(cited) = self.citation_read(step).cloned() else {
            return Ok(groups);
        };
        let binding = cited.binding_with_written();
        for line in self.item_library().group_lines(&cited.item) {
            let structure = binding
                .get(line.group.as_str())
                .and_then(|group| self.names.get(group.text().as_str()))
                .and_then(structure_of);
            let Some(structure) = structure else {
                continue;
            };
            let said = t!(structure, "cgrp", "wcel");
            if let Some(proof) = self.held(facts, &said, scope)? {
                self.know(&groups, said, proof);
            }
        }
        Ok(groups)
    }

    /// A "for all" line `said`, proved by `proof` as `wanted`, carried to the
    /// same "for all" over `domain`, which its set is once identity elements
    /// are dropped (`SuppliedBy::DefinedValues::over`): over {0, …, 0 + 1}
    /// from a line over {0, …, 1}, by the identity laws (`tidied`). None
    /// where the line is no "for all" or the two do not meet so.
    fn values_over(
        &mut self,
        said: &Node,
        domain: &Node,
        wanted: &Rpn,
        proof: &Proof,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<(Rpn, Proof)>> {
        let [bound, _, body] = said.children() else {
            return Ok(None);
        };
        let over =
            said.with_children(vec![bound.clone(), domain.clone(), body.clone()]);
        let over = self.term(&over)?;
        let carried = self.tidied(proof, wanted, &over, scope, facts)?;
        Ok(carried.map(|p| (over, p)))
    }

    /// The fact the checker recorded as supplied by `by`, as the line says
    /// it in set.mm, with its proof: in a line the step names, the
    /// statement the checker found it in (`recorded_statement`), matched to
    /// what the line says up to a renamed bound variable, a requires line
    /// among them by the record's name for it (`requires_label`). None for a
    /// fact said once or unstated, or one a line implies without writing it,
    /// which the backend works out (`settle`); and for a line saying nothing
    /// the checker read there.
    pub(in crate::metamath) fn recorded_fact(
        &mut self,
        by: &SuppliedBy,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Option<(Rpn, Proof)>> {
        match by {
            SuppliedBy::Line(at) => self.line_fact(at, scope, facts, lines),
            _ => Ok(None),
        }
    }

    /// The fact a line states where the checker placed it (`FirstAt`), as the
    /// line says it in set.mm up to a renamed bound variable, with its proof;
    /// None for a fact the line implies without writing it, and where the
    /// line says nothing the checker read there.
    pub(in crate::metamath) fn line_fact(
        &mut self,
        at: &FirstAt,
        scope: &Rpn,
        facts: &Facts,
        lines: &Lines,
    ) -> Checked<Option<(Rpn, Proof)>> {
        if at.implied.is_some() {
            return Ok(None);
        }
        let recorded = self.recorded_statement(at)?;
        let says = self.line_says(&at.line, scope, facts, lines)?;
        self.said_on_line(&recorded, &says)
    }

    /// Into `held`, each of `facts` that rests on `line` alone: each origin
    /// the line, its sort (`{line}∈`), or a membership said once, which every
    /// step rests on unnamed (`rests_on_named`), an obtained point's
    /// membership of ℂ among them.
    pub(in crate::metamath) fn know_on_line(
        &mut self,
        line: &str,
        facts: &Facts,
        held: &Facts,
    ) {
        let sort = format!("{line}∈");
        for (said, proof) in facts.entries() {
            let on_line = !proof.origin.is_empty()
                && proof
                    .origin
                    .iter()
                    .all(|o| *o == line || *o == sort || o.starts_with(SAID_ONCE));
            if on_line {
                self.know_default(held, said, proof);
            }
        }
    }

    /// What the line says that is `recorded`, as written or over other
    /// bound letters, with its proof; None where it says no such thing.
    fn said_on_line(
        &mut self,
        recorded: &Rpn,
        says: &Facts,
    ) -> Checked<Option<(Rpn, Proof)>> {
        for (said, held) in says.entries() {
            let same = said == *recorded
                || self
                    .renaming(&self.to_term(recorded), &self.to_term(&said))?
                    .is_some();
            if same {
                return Ok(Some((said, held)));
            }
        }
        Ok(None)
    }

    /// `recorded`, an "and" of what the line says, each part found on the
    /// line (`said_on_line`) and the two sides of each "and" joined by
    /// `jca`; None where a part is not on it.
    fn joined_on_line(
        &mut self,
        recorded: &Rpn,
        says: &Facts,
        scope: &Rpn,
    ) -> Checked<Option<(Rpn, Proof)>> {
        if let Some(found) = self.said_on_line(recorded, says)? {
            return Ok(Some(found));
        }
        let whole = self.to_term(recorded);
        let (Some("wa"), [left, right]) = (whole.label(), whole.children()) else {
            return Ok(None);
        };
        let (left, right) = (self.rpn(left), self.rpn(right));
        let Some((l, lp)) = self.joined_on_line(&left, says, scope)? else {
            return Ok(None);
        };
        let Some((r, rp)) = self.joined_on_line(&right, says, scope)? else {
            return Ok(None);
        };
        Ok(Some((
            t!(l, r, "wa"),
            pf!(self.b; scope, l, r, lp, rp, "jca"),
        )))
    }

    /// ( scope -> term ) from the line the checker placed it in (`at`), met
    /// as the record says (`meeting`): as `held` holds it, the line's claim
    /// or a conjunct of it, written so or over other bound letters; that
    /// line's statement there, carried by `tidied` where the meeting drops
    /// an identity element, K divides M for K divides M^1, and by `same`
    /// where it otherwise spells the two apart; a fact the line implies
    /// without writing it, by the recorded rule (`FirstAt::implied`) from
    /// the sentence that implies it. None where that does not give it.
    pub(in crate::metamath) fn placed_proof(
        &mut self,
        at: &FirstAt,
        meeting: Option<&Meeting>,
        term: &Rpn,
        held: &Facts,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        if let Some(p) = self.held(held, term, scope)? {
            return Ok(Some(p));
        }
        // The line's sentences together, which a line held sentence by
        // sentence, an obtain's, does not hold joined: each part as the
        // line gives it, its letter's membership among them, joined as the
        // record's statement joins them (`joined_on_line`).
        if at.sentence.is_none() {
            let recorded = self.recorded_statement(at)?;
            if let Some((said, proof)) = self.joined_on_line(&recorded, held, scope)? {
                if said == *term {
                    return Ok(Some(proof));
                }
                // Met otherwise, as the record says: respelled, `H is on
                // line CB` for `C, B, H are collinear`.
                if meeting.is_some_and(|m| !m.carries_nothing()) {
                    return self.line_met(&said, proof, term, meeting, scope, facts);
                }
            }
        }
        let lines = self.lines.clone();
        if let Some(rule) = at.implied {
            if let Some(p) = self.implied_proof(rule, at, term, held, scope, facts)? {
                return Ok(Some(p));
            }
            // An obtain's line holds its letter's membership apart from what
            // it says of the letter: `N ∈ ℕ`, which says 0 < N.
            let known = held.copy();
            self.know_on_line(&at.line, facts, &known);
            return self.implied_proof(rule, at, term, &known, scope, facts);
        }
        let Some((said, proof)) = self.line_fact(at, scope, facts, &lines)? else {
            return Ok(None);
        };
        if said == *term {
            return Ok(Some(proof));
        }
        // A meeting that also reads a define or a map out is carried in one
        // walk with its drops (`met_carried`).
        if meeting.is_some_and(|m| m.drops_identity() && !m.reads_out()) {
            return self.tidied(&proof, &said, term, scope, facts);
        }
        self.line_met(&said, proof, term, meeting, scope, facts)
    }

    /// ( scope -> term ) from `proof` of what a line says, `said`, carried
    /// as the record met the term with the line (`met_carried`), the line
    /// the second tree as each record placing a term in a line has it
    /// (`Suppliers::met`, `restated_at`), or, where it recorded no meeting,
    /// as one claim but for the build's own writing of it
    /// (`written_out_carried`).
    fn line_met(
        &mut self,
        said: &Rpn,
        proof: Proof,
        term: &Rpn,
        meeting: Option<&Meeting>,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        if let Some(met) = meeting {
            return self.met_carried(
                said,
                proof,
                term,
                met,
                Tree::Second,
                scope,
                facts,
            );
        }
        if said == term {
            return Ok(Some(proof));
        }
        // With no meeting recorded, the checker met the two as written: they
        // differ only in how the build spells them.
        let (given, wanted) = (self.to_term(said), self.to_term(term));
        let across =
            self.written_out_read(&given, &wanted, Reads::Written, scope, facts)?;
        Ok(across
            .built()
            .map(|alike| pf!(self.b; scope, said, term, proof, alike, "mpbid")))
    }

    /// ( scope -> term ) for a fact the line the checker placed it in
    /// implies without writing it, by the rule it recorded
    /// (`FirstAt::implied`), from what the line holds (`held`), a naming
    /// `let`'s kind among it: `k ∈ {1, …, n}` says 1 ≤ k by its range's
    /// bound, `C ∈ 𝒫A` says C ⊆ A by the other form, `e ∈ ℕ` says e ∈ ℝ,
    /// `f : X → ℤ` says f : X → ℝ (`type_widened`). A rule the implication
    /// table does not hold, two vertices of a triangle apart or a function's
    /// type, is worked out from what the line holds (`settle`). None where
    /// that does not give it.
    fn implied_proof(
        &mut self,
        rule: Implication,
        at: &FirstAt,
        term: &Rpn,
        held: &Facts,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        match rule {
            Implication::WiderCodomain => self.type_widened(term, held, scope),
            Implication::TriangleApart { .. } | Implication::FunctionType { .. } => {
                let known = facts.with(held);
                Ok(self.settle(&self.to_term(term), scope, &known, 3)?.built())
            }
            Implication::OtherForm { form } => {
                self.implying_crossed(form, at, term, held, scope, facts)
            }
            Implication::RangeBound { .. }
            | Implication::RangeSystem { .. }
            | Implication::WiderSystem
            | Implication::SystemFact { .. } => {
                self.held_implied(term, held, scope, facts)
            }
        }
    }

    /// ( scope -> term ) where `term` is in the other form the record
    /// names, `form`, of the fact it records the line writes for it
    /// (`FirstAt::implying`): that fact, held among `held`, carried by the
    /// row of the form's family (`crossing`). None where the record names
    /// no such fact, `held` lacks it, or its crossing reaches another term.
    pub(in crate::metamath) fn implying_crossed(
        &mut self,
        form: &'static rules::SaidOtherwise,
        at: &FirstAt,
        term: &Rpn,
        held: &Facts,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let Some(implying) = at.implying.as_deref() else {
            return Ok(None);
        };
        let said = self.term(implying)?;
        let Some(proof) = self.held(held, &said, scope)? else {
            return Ok(None);
        };
        let Some(crossing) = self.crossing(form, &said) else {
            return Ok(None);
        };
        Ok(self
            .crossed(&crossing, &said, &proof, scope, facts)?
            .filter(|(reached, _)| reached == term)
            .map(|(_, p)| p))
    }

    /// ( scope -> term ) where `term` is what one of the facts `held` says
    /// besides itself, by the lemmas `implied` follows: its other form
    /// (`rules::OTHER_FORMS`), a wider number system, a range's bound.
    fn held_implied(
        &mut self,
        term: &Rpn,
        held: &Facts,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<Proof>> {
        let more = Facts::new();
        for (said, proof) in held.entries() {
            let implied = self.implied(&said, &proof, scope, facts)?;
            for (fact, p) in implied.entries() {
                self.know_default(&more, fact, p);
            }
        }
        self.held(&more, term, scope)
    }

    /// ( scope -> F : A --> C ) from a type `held` gives F on the same
    /// domain, F : A --> B, by `fssd` and the inclusion of B in C: B a
    /// number system inside C (`rules::INSIDE`), h : X → ℝ from
    /// h : X → ℕ, or real matrices where C is the complex ones of their
    /// size (`gmrcmapss`). Each narrower type is asked of `held` as any
    /// claim is (`held`). None where `held` gives no such type.
    pub(in crate::metamath) fn type_widened(
        &mut self,
        term: &Rpn,
        held: &Facts,
        scope: &Rpn,
    ) -> Checked<Option<Proof>> {
        let wanted = self.to_term(term);
        let (Some("wf"), [domain, codomain_term, f]) =
            (wanted.label(), wanted.children())
        else {
            return Ok(None);
        };
        let (domain, codomain, f) =
            (self.rpn(domain), self.rpn(codomain_term), self.rpn(f));
        let mut narrower: Vec<Narrower> = rules::INSIDE
            .iter()
            .filter(|i| codomain.alone() == Some(i.big))
            .map(|i| Narrower {
                codomain: t!(i.small),
                inclusion: Inclusion::Systems(i.lemma),
            })
            .collect();
        if let [_, indices, _] = codomain_term.children() {
            let indices = self.rpn(indices);
            let real = t!("cr", &indices, "cmap", "co");
            if tables::real_in_complex(&real, &codomain) {
                narrower.push(Narrower {
                    codomain: real,
                    inclusion: Inclusion::RealMatrices(indices),
                });
            }
        }
        for Narrower {
            codomain: narrow,
            inclusion,
        } in narrower
        {
            let Some(typed) =
                self.held(held, &t!(&domain, &narrow, &f, "wf"), scope)?
            else {
                continue;
            };
            let closed = match inclusion {
                Inclusion::Systems(lemma) => self.b.ap(lemma, &binds! {}, &[]),
                Inclusion::RealMatrices(indices) => {
                    self.b.ap("gmrcmapss", &binds! {"A" => &indices}, &[])
                }
            };
            let within =
                pf!(self.b; t!(&narrow, &codomain, "wss"), scope, closed, "a1i");
            return Ok(Some(self.b.ap(
                rules::WIDER_TYPE,
                &binds! {"ph" => scope, "A" => &domain, "B" => &narrow, "C" => &codomain, "F" => &f},
                &[&typed, &within],
            )));
        }
        Ok(None)
    }

    /// What a substitution hypothesis says its property half is, where the
    /// claim already put one of that half's conjuncts in the slot: `elrab`'s
    /// ψ is the whole of "k ∈ S and for all p ∈ S, …" at the element, and a
    /// claim taking "k ∈ T" from it took a part (`citing`, a claim taking a
    /// conjunct of a property). None where the slot is empty, where the
    /// hypothesis is no substitution, or where what it says is no
    /// conjunction.
    pub(super) fn property_whole(
        &self,
        asked: &Term,
        binding: &Binding,
    ) -> Option<Binding> {
        let iff = asked.children().get(1)?;
        let slot = iff.children().get(1)?.variable_symbol()?;
        binding.get(&slot)?;
        let mut without = binding.clone();
        without.shift_remove(&slot);
        let more = self.substituted_slot(asked, &without)?;
        let said = more.get(&slot)?;
        (conjuncts_of(said).len() > 1).then_some(more)
    }

    /// A definition unfolded to reach one part of what it says: read left to
    /// right, from what the checker read it as taken from, and what it gives
    /// taken apart.
    pub fn one_unfolded(
        &mut self,
        lemma: &str,
        step: &Step,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        let sig = self.sig(lemma).clone();
        let whole = self.statement(lemma);
        let variables = names_of(&whole);
        let mut reads = whole.clone();
        while reads.label() == Some("wi") {
            reads = reads.children()[1].clone();
        }
        if reads.label() != Some("wb") {
            return Ok(Route::no(format!("{lemma} states no biconditional")));
        }
        // What the step names, requires lines included: what the unfolding
        // asks, as a defined function's argument in its domain where a
        // cited line applies one, comes from these.
        let supplied = self.supplied(Some(step), scope, facts)?;
        let named = self.with_cited(Some(step), scope, &supplied, None)?;
        let chosen = take!(self.unfolded_from(
            step,
            &reads.children()[0],
            &variables,
            scope,
            &named
        )?);
        let (mut binding, given) = chosen;
        // What the left side fixes need not be everything the right side
        // holds: what the lemma's own hypotheses say fixes more
        // (`substituted_slot`), and a variable still open is what the item's
        // sentence the checker read the claim from says there
        // (`concluded_reading`), put in the lemma's spelling as the record
        // says it differs (`lemma_spelt`) and fitted as written and then as
        // the standard form reads the two (`fits_as`): the page's ε > 0 is
        // set.mm's ε ∈ ℝ⁺.
        for essential in &sig.essentials {
            let asked = self.essential(essential);
            if let Some(more) = self.substituted_slot(&asked, &binding) {
                binding.extend(more);
            }
        }
        let right_side = &reads.children()[1];
        // A letter the lemma binds needs no fitting: one left open is moved
        // apart from what the values spell below. Where a class or formula
        // is open too, the two are fitted together, a body its letter is
        // free in.
        let binds = self.letters_bound(right_side);
        let open = names_of(right_side)
            .iter()
            .any(|v| !binding.contains_key(v) && !binds.contains(v));
        if open {
            let Some(cited) = self.citation_read(step).cloned() else {
                return Err(self.unreached(
                    step.line,
                    "the checker recorded no reading of this citation",
                ));
            };
            let spelt = self.lemma_reading(&cited);
            let read = self.concluded_reading(step, &cited, spelt)?;
            match self.fits_as(right_side, &read, &variables, Some(&binding)) {
                Some(fitted) => binding = fitted,
                None => {
                    return Err(self.unreached(
                        step.line,
                        format!(
                            "{lemma}'s right side is not {}, which the record says it states",
                            self.render(&self.rpn(&read))
                        ),
                    ))
                }
            }
        }
        // The claim of the membership half leaves the property half
        // standing as the lemma's own name, and `elrab`'s hypothesis is what
        // says what that half is; where the record says the claim is one
        // part of what the property gives (`Cited::within`), it is that
        // whole property (`property_whole`).
        let within = self
            .citation_read(step)
            .is_some_and(|c| c.within.iter().any(Option::is_some));
        for essential in &sig.essentials {
            let asked = self.essential(essential);
            let more = match within {
                true => self.property_whole(&asked, &binding),
                false => self.substituted_slot(&asked, &binding),
            };
            if let Some(more) = more {
                for (k, v) in more {
                    binding.insert(k, v);
                }
            }
        }
        // A letter the lemma binds is kept apart from every letter the
        // values spell (`put_apart`): `divides` binds n, and unfolding "m +
        // n is even" under it would capture the step's own n.
        let Some([put]) = self
            .put_apart(slice::from_ref(&reads), &binding, &BTreeSet::new())
            .and_then(|p| <[Term; 1]>::try_from(p).ok())
        else {
            return Err(self.defect(
                step.line,
                "no letter is left to keep the lemma's bound letters apart from the values",
            ));
        };
        let left = self.rpn(&put.children()[0]);
        let right = self.rpn(&put.children()[1]);
        // What carries the unfolding to the claim asks from what the step
        // names, requires lines included.
        let facts = named;
        let (made, _) = take!(self.unfolding(
            step,
            lemma,
            &left,
            Some(&right),
            None,
            None,
            scope,
            &facts,
            None
        )?);
        let proof = pf!(self.b; scope, left, right, given, made, "mpbid");
        self.unfolded_to_claim(step, &right, proof, term, scope, &facts)
    }

    /// ( scope -> term ) from a proof of `right`, the right side a
    /// definition unfolds to, as the checker recorded the citation reads it
    /// (`claim_from_readings`): each part of the claim the right side, or
    /// the part of it the record names, carried as the record says the two
    /// meet. An obtain records no conclusion, and takes the right side's
    /// "there is" whole, over the letters the step obtains: the right side
    /// where it is one, or its one part that is.
    fn unfolded_to_claim(
        &mut self,
        step: &Step,
        right: &Rpn,
        proof: Proof,
        term: &Rpn,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Route<Proof>> {
        if right == term {
            return Ok(Built(proof));
        }
        let Some(cited) = self.citation_read(step).cloned() else {
            return Err(self.unreached(
                step.line,
                "the checker recorded no reading of this citation",
            ));
        };
        if !cited.concluded.is_empty() {
            let readings = vec![(right.clone(), proof); cited.concluded.len()];
            return self
                .claim_from_readings(step, term, &cited, readings, scope, facts)
                .map(Built);
        }
        let parts = self.conjuncts_proved(right, proof, scope);
        let there_is: Vec<(Rpn, Proof)> = parts
            .into_iter()
            .filter(|(p, _)| self.to_term(p).label() == Some("wrex"))
            .collect();
        let [(there, shown)] = there_is.as_slice() else {
            return Err(self.unreached(
                step.line,
                format!(
                    "the definition's right side {} has no one \"there is\" to obtain from",
                    self.render(right)
                ),
            ));
        };
        // Spelt back to the page first, as the definition's record says
        // set.mm writes it (`metamath-reads`), over set.mm's letters.
        let spelt = self.lemma_reading(&cited);
        let renamed = self.obtained_meeting(step);
        // Toward the page's own wording, the step's turned back at each
        // place the record met a part of it turned (`claimed_turns`), which
        // the meeting then carries.
        let places = self.claimed_turns(step, step.just.obtained.len());
        let toward = match self.turned_at_places(&self.to_term(term), &places) {
            Some(turned) => self.rpn(&turned),
            None => term.clone(),
        };
        let (there, shown) = match self.spelt_back(
            there,
            shown.clone(),
            &toward,
            spelt,
            scope,
            facts,
        )? {
            Some(back) => back,
            None => (there.clone(), shown.clone()),
        };
        // The checker met each claimed part with the "there is"'s part, that
        // second (`CheckedTheorem::obtained_parts`).
        match self.met_as(
            &there,
            shown,
            term,
            &renamed,
            Tree::Second,
            scope,
            facts,
        )? {
            Some(p) => Ok(Built(p)),
            None => Err(self.unreached(
                step.line,
                format!(
                    "the \"there is\" the checker obtains from says {}, and the step obtains {}",
                    self.render(&there),
                    self.render(term)
                ),
            )),
        }
    }

    /// How the "there is" an obtain step obtains meets the one the checker
    /// obtains from: over its own letters, with each part's equation turned
    /// where the checker met that part turned, at its place in the "there
    /// is" (`ObtainedPart::owed_at`), and each define it read out in a part
    /// read out there (`CheckedTheorem::obtained_parts`).
    pub(in crate::metamath) fn obtained_meeting(&self, step: &Step) -> Meeting {
        let parts = self
            .checked
            .obtained_parts
            .get(&step.just.line)
            .cloned()
            .unwrap_or_default();
        Meeting {
            renamed: true,
            turned: parts.iter().any(|p| p.meeting.turned),
            turns: parts.iter().flat_map(turns_in_existence).collect(),
            first: parts
                .iter()
                .flat_map(|p| p.meeting.read_out_changes(Tree::First))
                .collect(),
            second: parts
                .iter()
                .flat_map(|p| p.meeting.read_out_changes(Tree::Second))
                .collect(),
            ..Meeting::default()
        }
    }

    /// ( scope -> page ) from `proof` of `said`, a "there is" set.mm writes
    /// otherwise than the page as `spelt` says (`metamath-reads`): its
    /// equation turned round (`Row::Turned`), each product's factors the
    /// other way (`Row::Swapped`), and nothing else changed. `page` is
    /// `toward`, what the step writes, over `said`'s bound letters, which a
    /// renaming then carries across. None where `spelt` changes nothing,
    /// or the two are not so.
    pub(in crate::metamath) fn spelt_back(
        &mut self,
        said: &Rpn,
        proof: Proof,
        toward: &Rpn,
        spelt: LemmaReading,
        scope: &Rpn,
        facts: &Facts,
    ) -> Checked<Option<(Rpn, Proof)>> {
        if !spelt.turned && !spelt.factors_swapped {
            return Ok(None);
        }
        // The step's letters put back to set.mm's, binder by binder.
        let (from, to) = (self.to_term(said), self.to_term(toward));
        let mut letters = Binding::new();
        let (mut a, mut b) = (&from, &to);
        while let (Some("wrex"), Some("wrex")) = (a.label(), b.label()) {
            if let (Some(x), Some(y)) = (
                a.children()[1].variable_symbol(),
                b.children()[1].variable_symbol(),
            ) {
                letters.insert(y, Term::var(x));
            }
            a = &a.children()[0];
            b = &b.children()[0];
        }
        let page = to.substitute(&letters);
        // The equation turned first, where it stands, and then each product
        // the other way: the two in turn, each as the record says.
        let (mut at, mut proof) = (said.clone(), proof);
        if spelt.turned {
            let Some(turned) = self.turned_inside(&from) else {
                return Ok(None);
            };
            let Built(across) = self.congruence(
                &from,
                &turned,
                scope,
                facts,
                None,
                &Leaf::Rows(vec![Row::Turned]),
            )?
            else {
                return Ok(None);
            };
            let next = self.rpn(&turned);
            proof = pf!(self.b; scope, at, next, proof, across, "mpbid");
            at = next;
        }
        let target = self.rpn(&page);
        if spelt.factors_swapped && at != target {
            let Built(across) = self.congruence(
                &self.to_term(&at),
                &page,
                scope,
                facts,
                None,
                &Leaf::Rows(vec![Row::Swapped]),
            )?
            else {
                return Ok(None);
            };
            proof = pf!(self.b; scope, at, target, proof, across, "mpbid");
            at = target;
        }
        Ok(Some((at, proof)))
    }
}

/// The places an obtained part's turned equations stand in the "there is"
/// it is a part of: its place there and each turn's place in the part
/// (`ObtainedPart::owed_at`, `Meeting::turns`). None of a part that has no
/// place of its own, a link of a chain.
fn turns_in_existence(part: &ObtainedPart) -> Vec<Vec<usize>> {
    match &part.owed_at {
        Some(at) => part
            .meeting
            .turns
            .iter()
            .map(|turn| [at.as_slice(), turn.as_slice()].concat())
            .collect(),
        None => Vec::new(),
    }
}

/// The parts a derivation of a whole-number row, a power or a term by
/// cases records, each with its own derivation, in order.
fn recorded_parts(shown: &Shown) -> Vec<&ShownPart> {
    match shown {
        Shown::Whole { parts, .. } => parts.iter().collect(),
        Shown::Powered { base, exponent } => vec![base, exponent],
        Shown::Cased { value, otherwise } => vec![value, otherwise],
        _ => Vec::new(),
    }
}
