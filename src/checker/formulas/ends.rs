//! What blocks owe, cases cited, places, chains and what holds.

use super::super::record::{PlaceShown, ShownBy};
use super::*;
use std::iter;

use crate::checker::record::MetTrees;
use crate::citing::{Cite, PlaceSystems};
use crate::corpus;
use crate::matching::{self, Context, Unfolds};
use crate::notations::MEMBERSHIP;
use crate::sorts::statement_definitions;
use crate::Route;

/// What one part of a block owes: the part, as its steps are numbered, the
/// sentences its last step claims, and how a message names the part.
pub(in crate::checker) struct Owed {
    pub(in crate::checker) part: Option<usize>,
    /// What the part owes, as its owner's method gives it.
    pub(in crate::checker) claim: Vec<Node>,
    /// What the part's last step ends on: the claim, or what the part's `by`
    /// line makes of it (`after_by`).
    pub(in crate::checker) ends: Ends,
    pub(super) called: String,
    /// How each `assume` line the part's `proof` block takes off its claim
    /// meets what the claim supposes there, by the line's number
    /// (`peel`); empty for a part that peels nothing.
    pub(in crate::checker) assumed_met: IndexMap<usize, Meeting>,
}

/// What a `proof` block owes once its openers are taken off its claim
/// (`peel`), with how each `assume` line met what the claim supposes.
pub(super) struct Peeled {
    /// The claim with each opener's layer taken off.
    pub(super) rest: Node,
    /// How each `assume` line, as the page writes it (the first tree), met
    /// what the claim supposes there (the second), by the line's number.
    pub(super) assumed_met: IndexMap<usize, Meeting>,
}

/// What the last step of a part ends on.
pub(in crate::checker) enum Ends {
    /// These sentences.
    Claim(Vec<Node>),
    /// A contradiction: the part is proved `by contradiction`, and
    /// `check_contradiction` sees its last step.
    Contradiction,
}

impl Owed {
    /// A part owing `claim`, whose last step ends on it.
    pub(super) fn new(part: Option<usize>, claim: Vec<Node>, called: String) -> Owed {
        Owed {
            part,
            ends: Ends::Claim(claim.clone()),
            claim,
            called,
            assumed_met: IndexMap::new(),
        }
    }
}

/// The last step of `part` of the block `owner` opens, one of its own and
/// not of a block inside it; None for a part with no steps.
pub(in crate::checker) fn last_of_part<'a>(
    thm: &'a Theorem,
    owner: &Step,
    part: Option<usize>,
) -> Option<&'a Step> {
    let depth = owner.number.depth() + 1;
    thm.steps.iter().rev().find(|s| {
        s.number.depth() == depth
            && s.number.prefix(depth - 1) == owner.number
            && s.part == part
    })
}

/// What each part of the block `owner` opens owes (`check_block_ends`):
/// none for a step opening no induction, `cases` or `proof` block, or one
/// whose claim does not read, which `check_formulas` reports. Each claim
/// is read with no define written out. A `proof` block whose claim has no
/// layer for an opener is the page's defect.
pub(in crate::checker) fn block_owes(
    owner: &Step,
    known: &Known,
) -> Checked<Vec<Owed>> {
    let Some(claim) = owner
        .claim
        .sentences()
        .iter()
        .map(|s| known.read_as_written(s))
        .collect::<Option<Vec<Node>>>()
    else {
        return Ok(Vec::new());
    };
    // A proof block and an induction prove one statement, which their
    // parts end on: a claim of several sentences is several steps.
    let method = owner.just.head.method();
    if matches!(method, Some(Method::Proof | Method::Induction)) && claim.len() != 1 {
        return Err(Problem::new(
            &known.thm.path,
            owner.line,
            format!(
                "{} opens a {} block and claims {} sentences; the block proves one, and each other sentence is a step of its own",
                owner.called(),
                owner.just.head,
                claim.len()
            ),
        ));
    }
    let owed = match (method, claim.as_slice()) {
        (Some(Method::Induction), [one]) => induction_owes(owner, one, known),
        (Some(Method::Cases), _) => (0..owner.parts.len())
            .map(|part| {
                let called = format!("case {} of {}", part + 1, owner.called());
                Owed::new(Some(part), claim.clone(), called)
            })
            .collect(),
        (Some(Method::Proof), [one]) => {
            let called = owner.called();
            let own = owner.opening(None).own;
            let peeled = peel(&called, &own, one, known)?;
            vec![Owed {
                assumed_met: peeled.assumed_met,
                ..Owed::new(
                    None,
                    vec![peeled.rest],
                    format!("the proof block of {called}"),
                )
            }]
        }
        // Each direction ends on the side of "A ↔ B" the other assumes; a
        // claim of another shape is `check_both_directions`'s to report.
        (Some(Method::BothDirections), [one])
            if one.notation() == BICONDITIONAL
                && one.children().len() == 2
                && owner.parts.len() == 2 =>
        {
            (0..2)
                .map(|n| {
                    let called = format!("direction {} of {}", n + 1, owner.called());
                    Owed::new(Some(n), vec![one.children()[1 - n].clone()], called)
                })
                .collect()
        }
        _ => Vec::new(),
    };
    owed.into_iter()
        .map(|o| after_by(owner, o, known))
        .collect()
}

/// Each part of an induction, a `cases` block and a `proof` block ends on
/// what it owes (`SYNTAX.md`, the methods that open a block): an
/// induction's base on the claim's statement at its start and its step on
/// the statement at k + 1; each case on the block's claim; a `proof` block
/// on its claim with what its `let` and `assume` lines took off it. A case
/// and a `proof` block may end instead on a step contradicting a line,
/// where what they assume cannot hold. `both directions` and
/// `contradiction` are checked where their other shapes are.
///
/// The two are compared as one formula (`Known::alike`), each read with no
/// define written out, so that a defined name is compared as it is written
/// on both sides.
pub fn check_block_ends(report: &mut Report, thm: &Theorem, known: &Known) {
    let read = |written: &Written| -> Option<Vec<Node>> {
        written
            .sentences()
            .iter()
            .map(|s| known.read_as_written(s))
            .collect()
    };
    for owner in &thm.steps {
        let owed = match block_owes(owner, known) {
            Ok(owed) => owed,
            Err(defect) => {
                report.problems.push(defect);
                continue;
            }
        };
        for Owed {
            part, ends, called, ..
        } in owed
        {
            let Some(last) = last_of_part(thm, owner, part) else {
                // A case that says it is the claim has no steps; any other
                // part with none shows nothing of what it owes.
                let claimed =
                    owner.openers.iter().any(|o| o.is_claim && o.part == part);
                if !claimed {
                    report.say(
                        &thm.path,
                        owner.line,
                        format!("{called} has no steps, so nothing shows what it owes"),
                    );
                }
                continue;
            };
            // A part proved `by contradiction` ends contradicting a line,
            // which `check_contradiction` sees.
            let Ends::Claim(claim) = ends else {
                continue;
            };
            // A case and a `proof` block whose assumption cannot hold end on
            // a contradiction; an induction's part never does.
            let contradicts = owner.closing(part) != Some(Method::Induction);
            if contradicts && (last.just.contradicting.is_some() || last.impossible) {
                continue;
            }
            // A last step whose reason matches no production may end its
            // part by a contradiction the reader did not take from it, so
            // what it ends on is not asked: it is told only that it does
            // not read.
            if last.just.unproduced.is_some() {
                continue;
            }
            let Some(ends) = read(&last.claim) else {
                continue;
            };
            // "A and B" is claimed by a step that says "A. B.", and the
            // other way round.
            let ends: Vec<Node> =
                ends.iter().flat_map(|n| known.conjuncts(n)).collect();
            let owes: Vec<Node> =
                claim.iter().flat_map(|n| known.conjuncts(n)).collect();
            let reached = ends.len() == owes.len()
                && ends.iter().zip(&owes).all(|(e, c)| known.alike(e, c));
            if !reached {
                let owes: Vec<String> = claim.iter().map(|c| known.print(c)).collect();
                report.say(
                    &thm.path,
                    last.line,
                    format!(
                        "{} ends {called}, which owes {}",
                        last.called(),
                        owes.join(". ")
                    ),
                );
            }
        }
    }
}

/// A sentence a step ends on, with the one it owes there: what a part of a
/// block owes of its last step, or what the theorem states of the proof's.
pub(super) struct Ending {
    pub(super) said: Node,
    pub(super) owed: Node,
    /// What the step ends, for a message: "the base", or the proof.
    pub(super) called: String,
    /// The step ends the proof, and `owed` is the theorem's conclusion.
    pub(super) ends_proof: bool,
}

/// What `step` ends owing, each sentence it says beside the one it owes:
/// for each part of a block it is the last step of (`check_block_ends`),
/// and for the proof where it is the last step (`check_last_step`). Empty
/// for any other step, and where the two do not say as many sentences.
pub(super) fn endings(thm: &Theorem, step: &Step, known: &Known) -> Vec<Ending> {
    let mut out = Vec::new();
    for owner in &thm.steps {
        let Ok(owed) = block_owes(owner, known) else {
            continue;
        };
        for Owed {
            part, ends, called, ..
        } in owed
        {
            let Ends::Claim(claim) = ends else {
                continue;
            };
            let last = last_of_part(thm, owner, part);
            if last.is_none_or(|l| l.line != step.line) {
                continue;
            }
            let said = conjuncts_read(&step.claim, known, |s| known.read_as_written(s));
            if let Some(said) = said {
                let owed = claim.iter().flat_map(|n| known.conjuncts(n)).collect();
                paired(said, owed, &called, &mut out);
            }
        }
    }
    // A theorem proved `by` a method ends with its block, which owes the
    // statement part by part, above; its own step, whose claim is the
    // statement, ends the proof, and owes it as written. Under a `suffices`
    // line the block owes the goal, and the line's step owes the statement,
    // as the last top-level step otherwise does.
    let by_method = thm.steps.first().is_some_and(Step::proves_theorem);
    let closing = thm.steps.iter().find(|s| s.number.is_closing());
    let last = thm.steps.iter().rev().find(|s| s.number.depth() == 1);
    let ends_proof = match (closing, by_method) {
        (Some(c), _) => c.line == step.line,
        (None, true) => step.proves_theorem(),
        (None, false) => last.is_some_and(|l| l.line == step.line),
    };
    if ends_proof {
        let stated = Written::new(&thm.conclusion, &thm.path, thm.line);
        let said = conjuncts_read(&step.claim, known, |s| known.read_as_written(s));
        let owed = conjuncts_read(&stated, known, |s| known.read_as_written(s));
        if let (Some(said), Some(owed)) = (said, owed) {
            let mut ending = Vec::new();
            paired(said, owed, "the proof", &mut ending);
            out.extend(ending.into_iter().map(|e| Ending {
                ends_proof: true,
                ..e
            }));
        }
    }
    out
}

/// How each step that ends a block, a part of one or the proof meets what it
/// owes there (`endings`), by the line of its justification: one meeting for
/// each part of its "and" in order, as the check paired them. A step whose parts do not
/// all meet what they owe has none, and the check reports it.
pub fn ended_meetings(thm: &Theorem, known: &Known) -> IndexMap<usize, Vec<Meeting>> {
    let mut out = IndexMap::new();
    for step in &thm.steps {
        let ends = endings(thm, step, known);
        if ends.is_empty() {
            continue;
        }
        let met: Option<Vec<_>> = ends
            .iter()
            .map(|e| known.alike_how(&e.said, &e.owed))
            .collect();
        if let Some(met) = met {
            out.insert(step.just.line, met);
        }
    }
    out
}

/// How the step ending the proof meets the conclusion as its statement
/// means it, with its defines written out (`sorts::statement_definitions`),
/// as set.mm states it, by the line of its justification
/// (`proof_end_read`): one meeting for each part of its "and". None for a
/// theorem whose statement writes no define out.
pub fn ended_written_out(
    thm: &Theorem,
    known: &Known,
) -> IndexMap<usize, Vec<Meeting>> {
    thm.steps
        .iter()
        .filter_map(|step| {
            let met = proof_end_read(thm, step, known)?;
            Some((step.just.line, met.into_iter().map(|m| m.meeting).collect()))
        })
        .collect()
}

/// How one part of a step's "and" meets what it owes where the step ends,
/// with the two trees compared.
pub struct EndMet {
    pub meeting: Meeting,
    /// The step's part, the first tree, and what it owes, the second.
    pub trees: MetTrees,
}

/// How `step`, where it ends the proof, meets the conclusion as the
/// statement means it, its defines written out
/// (`sorts::statement_definitions`), one for each part of its "and": each
/// define the step names is read out where the two differ, and the meeting
/// records where (`Meeting::unfolded`), so that each argument's domain is
/// asked there (`read_outs`). None where the step ends no proof, the
/// statement writes no define out, or a part does not meet, which the
/// check reports.
pub fn proof_end_read(
    thm: &Theorem,
    step: &Step,
    known: &Known,
) -> Option<Vec<EndMet>> {
    let ends: Vec<Ending> = endings(thm, step, known)
        .into_iter()
        .filter(|e| e.ends_proof)
        .collect();
    if ends.is_empty() {
        return None;
    }
    let stated = statement_definitions(thm, known.env, &known.sorts);
    if stated.is_empty() {
        return None;
    }
    let unfolds = Unfolds {
        defines: stated.clone(),
    };
    ends.iter()
        .map(|e| {
            let owed = known.valued(&e.owed, &stated);
            let meeting = known.alike_through(&e.said, &owed, Some(&unfolds))?;
            Some(EndMet {
                meeting,
                trees: MetTrees {
                    item: e.said.clone(),
                    claim: owed,
                },
            })
        })
        .collect()
}

/// The conjuncts of what `written` says (`Known::conjuncts`), each sentence
/// read by `read`; None where one does not read.
pub(super) fn conjuncts_read(
    written: &Written,
    known: &Known,
    read: impl Fn(&Sentence) -> Option<Node>,
) -> Option<Vec<Node>> {
    let mut out = Vec::new();
    for s in written.sentences() {
        out.extend(known.conjuncts(&read(&s)?));
    }
    Some(out)
}

/// Each sentence said beside the one owed in its place, into `out`, where
/// the two say as many.
pub(super) fn paired(
    said: Vec<Node>,
    owed: Vec<Node>,
    called: &str,
    out: &mut Vec<Ending>,
) {
    if said.len() != owed.len() {
        return;
    }
    for (said, owed) in said.into_iter().zip(owed) {
        out.push(Ending {
            said,
            owed,
            called: called.to_string(),
            ends_proof: false,
        });
    }
}

/// An identity element goes without saying where a step ends a part of a
/// block or the proof, and dropping one asks that what is left be a number
/// (`SYNTAX.md`, an identity element goes without saying): the base of an
/// induction claiming b(0) ≤ N where it owes b(0) + 0 ≤ N says b(0) is one,
/// by a line it cites or a requires line, where the page does not say it
/// once.
pub fn ends_unnumbered(
    report: &mut Report,
    thm: &Theorem,
    step: &Step,
    known: &Known,
    library: &Library,
) {
    let facts = known.parts(step, library).facts.clone();
    for Unnumbered { left, called } in ends_asking(thm, step, known, library, &facts) {
        report.say(
            &thm.path,
            step.line,
            format!(
                "{} ends {called} by dropping an identity element, and nothing says {} is a number; a requires line says it",
                step.called(),
                known.print(&left)
            ),
        );
    }
}

/// What dropping an identity element left where a step ends, and what it
/// ends.
pub struct Unnumbered {
    pub left: Node,
    pub(super) called: String,
}

/// What `step` ends on by dropping identity elements leaves that `facts`
/// do not say is a number and the page does not say once, each once
/// (`ends_unnumbered`). With no facts, what the step is asked to say.
pub fn ends_asking(
    thm: &Theorem,
    step: &Step,
    known: &Known,
    library: &Library,
    facts: &[Node],
) -> Vec<Unnumbered> {
    let mut out: Vec<Unnumbered> = Vec::new();
    for Ending {
        said, owed, called, ..
    } in endings(thm, step, known)
    {
        let (said, owed) = (said.clone(), owed.clone());
        if !known.alike(&said, &owed) {
            continue;
        }
        let mut dropped = identities_dropped(&owed, &said, known.ctx);
        dropped.extend(identities_dropped(&said, &owed, known.ctx));
        for left in not_numbers(dropped, &owed, &said, facts, &Cite::plain(library)) {
            if !out.iter().any(|u| known.alike(&u.left, &left)) {
                out.push(Unnumbered {
                    left,
                    called: called.clone(),
                });
            }
        }
    }
    out
}

/// `ends_unnumbered` of every step of the theorem.
pub fn check_ends_numbered(
    report: &mut Report,
    thm: &Theorem,
    known: &Known,
    library: &Library,
) {
    for step in &thm.steps {
        ends_unnumbered(report, thm, step, known, library);
    }
}

/// What an induction's parts owe: the base, the claim's statement at the
/// start the justification writes; the step, the statement at k + 1. A
/// claim not "for all k ∈ X, …" is `check_step_part`'s to report.
pub(super) fn induction_owes(owner: &Step, claim: &Node, known: &Known) -> Vec<Owed> {
    if claim.notation() != FOR_ALL || claim.children().len() != 3 {
        return Vec::new();
    }
    let letter = &claim.children()[0];
    let at = |value: Node| -> Node {
        let mut put = Binding::new();
        put.insert(letter.text(), value);
        substitute_apart_by(&claim.children()[2], &put, &known.env.g.binders())
    };
    // The start as the justification writes it, `starting at 0`; one that
    // does not read is the elaborator's to report.
    let start = owner.just.start.as_deref().and_then(|v| {
        let written = Written::new(v, &known.thm.path, owner.just.line);
        known.read_as_written(&written.formula().ok()?)
    });
    // Over the parts of a set the step owes the statement at Y ∪ {a}, a the
    // member its third line adds; over numbers, at k + 1.
    let next = match super::super::structure::parts_of(&claim.children()[1]) {
        None => Some(made(known.env.g, PLUS, vec![letter.clone(), numeral("1")])),
        Some(_) => member_added(owner, known).map(|a| {
            let one = made_by_name(known.env.g, SINGLETON, vec![a]);
            made(known.env.g, UNION, vec![letter.clone(), one])
        }),
    };
    let mut owed = Vec::new();
    for (part, (marker, _)) in owner.parts.iter().enumerate() {
        let (value, which) = match marker.as_str() {
            "base" => (start.clone(), "base"),
            "step" => (next.clone(), "step"),
            _ => continue,
        };
        if let Some(claim) = value.map(at) {
            owed.push(Owed::new(
                Some(part),
                vec![claim],
                format!("the {which} part of {}", owner.called()),
            ));
        }
    }
    owed
}

/// The member an induction over the parts of a set adds in its step part,
/// the a of its third line `let a ∈ X ∖ Y`; None where the part does not
/// open so, which `check_step_part` reports.
pub(super) fn member_added(owner: &Step, known: &Known) -> Option<Node> {
    let part = owner
        .parts
        .iter()
        .position(|(marker, _)| marker == "step")?;
    let lets: Vec<_> = owner
        .opening(Some(part))
        .own
        .into_iter()
        .filter(|o| o.kind == Intro::Let && !o.is_hypothesis)
        .collect();
    let [_, third] = lets.as_slice() else {
        return None;
    };
    let said = super::super::structure::let_said(third, known.thm, known)?;
    said.children().first().cloned()
}

/// What a `proof` block owes: `claim` with a "for all" taken off for each
/// `let` line of `opens` and an "if" for each `assume`, in the order they
/// open the block (`SYNTAX.md`, proof). A claim without the layer an opener
/// takes off is the page's defect, and so is a name that does not read;
/// `called` names the block's owner, or the part proved `by proof`, in the
/// message.
pub(super) fn peel(
    called: &str,
    opens: &[&Opener],
    claim: &Node,
    known: &Known,
) -> Checked<Peeled> {
    let path = &known.thm.path;
    let mut rest = claim.clone();
    let mut assumed_met = IndexMap::new();
    for o in opens {
        rest = match (o.kind, rest.notation()) {
            (Intro::Let, FOR_ALL_GROUPS) => at_a_group(called, o, &rest, known)?,
            (Intro::Let, FOR_ALL) if rest.children().len() == 3 => {
                let mut put = Binding::new();
                let opened = Introduction::read(o.body(path));
                if matches!(opened.form, Form::Group { .. }) {
                    return Err(Problem::new(
                        path,
                        o.line,
                        format!(
                            "{called} opens a proof block with a group, and its claim is about every member of {}",
                            known.print(&rest.children()[1])
                        ),
                    ));
                }
                let fixed = match opened.form {
                    Form::Member => opened.name().map(String::from),
                    _ => None,
                };
                // The block's letter ranges over the claim's domain: a
                // `let x ∈ ℝ` opening a claim about every x ∈ ℚ proves
                // something else (`SYNTAX.md`, proof: the claim's own `let`).
                let domain = known.systems_read(rest.children()[1].clone());
                let set = super::super::structure::let_said(o, known.thm, known)
                    .filter(|said| said.notation() == MEMBERSHIP)
                    .and_then(|said| said.children().get(1).cloned());
                if let Some(set) = set.filter(|s| !known.alike(s, &domain)) {
                    return Err(Problem::new(
                        path,
                        o.line,
                        format!(
                            "{called} opens a proof block with a letter in {}, and its claim is about every member of {}",
                            known.print(&set),
                            known.print(&domain)
                        ),
                    ));
                }
                let body = rest.children()[2].clone();
                match fixed {
                    Some(name) if name != rest.children()[0].text() => {
                        let named = Written::new(name, path, o.line)
                            .formula()
                            .and_then(|s| known.parse(&s))?;
                        put.insert(rest.children()[0].text(), named);
                        substitute_apart_by(&body, &put, &known.env.g.binders())
                    }
                    _ => body,
                }
            }
            (Intro::Let, FOR_ALL_SETS) if rest.children().len() == 2 => {
                rest.children()[1].clone()
            }
            (Intro::Assume, CONDITIONAL | IMPLICATION)
                if rest.children().len() == 2 =>
            {
                // What the block assumes is what the claim supposes, its
                // letters the block's (`SYNTAX.md`, `proof`).
                // "A. B" and "A and B" are one claim (`SYNTAX.md`).
                let body = o.body(path);
                let mut said = Vec::new();
                for s in body.sentences() {
                    said.push(known.parse(&s)?);
                }
                let assumed = match conjoined(known.env.g, said) {
                    Some(whole) => whole,
                    None => known.parse(&body.formula()?)?,
                };
                let Some(meeting) = known.alike_how(&assumed, &rest.children()[0]) else {
                    return Err(Problem::new(
                        path,
                        o.line,
                        format!(
                            "{called} opens a proof block assuming {}, and its claim supposes {}",
                            known.print(&assumed),
                            known.print(&rest.children()[0])
                        ),
                    ));
                };
                assumed_met.insert(o.line, meeting);
                rest.children()[1].clone()
            }
            (Intro::Let, _) => {
                return Err(Problem::new(
                    path,
                    o.line,
                    format!(
                        "{called} opens a proof block with a let line, and its claim says nothing of every such name"
                    ),
                ))
            }
            _ => {
                return Err(Problem::new(
                    path,
                    o.line,
                    format!(
                        "{called} opens a proof block with an assume line, and its claim supposes nothing there"
                    ),
                ))
            }
        };
    }
    Ok(Peeled { rest, assumed_met })
}

/// What "for all groups K with operation · and identity i, B" owes under the
/// `let` line `o` of a block, `let L be a group with operation · and identity
/// c`: B of L and c. A line that lets anything else is the page's defect, and
/// so is one that lets a finite group, since the claim is about every group.
fn at_a_group(called: &str, o: &Opener, claim: &Node, known: &Known) -> Checked<Node> {
    let path = &known.thm.path;
    let refused = |lets: &str| {
        Err(Problem::new(
            path,
            o.line,
            format!(
                "{called} opens a proof block with {lets}, and its claim is about every group"
            ),
        ))
    };
    let (group, identity) = match Introduction::read(o.body(path)).form {
        Form::Group { finite: true, .. } => return refused("a finite group"),
        Form::Group {
            group, identity, ..
        } => (group, identity),
        _ => return refused("a let line that lets no group"),
    };
    let [theirs, their_identity, body] = claim.children() else {
        return refused("a let line that lets a group alone");
    };
    let mut put = Binding::new();
    for (bound, name) in [(theirs, group), (their_identity, identity)] {
        let named = Written::new(name, path, o.line)
            .formula()
            .and_then(|s| known.parse(&s))?;
        put.insert(bound.text(), named);
    }
    Ok(substitute_apart_by(body, &put, &known.env.g.binders()))
}

/// What a part owes, with what its `by` line makes of it (`Owed::ends`):
/// under `by proof`, the claim with the part's inner `let` and `assume`
/// lines taken off (`peel`); under `by contradiction`, a contradiction.
pub(super) fn after_by(owner: &Step, owed: Owed, known: &Known) -> Checked<Owed> {
    let opening = owner.opening(owed.part);
    let Some(by) = opening.by else {
        return Ok(owed);
    };
    let called = owner.part_called(owed.part);
    let (ends, assumed_met) = match (by.method, owed.claim.as_slice()) {
        (Method::Contradiction, _) => (Ends::Contradiction, IndexMap::new()),
        (_, [one]) => {
            let peeled = peel(&called, &opening.inner, one, known)?;
            (Ends::Claim(vec![peeled.rest]), peeled.assumed_met)
        }
        (_, many) => {
            return Err(Problem::new(
                &known.thm.path,
                by.line,
                format!(
                    "{called} is proved by `proof` and owes {} sentences; a proof block proves one",
                    many.len()
                ),
            ))
        }
    };
    let mut owed = owed;
    owed.assumed_met.extend(assumed_met);
    Ok(Owed { ends, ..owed })
}

/// A `cases` block cites one line, and that line claims the cases'
/// assumptions joined by "or", in the order the parts take them
/// (`SYNTAX.md`). A line with that disjunction as one part of what it says
/// is not it. The two are compared as one formula (`Known::alike`): an
/// equation or an order may be written either way round, and the cases keep
/// the order of the "or". A block citing several lines has one case for
/// each combination of a side of each, the first line's sides varying
/// slowest and the last's fastest, and each case assumes its sides in the
/// order the lines are cited; each line then claims its own sides joined
/// by "or".
pub fn check_cases_cited(report: &mut Report, thm: &Theorem, known: &Known) {
    for owner in &thm.steps {
        let said = match cases_read(owner, thm, known) {
            CasesRead::Refused { cited } => format!(
                "{} takes its cases from {cited}, which does not claim their assumptions joined by \"or\", in the order the cases take them",
                owner.called()
            ),
            CasesRead::Uncombined { lines } => format!(
                "{} splits on {}, and its cases do not each assume a side of each line in that order, every combination once, {}'s sides varying slowest",
                owner.called(),
                lines.join(", "),
                lines[0]
            ),
            CasesRead::Unread | CasesRead::Found(_) => continue,
        };
        report.say(&thm.path, owner.just.line, said);
    }
}

/// What a `cases` step splits, by the line of its justification
/// (`record::CasesSplit`, one for each line it cites), as
/// `check_cases_cited` finds it.
pub fn cases_splits(thm: &Theorem, known: &Known) -> IndexMap<usize, Vec<CasesSplit>> {
    let mut out = IndexMap::new();
    for owner in &thm.steps {
        if let CasesRead::Found(splits) = cases_read(owner, thm, known) {
            out.insert(owner.just.line, splits);
        }
    }
    out
}

/// How a step reads the lines its cases split (`cases_read`).
enum CasesRead {
    /// No `cases` step, or one whose line or assumptions another check
    /// reports.
    Unread,
    /// Each line and how the cases' assumptions of it joined by "or" meet
    /// it.
    Found(Vec<CasesSplit>),
    /// The line, `cited`, does not claim the cases' assumptions joined.
    Refused { cited: String },
    /// Of several lines, the cases are not every combination of a side of
    /// each, in order.
    Uncombined { lines: Vec<String> },
}

/// The lines a `cases` step splits and where in each the cases'
/// assumptions joined by "or" stand, met as the page writes the line, or
/// with the defines it cites written out.
fn cases_read(owner: &Step, thm: &Theorem, known: &Known) -> CasesRead {
    if !owner.just.head.is(Method::Cases) {
        return CasesRead::Unread;
    }
    // The lines split are those the step cites that are not defines; a
    // define cited beside them reads its name (What a cited line says).
    let mut lines: Vec<&String> = owner
        .just
        .refs
        .iter()
        .filter(|r| !names_define(thm, r))
        .collect();
    if lines.is_empty() {
        lines.extend(owner.just.refs.first());
    }
    // Each case's assumptions as formulas, in the order the page writes
    // them, with their identity elements dropped (`SYNTAX.md`, "An identity
    // element goes without saying"): x = 0 + 1 assumes the side x = 1.
    let mut parts: Vec<Vec<&Opener>> = Vec::new();
    for o in owner
        .openers
        .iter()
        .filter(|o| o.kind == Intro::Assume && !o.after_by)
    {
        let Some(part) = o.part else { continue };
        if parts.len() <= part {
            parts.resize(part + 1, Vec::new());
        }
        parts[part].push(o);
    }
    if parts.is_empty() || parts.iter().any(Vec::is_empty) {
        return CasesRead::Unread;
    }
    let assumed: Option<Vec<Vec<Node>>> = parts
        .iter()
        .map(|own| {
            own.iter()
                .map(|o| {
                    let node = known.whole_as_written(&o.body(&thm.path))?;
                    Some(matching::bare(&node, known.ctx))
                })
                .collect()
        })
        .collect();
    let Some(assumed) = assumed else {
        return CasesRead::Unread;
    };
    let fits = assumed.iter().all(|a| a.len() == lines.len());
    let sides = match (lines.as_slice(), fits) {
        ([], _) => return CasesRead::Unread,
        ([only], false) => {
            return CasesRead::Refused {
                cited: (*only).clone(),
            }
        }
        (_, true) => combined(&assumed, known),
        (_, false) => None,
    };
    let Some(Combined { sides, met }) = sides else {
        return CasesRead::Uncombined {
            lines: lines.iter().map(|l| (*l).clone()).collect(),
        };
    };
    let mut splits = Vec::new();
    for (j, (cited, sides)) in lines.into_iter().zip(sides).enumerate() {
        match line_split(owner, cited, sides, known) {
            Route::Built(Some(mut split)) => {
                split.met = met
                    .iter()
                    .filter(|(at, _)| at.line == j)
                    .map(|(at, how)| (parts[at.case][j].line, how.clone()))
                    .collect();
                splits.push(split);
            }
            Route::Built(None) => {
                return CasesRead::Refused {
                    cited: cited.clone(),
                }
            }
            Route::Declined(_) => return CasesRead::Unread,
        }
    }
    CasesRead::Found(splits)
}

/// The sides of each line a `cases` step splits, in the order it cites
/// them, read off its cases' assumptions, one assumption per line in each
/// case: every combination of a side of each line, the first line's sides
/// varying slowest. None where the cases are not that. Under one line
/// every case is a side.
///
/// A side is as the first case assuming it writes it, and another case
/// assumes it where its assumption is one formula with it (`Known::alike`),
/// `1 = x` beside `x = 1`; how each that is not spelt as the side meets it
/// is kept, by the case and the line (`Combined::met`).
fn combined(assumed: &[Vec<Node>], known: &Known) -> Option<Combined> {
    let counts = side_counts(assumed, known)?;
    let strides: Vec<usize> = (0..counts.len())
        .map(|j| counts[j + 1..].iter().product())
        .collect();
    // Case k assumes side (k / stride) mod count of line j, which the case
    // k' = side × stride writes first.
    let first_of = |k: usize, j: usize| ((k / strides[j]) % counts[j]) * strides[j];
    let mut met = IndexMap::new();
    for (k, own) in assumed.iter().enumerate() {
        for (j, said) in own.iter().enumerate() {
            let side = &assumed[first_of(k, j)][j];
            if said.spelt_alike(side) {
                continue;
            }
            met.insert(CasePlace { case: k, line: j }, known.alike_how(said, side)?);
        }
    }
    let sides = counts
        .iter()
        .zip(&strides)
        .enumerate()
        .map(|(j, (&count, &stride))| {
            (0..count).map(|i| assumed[i * stride][j].clone()).collect()
        })
        .collect();
    Some(Combined { sides, met })
}

/// How many sides each line a `cases` step splits has, read off its cases'
/// assumptions as `combined` reads them: each side of the first line heads
/// a run of as many cases as the later lines have combinations, the first
/// run being those whose first assumption is one formula with the first
/// case's. None where the cases are not runs so.
fn side_counts(assumed: &[Vec<Node>], known: &Known) -> Option<Vec<usize>> {
    let first = assumed.first()?;
    if first.len() == 1 {
        return Some(vec![assumed.len()]);
    }
    let m = assumed
        .iter()
        .take_while(|a| known.alike(&a[0], &first[0]))
        .count();
    if m < 2 || !assumed.len().is_multiple_of(m) || assumed.len() / m < 2 {
        return None;
    }
    let rest: Vec<Vec<Node>> = assumed[..m].iter().map(|a| a[1..].to_vec()).collect();
    let mut counts = vec![assumed.len() / m];
    counts.extend(side_counts(&rest, known)?);
    Some(counts)
}

/// What `combined` reads off a `cases` step's assumptions.
struct Combined {
    /// The sides of each line, in the order the step cites the lines.
    sides: Vec<Vec<Node>>,
    /// How each case's assumption of a line that is not spelt as the side it
    /// assumes meets that side, the assumption the first tree.
    met: IndexMap<CasePlace, Meeting>,
}

/// One assumption of a `cases` step: the case, from 0, and the line split,
/// from 0 in the order the step cites them.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct CasePlace {
    case: usize,
    line: usize,
}

/// How the cases' assumptions of one line, `sides`, joined by "or", meet
/// the line `cited`: Built(None) where the line does not claim them, and
/// Declined where the line or the sides do not read, which another check
/// reports.
fn line_split(
    owner: &Step,
    cited: &str,
    sides: Vec<Node>,
    known: &Known,
) -> Route<Option<CasesSplit>> {
    // A reference to nothing is `check_references`'s to report.
    let scope = known.scope(owner);
    let Some(said) = scope.get(cited) else {
        return Route::no("the step cites no such line");
    };
    let count = sides.len();
    let Some(want) = disjoined(known.env.g, sides) else {
        return Route::no("the cases assume nothing to join");
    };
    if !known.reads(said) {
        return Route::no("the line does not read");
    }
    // The line as a whole (`SYNTAX.md`, `cases`): its one sentence, or
    // that sentence read at a block's letter, or its sentences joined.
    let unfolds = known.unfolds_step(owner);
    let says = known.says(said);
    let sentences = says
        .iter()
        .filter(|s| matches!(s.from, SaidFrom::Sentence(_)))
        .count();
    let own = known.sentence_count(said);
    let whole = says.iter().filter(|s| match s.from {
        SaidFrom::Whole => true,
        SaidFrom::Sentence(_) | SaidFrom::AtLetter { part: None, .. } => sentences == 1,
        _ => false,
    });
    for s in whole {
        let Some(meeting) = known.alike_through(&want, &s.written, Some(&unfolds))
        else {
            continue;
        };
        if let Some(at) = super::super::citations::placed(cited, s, &says, own) {
            return Route::Built(Some(CasesSplit {
                at,
                meeting,
                sides: count,
                met: IndexMap::new(),
            }));
        }
    }
    Route::Built(None)
}

/// Whether `label` names a define of `thm`.
pub(super) fn names_define(thm: &Theorem, label: &str) -> bool {
    thm.defines.iter().any(|d| d.label == label)
}

/// One link of a calculation: the line, with the term it continues from.
pub struct Link {
    /// The term the line before reaches, or the first line's first.
    pub from: Written,
    pub line: ChainLine,
}

/// The terms a link joins, each read as written (`Link::parts`).
pub struct LinkParts {
    pub from: Node,
    pub to: Node,
    /// The modulus of a congruence.
    pub modulus: Option<Node>,
}

impl Link {
    /// The terms the link joins, read as written; None where one does not
    /// read, which `check_formulas` reports.
    pub fn parts(&self, known: &Known) -> Option<LinkParts> {
        let read = |w: &Written| known.read_as_written(&w.formula().ok()?);
        let modulus = match &self.line.modulus {
            Some(n) => Some(read(n)?),
            None => None,
        };
        Some(LinkParts {
            from: read(&self.from)?,
            to: read(&self.line.term)?,
            modulus,
        })
    }

    /// `parts` joined by the line's relation (`page::related`), or why
    /// they do not join.
    pub fn related(&self, parts: &LinkParts, known: &Known) -> Checked<Node> {
        let at = (self.line.term.path(), self.line.line);
        related(
            known.env.g,
            &known.sorts,
            &self.line.relation,
            &parts.from,
            &parts.to,
            parts.modulus.as_ref(),
            at,
        )
    }

    /// What the link claims, `from rel to`, with its modulus where the
    /// relation is a congruence, read as written; None where a part does
    /// not read (`check_formulas`), or the parts do not join by the line's
    /// relation (`check_chain_joins`, `check_chain_congruences`).
    pub fn claim(&self, known: &Known) -> Option<Node> {
        let parts = self.parts(known)?;
        self.related(&parts, known).ok()
    }
}

/// A chain with a congruence in it says its modulus on each `≡` line and on
/// no other, says the same one on all of them, has no `≤` or `<`, since an
/// order and a congruence join into nothing, and once a line says `≡` does
/// not go back to `=` (`GRAMMAR.md`, calculation chains).
/// A notation whose definition lets its places in a number system, d and
/// n of "d divides n" in ℤ, p of "p is prime" in ℕ, a, b and n of
/// a ≡ b (mod n) in ℤ (`citing::PlaceSystems`), asks each term a step puts
/// there to be in that system: said once, by a line the step names, or
/// beside one in an equation such a line says
/// (`methods::membership::atom_held`). A chain that says ≡ joins all its
/// terms into one congruence, so each of them is asked an integer, as an
/// order's chain has its atoms real (`check_transitivity`). Each step shows
/// its own terms, a backend reading a step by the lines it names: a term a
/// cited line holds at such a place is asked again. A step citing an item
/// claims what the item concludes, whose `let` lines ask it; and a step
/// that only reads its lines again (`restates`) puts no new term anywhere. a^(p − 1) ≡ 1 (mod p) of a ∈ ℤ and p ∈ ℕ, reached by
/// substitution, asks a line saying p − 1 ∈ ℕ₀.
pub fn check_place_systems(
    report: &mut Report,
    thm: &Theorem,
    known: &Known,
    library: &Library,
) {
    for step in &thm.steps {
        for a in places_at(step, known, library).unshown {
            report.say(
                &thm.path,
                step.just.line,
                format!(
                    "nothing says {} ∈ {}, which {} puts where its notation asks one",
                    known.print(&a.term),
                    a.system.sign(),
                    step.called()
                ),
            );
        }
    }
}

/// The terms a step puts where a notation asks a number system
/// (`check_place_systems`): those it shows are in it, each with how, and
/// those it does not, each once.
pub struct PlacesAt {
    pub shown: Vec<super::super::record::PlaceShown>,
    pub(super) unshown: Vec<PlaceAsked>,
}

/// `PlacesAt` of one step; none for a step the rule asks nothing of.
pub fn places_at(step: &Step, known: &Known, library: &Library) -> PlacesAt {
    let mut out = PlacesAt {
        shown: Vec::new(),
        unshown: Vec::new(),
    };
    let places = library.place_systems();
    {
        if step.just.cited_item().is_some() || restates(step) {
            return out;
        }
        let Some(claimed) = known.whole_as_written(&step.claim) else {
            return out; // `check_formulas` says it does not read
        };
        // A name a define in scope gives a term is that term, b of `let b =
        // ∏(r ∈ S) r` (`SYNTAX.md`, a defined name is what it names), cited
        // or not: a substitution carries the name where its lines write it.
        // A function's define keeps its name, typed as its kind says.
        let defined = known.citing(&terms_defined_in_scope(step, known));
        let claimed = known.valued(&claimed, &defined);
        let links = chain_links(&step.just, &known.thm.path);
        let mut asked = Vec::new();
        let mut lines = Vec::new();
        let mut line_of = Vec::new();
        if links.is_empty() {
            places_asked(
                &claimed,
                step.openers.is_empty(),
                &places,
                &library.ctx,
                &mut asked,
            );
            let into = step.just.into.as_ref().map(|p| p.named().to_string());
            for (i, r) in step.just.refs.iter().chain(into.as_ref()).enumerate() {
                for said in cited_says(step, r, known) {
                    lines.push(said);
                    line_of.push(i);
                }
            }
        } else {
            for l in links.iter().filter_map(|l| l.claim(known)) {
                places_asked(&l, false, &places, &library.ctx, &mut asked);
            }
            if links.iter().any(|l| l.line.relation == "≡") {
                let read = |w: &Written| known.read_as_written(&w.formula().ok()?);
                let terms = links
                    .first()
                    .and_then(|l| read(&l.from))
                    .into_iter()
                    .chain(links.iter().filter_map(|l| read(&l.line.term)));
                asked.extend(terms.map(|term| PlaceAsked {
                    term,
                    system: System::Z,
                }));
            }
            for (i, l) in links.iter().enumerate() {
                for said in cited_says(step, &l.line.cite, known) {
                    lines.push(said);
                    line_of.push(i);
                }
            }
        }
        if asked.is_empty() {
            return out;
        }
        let read = ClosureRead::new(claimed, lines, line_of);
        let whole = ClosureClaim::step(step);
        let held = MembershipIn::of(&whole, &read, known);
        let place = |fact: &Node| {
            super::rows::stated_place(&whole, &held, fact, known, library)
        };
        let given = held.given(&library.targets, known);
        for a in asked {
            let once =
                |s: &PlaceAsked| s.system == a.system && known.alike(&s.term, &a.term);
            let shown_once = |s: &super::super::record::PlaceShown| {
                s.system == a.system && known.alike(&s.term, &a.term)
            };
            if out.unshown.iter().any(once) || out.shown.iter().any(shown_once) {
                continue;
            }
            let Some(shown) = methods_membership::shown(&a.term, a.system, &given)
            else {
                out.unshown.push(a);
                continue;
            };
            let by = match super::super::record::Besides::of(&shown, &place) {
                Some(b) => ShownBy::Beside(Box::new(b)),
                None => ShownBy::Said,
            };
            out.shown.push(PlaceShown {
                term: a.term,
                system: a.system,
                by,
            });
        }
    }
    out
}

/// The labels of the defines in scope at `step` that name a term and say
/// no kind of number: `let b = ∏(r ∈ S) r`, and not `let f(a) = …` or `let
/// p = k + 1, a positive integer`, whose name is in its kind's system as a
/// letter is.
pub(super) fn terms_defined_in_scope(step: &Step, known: &Known) -> Vec<String> {
    let thm = known.thm;
    thm.defines
        .iter()
        .enumerate()
        .filter(|(i, _)| known.shape().define_in_scope(thm, *i, step))
        .filter(|(_, d)| {
            matches!(corpus::define_parts(&d.text),
                Built(DefineParts::One(one))
                    if one.params.is_empty() && one.kind.is_none())
        })
        .map(|(_, d)| d.label.clone())
        .collect()
}

/// A term put at a place of a notation, and the number system the place
/// is in.
pub(super) struct PlaceAsked {
    pub(super) term: Node,
    pub(super) system: System,
}

/// Every term `claim` puts at a place `places` gives a number system,
/// with that system. A term holding a letter a binder in the claim binds
/// speaks of what no fact of the step can, and is left out, but for the
/// member of a step said of every member (`at_member`), whose facts put it
/// in its set.
pub(super) fn places_asked(
    claim: &Node,
    at_member: bool,
    places: &PlaceSystems,
    ctx: &Context,
    out: &mut Vec<PlaceAsked>,
) {
    let body = match (at_member, claim.notation(), claim.children()) {
        (true, FOR_ALL, [_, _, body]) => body,
        _ => claim,
    };
    let mut bound = BTreeSet::new();
    super::super::citations::letters_bound(body, ctx, &mut bound);
    for node in body.walk() {
        let Some(systems) = places.get(&node.notation()) else {
            continue;
        };
        for (term, system) in node.children().iter().zip(systems.iter()) {
            if let (Some(system), true) = (system, term.names().is_disjoint(&bound)) {
                out.push(PlaceAsked {
                    term: term.clone(),
                    system: *system,
                });
            }
        }
    }
}

/// Whether a step's claim is what the lines it names say, read again and
/// putting no new term anywhere: a line read at a value (`instantiate`),
/// a line said again (`restate`), lines put together (`join`), the names a
/// "there is" line gives (`obtain`), or what its cases or its block show,
/// whose own lines are checked where they stand.
pub(super) fn restates(step: &Step) -> bool {
    [
        Method::Instantiate,
        Method::Restate,
        Method::Obtain,
        Method::Join,
        Method::Cases,
        Method::Proof,
        Method::Induction,
        Method::BothDirections,
        Method::Contradiction,
    ]
    .into_iter()
    .any(|m| step.just.head.is(m))
}

/// Each calculation row joins the term before it to its own by its relation
/// (`page::related`): `{1} ≤ {2}` reads each term and joins two sets by an
/// order, which does not read, and is reported here, where `Link::claim`
/// gives no claim for it. A relation or modulus a chain does not join by is
/// `check_chain_congruences`'s, and a term that does not read
/// `check_formulas`'s.
pub fn check_chain_joins(report: &mut Report, thm: &Theorem, known: &Known) {
    for step in &thm.steps {
        for link in chain_links(&step.just, &thm.path) {
            let joins = matches!(
                (link.line.relation.as_str(), &link.line.modulus),
                ("=" | "≤" | "<" | "≥" | ">", None) | ("≡", Some(_))
            );
            if !joins {
                continue;
            }
            let Some(parts) = link.parts(known) else {
                continue;
            };
            if link.related(&parts, known).is_err() {
                let (from, to) = (known.print(&parts.from), known.print(&parts.to));
                report.say(
                    &thm.path,
                    link.line.line,
                    format!(
                        "a link of {} joins {from} to {to} by {}, which does not join {} and {}",
                        step.called(),
                        link.line.relation,
                        parts.from.sort().describe(),
                        parts.to.sort().describe()),
                );
            }
        }
    }
}

pub fn check_chain_congruences(report: &mut Report, thm: &Theorem) {
    for step in &thm.steps {
        let links = chain_links(&step.just, &thm.path);
        let mut said: Option<&str> = None;
        for Link { line: link, .. } in &links {
            if said.is_some() && link.relation == "=" {
                report.say(
                    &thm.path,
                    link.line,
                    format!(
                        "a link of {} says = after a congruence; once a chain says ≡ every line after says ≡",
                        step.called()
                    ),
                );
            }
            let modulus = link.modulus.as_ref().map(Written::text);
            match (link.relation.as_str(), modulus) {
                ("≡", None) => report.say(
                    &thm.path,
                    link.line,
                    format!(
                        "a link of {} says ≡ and not what modulo; write it after the term, as (mod n)",
                        step.called()
                    ),
                ),
                ("≡", Some(n)) => match said {
                    Some(first) if first != n => report.say(
                        &thm.path,
                        link.line,
                        format!(
                            "a link of {} is a congruence modulo {n}, and an earlier one modulo {first}; a chain's congruences are modulo one number",
                            step.called()
                        ),
                    ),
                    _ => said = Some(n),
                },
                (_, Some(n)) => report.say(
                    &thm.path,
                    link.line,
                    format!(
                        "a link of {} says (mod {n}) after a relation that is not ≡",
                        step.called()
                    ),
                ),
                _ => {}
            }
        }
        let ordered = links
            .iter()
            .any(|l| ["≤", "<", "≥", ">"].contains(&l.line.relation.as_str()));
        if said.is_some() && ordered {
            report.say(
                &thm.path,
                step.line,
                format!(
                    "{} joins a congruence with an order, and the two join into nothing",
                    step.called()
                ),
            );
        }
    }
}

/// Each link of a calculation, as the skeleton cuts it (`corpus::chain`):
/// the first line's from its first term, each later one's from the term
/// the line before reaches. A chain whose first line names no relation is
/// the elaborator's to report, and has no links here.
pub fn chain_links(just: &Justification, path: &str) -> Vec<Link> {
    let Some(Ok(chain)) = chain(just, path) else {
        return Vec::new();
    };
    let mut from = chain.start;
    let mut out = Vec::new();
    for line in chain.lines {
        let next = line.term.clone();
        out.push(Link { from, line });
        from = next;
    }
    out
}

/// Whether two terms differ only in pieces with no letter in them.
///
/// `2/1 − 2/(n + 1)` and `2 − 2/(n + 1)` differ in `2/1` against `2`, and a
/// chain link between them uses that fact and no other. The terms are walked
/// in step; where they part, both pieces must be numerals alone. Each is
/// read with its identity elements dropped (`SYNTAX.md`, "An identity
/// element goes without saying": a calculation's links), so j + 0 + (1 + 1)
/// and j + 2 part only at 1 + 1 against 2.
pub(super) fn changed_closed(link: &Link, known: &Known) -> bool {
    let read = |term: &Written| {
        let node = known.read_as_written(&term.formula().ok()?)?;
        // In standard form, so that a term written two ways is one: `x⁰` and
        // `x^0` (`GRAMMAR.md`, Tokens).
        Some(matching::standard(
            &matching::bare(&node, known.ctx),
            known.ctx,
        ))
    };
    let (Some(one), Some(other)) = (read(&link.from), read(&link.line.term)) else {
        return false;
    };
    fn alike(a: &Node, b: &Node) -> bool {
        if a.spelt_alike(b) {
            return true;
        }
        if a.names().is_empty() && b.names().is_empty() {
            return true;
        }
        if a.notation() != b.notation()
            || a.text() != b.text()
            || a.children().len() != b.children().len()
        {
            return false;
        }
        a.children()
            .iter()
            .zip(b.children().iter())
            .all(|(x, y)| alike(x, y))
    }
    alike(&one, &other)
}

/// What `arithmetic` claims holds when it is worked out (`METHODS.md`,
/// arithmetic): a step's claim and a requires line's fact of numerals alone
/// are decided (`methods::field::decide_closed`), and one that is false, or
/// asks a value that is no number, is reported. A claim with a letter in it
/// is not decided here, and `check_closed_arithmetic` says where it may not
/// stand.
pub fn check_arithmetic_holds(
    report: &mut Report,
    thm: &Theorem,
    known: &Known,
    targets: &Targets,
) {
    let shown = |fact: &Written| match arithmetic_worked(fact, known, targets) {
        Worked::Holds => Shown::Holds,
        Worked::Fails(why) => Shown::Unshown(why),
        Worked::Undecided => Shown::Unread,
    };
    for step in &thm.steps {
        check_shown_by(report, thm, step, Method::Arithmetic, known, &shown);
        // A link naming `arithmetic` changes pieces of numerals alone
        // (`check_closed_arithmetic`), each one equal to what it becomes.
        for link in chain_links(&step.just, &thm.path) {
            if link.line.cite != "arithmetic" {
                continue;
            }
            if let Some(why) = link_pieces_unworked(&link, known, targets) {
                report.say(
                    &thm.path,
                    link.line.line,
                    format!(
                        "a link of {} names arithmetic for {}, which {why}",
                        step.called(),
                        link.line.quoted(&link.from)
                    ),
                );
            }
        }
    }
}

/// What a method working out closed facts, `arithmetic` or `real
/// arithmetic`, says of one.
pub(super) enum Shown {
    Holds,
    /// It does not hold, or is not the method's, and why.
    Unshown(String),
    /// It is no fact the method reads, which leaves the step undecided.
    Unread,
}

/// A step whose reason is `method`, by what the method says of its claim
/// (`shown`): a claim it does not read is undecided, and one it does not
/// show is reported with why. A requires line naming `method` is checked as
/// the step it would be (`checker::check_reasons_as_steps`).
pub(super) fn check_shown_by(
    report: &mut Report,
    thm: &Theorem,
    step: &Step,
    method: Method,
    known: &Known,
    shown: &dyn Fn(&Written) -> Shown,
) {
    if step.just.head.is(method) {
        match shown(&step.claim) {
            Shown::Holds => {}
            Shown::Unread => match decided_elsewhere(step, known) {
                Some(said) => {
                    let said = format!("{} {said}", step.claim_text());
                    report.say(&thm.path, step.just.line, said);
                }
                None => report.undecided(&thm.path, method, step),
            },
            // A line marked impossible is reached by its reasons from the
            // lines they cite, and the marker is what finds it false
            // (`SYNTAX.md`, contradiction): the method as its reason proves
            // only what is true, and cites nothing to reach it from.
            Shown::Unshown(_) if step.impossible => report.say(
                &thm.path,
                step.just.line,
                format!(
                    "{} is marked impossible and gives {} as its reason, which proves only what is true; a line marked impossible is reached by its reasons from the lines they cite",
                    step.called(),
                    method.as_str()
                ),
            ),
            Shown::Unshown(why) => report.say(
                &thm.path,
                step.just.line,
                format!(
                    "{} claims {}, which {why}",
                    step.called(),
                    step.claim_text()
                ),
            ),
        }
    }
}

/// Each step giving `algebra` or `inequalities` for a claim that `method`
/// works out (`worked_out`, true or false where it decides every
/// sentence), a requires line among them as the step it would be: a true
/// one cites `method`, and a false one is stated only by a line marked
/// impossible, which states a false fact its method reaches from the lines
/// it cites and which `method` would refuse (`METHODS.md`, arithmetic,
/// Boundary).
pub(super) fn check_closed_by(
    report: &mut Report,
    thm: &Theorem,
    method: Method,
    worked_out: &dyn Fn(&Written) -> Option<bool>,
) {
    let name = method.as_str();
    let why = |holds: bool, what: &str| {
        if holds {
            format!(
                "which {name} can work out; a {what} {name} can work out cites {name}"
            )
        } else {
            format!(
                "which {name} finds false; a false {what} with no letter is stated only by the last line of a contradiction, marked impossible"
            )
        }
    };
    for step in &thm.steps {
        let just = &step.just;
        if (just.head.is(Method::Algebra) || just.head.is(Method::Inequalities))
            && !step.impossible
        {
            if let Some(holds) = worked_out(&step.claim) {
                report.say(
                    &thm.path,
                    just.line,
                    format!(
                        "{} gives {} for {}, {}",
                        step.called(),
                        just.head,
                        step.claim_text(),
                        why(holds, "claim")
                    ),
                );
            }
        }
    }
}

/// Why a link naming `arithmetic` does not hold where it is worked out: a
/// link of numerals alone is false or has no value; an equation's each
/// piece of numerals alone it changes, said equal to what it becomes, is.
/// A link of another relation with a letter in it is not worked out here:
/// its pieces need not be equal, `x + 2 < x + 3`, nor a congruence's. None
/// where it holds, or a side does not read, which the elaborator reports.
pub(super) fn link_pieces_unworked(
    link: &Link,
    known: &Known,
    targets: &Targets,
) -> Option<String> {
    let claim = link.claim(known)?;
    if claim.names().is_empty() {
        return fact_unworked(&claim, known, targets);
    }
    // The pieces are where the two sides part with their identity elements
    // dropped, as `changed_closed` reads them.
    let claim = matching::bare(&claim, known.ctx);
    let (EQUALITY, [one, other]) = (claim.notation(), claim.children()) else {
        return None;
    };
    let mut pieces = Vec::new();
    closed_pieces(one, other, known, &mut pieces);
    pieces.into_iter().find_map(|Piece { was, now }| {
        fact_unworked(&made(known.env.g, EQUALS, vec![was, now]), known, targets)
    })
}

/// Why a closed fact a link names arithmetic for is not worked out: it is
/// false, or holds an operation arithmetic refuses. A fact arithmetic does
/// not decide, √(89/4) = √(89/5) of a square root, is asked again at each
/// place its sides part inside what both build alike, 89/4 = 89/5 here, as
/// `link_undecided` names the operations of what a link changes; a place
/// arithmetic does not decide either is left to that check.
fn fact_unworked(fact: &Node, known: &Known, targets: &Targets) -> Option<String> {
    match decide_closed(&term_of_node(&written_out(fact, known), targets)) {
        Built(Verdict::Holds(false)) => {
            Some(format!("is false: {}", known.print(fact)))
        }
        Built(Verdict::Unworked(why)) => Some(why.to_string()),
        Built(Verdict::Holds(true)) => None,
        Declined(_) => {
            let (EQUALITY, [one, other]) = (fact.notation(), fact.children()) else {
                return None;
            };
            let mut parted = Vec::new();
            parted_inside(one, other, known, &mut parted);
            parted.into_iter().find_map(|Piece { was, now }| {
                fact_unworked(
                    &made(known.env.g, EQUALS, vec![was, now]),
                    known,
                    targets,
                )
            })
        }
    }
}

/// The arguments in which `one` and `other` differ, where both are built by
/// one operation alike: none where they are built otherwise.
fn parted_inside(one: &Node, other: &Node, known: &Known, out: &mut Vec<Piece>) {
    let alike_top = one.notation() == other.notation()
        && one.text() == other.text()
        && one.children().len() == other.children().len();
    if !alike_top {
        return;
    }
    for (a, b) in one.children().iter().zip(other.children()) {
        if !known.alike(a, b) {
            out.push(Piece {
                was: a.clone(),
                now: b.clone(),
            });
        }
    }
}

/// The operations `arithmetic` does not work out (`operations`, false) that
/// a link naming it works out: those of what it changes, where a part both
/// sides build by one operation alike is not worked out, only what is
/// changed inside it. So 2! = (1 + 1)! works out 1 + 1 and no factorial,
/// and (1 + 1)! = 2 works the factorial out.
pub(super) fn link_undecided(
    one: &Node,
    other: &Node,
    known: &Known,
    operations: &IndexMap<NotationId, bool>,
    out: &mut BTreeSet<String>,
) {
    if known.alike(one, other) {
        return;
    }
    let undecided = |n: &Node| operations.get(&n.notation()) == Some(&false);
    if one.notation() == other.notation()
        && one.text() == other.text()
        && one.children().len() == other.children().len()
    {
        for (a, b) in one.children().iter().zip(other.children()) {
            link_undecided(a, b, known, operations, out);
        }
        return;
    }
    for side in [one, other] {
        out.extend(
            side.walk()
                .into_iter()
                .filter(|n| undecided(n))
                .map(|n| n.notation_name().to_string()),
        );
    }
}

/// A piece of numerals alone a link changes, and what it becomes.
pub(super) struct Piece {
    pub(super) was: Node,
    pub(super) now: Node,
}

/// The pieces of numerals alone where `one` and `other` differ, walking
/// both where they are built alike.
pub(super) fn closed_pieces(
    one: &Node,
    other: &Node,
    known: &Known,
    out: &mut Vec<Piece>,
) {
    if known.alike(one, other) {
        return;
    }
    if one.names().is_empty() && other.names().is_empty() {
        out.push(Piece {
            was: one.clone(),
            now: other.clone(),
        });
        return;
    }
    if one.notation() == other.notation()
        && one.text() == other.text()
        && one.children().len() == other.children().len()
    {
        for (a, b) in one.children().iter().zip(other.children()) {
            closed_pieces(a, b, known, out);
        }
    }
}

/// What `algebra` claims holds (`METHODS.md`, algebra): a step's claim of
/// one sentence is an identity of the field, or follows from the equations
/// the lines it cites say, added and subtracted with at most one multiplied
/// by a term, or is a disequality it cites rescaled
/// (`methods::algebra::decide`). Each is read with the defines the step
/// cites written out, as kernel terms (`term_of_node`), and a finite sum
/// read as linear where some term of the step is linear in something, as
/// the build reads it, and as one atom where none is. A step saying an
/// equation one line says is `restate` of it, unless restate would be
/// refused for an identity element whose leftover nothing says once is a
/// number (`restate_refused`): that step is algebra, with its requires line.
pub fn check_algebra_holds(
    report: &mut Report,
    thm: &Theorem,
    known: &Known,
    library: &Library,
) {
    let targets = &library.targets;
    for step in &thm.steps {
        if step.just.head.is(Method::Algebra) {
            let chain = cited_chain(thm, step, known).filter(|order| {
                order.len() != 1 || !super::restate_refused(step, known, library)
            });
            if let Some(order) = chain {
                let said = match order.as_slice() {
                    [one] => format!(
                        "{} says an equation {one} says, which is `restate {one}`, not algebra",
                        step.called()
                    ),
                    _ => format!(
                        "{} chains the equations it cites, which is `transitivity, from {}`, not algebra",
                        step.called(),
                        order.join(", ")
                    ),
                };
                report.say(&thm.path, step.just.line, said);
                continue;
            }
            let decided =
                algebra_holds(report, thm, &ClosureClaim::step(step), known, targets);
            if !decided {
                report.undecided(&thm.path, Method::Algebra, step);
            }
        }
    }
}

/// The lines an `algebra` step cites in an order that chains them from one
/// side of its equation to the other (`METHODS.md`, algebra, Refusals),
/// each line by one equation it says, a define of a name by the equation it
/// gives; None where they make no such chain. A step whose claim is such a
/// chain is a `transitivity` or a calculation, or of one line a `restate`,
/// and combines nothing.
pub(super) fn cited_chain(
    thm: &Theorem,
    step: &Step,
    known: &Known,
) -> Option<Vec<String>> {
    let claim = known
        .whole_as_written(&step.claim)
        .as_ref()
        .and_then(Related::of)
        .filter(|c| c.rel == Rel::Eq)?;
    if step.just.refs.is_empty() {
        return None;
    }
    let mut links: Vec<Vec<Related>> = Vec::new();
    for r in &step.just.refs {
        let mut equations: Vec<Related> = line_relations(step, r, known)
            .into_iter()
            .filter(|l| l.rel == Rel::Eq)
            .collect();
        equations.extend(
            define_equation(thm, step, r, known)
                .as_ref()
                .and_then(Related::of),
        );
        if equations.is_empty() {
            return None;
        }
        links.push(equations);
    }
    let mut used: Vec<usize> = Vec::new();
    if !chain_order(&claim.left, &claim.right, &links, &mut used, known) {
        return None;
    }
    Some(used.iter().map(|&i| step.just.refs[i].clone()).collect())
}

/// Whether every link not yet `used` can be taken, one equation of each, in
/// an order going from `at` to `end`, each link's side meeting the term the
/// one before ends at, written the same way; `used` holds the order found.
pub(super) fn chain_order(
    at: &Node,
    end: &Node,
    links: &[Vec<Related>],
    used: &mut Vec<usize>,
    known: &Known,
) -> bool {
    if used.len() == links.len() {
        return known.alike(at, end);
    }
    for (i, equations) in links.iter().enumerate() {
        if used.contains(&i) {
            continue;
        }
        for link in equations {
            let next = if known.alike(at, &link.left) {
                &link.right
            } else if known.alike(at, &link.right) {
                &link.left
            } else {
                continue;
            };
            used.push(i);
            if chain_order(next, end, links, used, known) {
                return true;
            }
            used.pop();
        }
    }
    false
}

/// `check_algebra_holds` of one claim; whether it was decided, the build
/// left to decide one that was not.
pub(super) fn algebra_holds(
    report: &mut Report,
    thm: &Theorem,
    at: &ClosureClaim,
    known: &Known,
    targets: &Targets,
) -> bool {
    let Some(AlgebraDecided {
        read,
        facts,
        verdict,
        linear,
        as_one,
        ..
    }) = algebra_decided(at, known, targets)
    else {
        return false;
    };
    // What it takes for numbers are elements of a group, whose product is
    // another method's.
    if let Some(said) = decided_by_elements(&read.claimed) {
        let said = format!("{} {said}", at.claim);
        report.say(&thm.path, at.line, at.said(said));
        return true;
    }
    let labels = FloatLabels::new(IndexMap::new());
    let shown: Vec<&Node> = iter::once(&read.claimed).chain(&read.lines).collect();
    let render = |t: &Term| printed(t, &shown, known, targets, &labels);
    let step = at.step.called();
    if let Some(said) =
        algebra::refusal(&verdict, &at.claim.to_string(), &step, &render)
    {
        report.say(&thm.path, at.line, at.said(said));
        return true;
    }
    if let algebra::Verdict::Holds { combined, .. } = &verdict {
        let combines = Combines {
            facts: &facts,
            combined,
            linear,
            as_one: &as_one,
        };
        if let Some(said) = algebra_unsaid(at, &read, &combines, known, targets) {
            report.say(&thm.path, at.line, at.said(said));
        }
    }
    !matches!(verdict, algebra::Verdict::Undecided)
}
