//! The shape of a proof: numbering, blocks, citations and what they may
//! reach, imports, definitions, and the forms justifications take.

use std::collections::BTreeSet;
use std::sync::Arc;
use std::{iter, slice};

use indexmap::{IndexMap, IndexSet};

use super::library::Known;
use super::record::{CallBelow, CheckedTheorem, CommutingMeaning, SymbolRecursion};
use super::{Report, RELATIONS};
use crate::citing::Library;
use crate::corpus::define::{covered_once, KindSaid, Phrase, PhraseNames, Piece};
use crate::corpus::proof::{visible, RowsMet};
use crate::corpus::{
    cited_items, define_parts, described, fmt, is_label, item_kind, phrases, proof,
    ArgumentRole, DefineLine, DefineParts, FileScope, Head, HeadArgument, Hypothesis,
    Intro, Item, Justification, Method, Opener, Range, Record, RecordKind, Recursion,
    RecursionArgument, RecursionRule, Requires, RuleText, Step, StepNo, StepPlace,
    Theorem,
};
use crate::formula::library::Function;
use crate::formula::notation_id::NotationId;
use crate::formula::page::{made, made_by_name, numeral, Written};
use crate::formula::symbol::Symbol;
use crate::formula::token::{Token, TokenKind};
use crate::formula::{holds, notation, Grammar, Node, Sort, Sorts, Whole};
use crate::matching::Defined;
use crate::notations::{
    BICONDITIONAL, EMPTY_SET, EQUALITY, EXISTS, FINITE, FOR_ALL, FUNCTION_TYPE, IN,
    IS_A_GROUP, IS_A_POINT, MEMBERSHIP, NATURALS, NATURALS0, NUMBER_SYSTEMS, NUMERAL,
    PLUS, POWERSET, SUBGROUP, SUBSET_OF, WITHOUT,
};
use crate::outcome::{Built, Declined};
use crate::sorts::introduction::{Form, Introduction};
use crate::sorts::{
    bound_written, define_formulas, names_written, theorem_tokens, written_tokens,
};
use crate::targets::{commutes_said, Commutes};
use crate::text::{prefix, repr};
use crate::{matching, regex, rules, sorts};

/// A step numbered `cited` is visible from the step numbered `here` when it
/// is an ancestor, or shares `here`'s path to some position and comes before
/// it there. Steps inside a closed block are not visible outside it.
pub fn in_scope(cited: &StepPlace, here: &StepPlace) -> bool {
    // The theorem proved `by` a method is what the proof proves and is never
    // cited, and every step is in its block, so it sees none.
    let (Some(cited), Some(here)) = (cited.number(), here.number()) else {
        return false;
    };
    let (c, h) = (cited.parts(), here.parts());
    if c.len() > h.len() {
        return false;
    }
    let k = c.len();
    c[..k - 1] == h[..k - 1] && c[k - 1] < h[k - 1]
}

/// Why a line that exists is not in scope where `here` cites it: it comes
/// later, or it is inside a block that closed before `here`.
fn why_out_of_scope(cited: &StepPlace, here: &StepPlace) -> &'static str {
    if cited > here && !here.contains(cited) {
        "which comes after it"
    } else {
        "which is inside a block that has closed"
    }
}

/// Why the step numbered `cited` is not in scope where `here` cites it, or
/// None where it is: it comes later, it is inside a block that has closed,
/// or it is in another part of a block with parts. What one case shows
/// under its assumption is not known in the next, as one case's labels are
/// not (`labels_in_scope`).
pub fn out_of_reach(
    thm: &Theorem,
    shape: &CheckedTheorem,
    cited: &StepPlace,
    here: &Step,
) -> Option<&'static str> {
    if !in_scope(cited, &here.number) {
        return Some(why_out_of_scope(cited, &here.number));
    }
    let written = CheckedTheorem::written(thm, cited, here)?;
    let at = CheckedTheorem::index_of(thm, here)?;
    (!shape.encloses(shape.places[written], at))
        .then_some("which is in another part of the block")
}

/// Where a label is declared: a hypothesis, a define, a block's opener, or
/// a `suffices` line, whose label names its goal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Declared {
    Hypothesis(usize),
    Define(usize),
    Block(usize),
    Goal(usize),
}

/// Hypothesis labels hold throughout a proof. A label declared by a block
/// holds inside that block only. When the block has parts, a label declared
/// by one part holds in that part alone, so one case of a case analysis
/// cannot cite the assumption of another.
pub fn labels_in_scope(
    thm: &Theorem,
    shape: &CheckedTheorem,
    step: &Step,
    scopes: &[FileScope],
) -> IndexMap<String, Declared> {
    let mut out: IndexMap<String, Declared> = IndexMap::new();
    for h in &thm.hypotheses {
        if let Some(lab) = &h.label {
            out.insert(lab.clone(), Declared::Hypothesis(h.line));
        }
    }
    // A define the file writes above the theorem is cited by its label too,
    // and so is one it imports, by the label on the import.
    for v in visible(scopes, thm.scope, thm.line) {
        if v.scope == thm.scope {
            out.entry(v.define.label.clone())
                .or_insert(Declared::Define(v.define.line));
        }
    }
    for i in &scopes[thm.scope].imports {
        if let Some(label) = &i.label {
            out.entry(label.clone()).or_insert(Declared::Define(i.line));
        }
    }
    // A define written inside a block is the block's, and the part's it is
    // written in (`record::CheckedTheorem::define_in_scope`).
    for (i, d) in thm.defines.iter().enumerate() {
        if shape.define_in_scope(thm, i, step) {
            out.insert(d.label.clone(), Declared::Define(d.line));
        }
    }
    for other in &thm.steps {
        let k = other.number.depth();
        if other.number != step.number.prefix(k) || other.number == step.number {
            continue;
        }
        let child = on_the_way(thm, step, &step.number.prefix(k + 1));
        for o in &other.openers {
            if o.part.is_none() || child.is_some_and(|c| c.part == o.part) {
                out.insert(o.label.clone(), Declared::Block(o.line));
            }
        }
    }
    // The goal of a `suffices` line is what the proof proves, so only the
    // line's own justification, after the proof, may cite it.
    if step.number.is_closing() {
        for other in &thm.steps {
            if let Some(label) = &other.label {
                out.insert(label.clone(), Declared::Goal(other.line));
            }
        }
    }
    out
}

/// A requires line, and a let's reason, is one line: it holds no block for a
/// method that opens one, and introduces no letter, as `obtain` would. Each
/// is a step of its own, cited where it is needed.
pub fn check_one_line_reasons(report: &mut Report, thm: &Theorem) {
    let mut lines: Vec<(&Requires, String)> = Vec::new();
    for step in &thm.steps {
        for req in &step.requires {
            lines.push((
                req,
                format!(
                    "the requires line {} of {}",
                    str::trim(req.fact.text()),
                    step.called()
                ),
            ));
        }
    }
    for d in &thm.defines {
        for req in &d.requires {
            lines.push((
                req,
                format!(
                    "the requires line {} of let {}",
                    str::trim(req.fact.text()),
                    d.label
                ),
            ));
        }
    }
    for (req, what) in lines {
        // The reader reports a reason that does not read.
        if let Ok(by) = req.by() {
            if let Some(why) = more_than_one_line(&by.head) {
                report.say(
                    &thm.path,
                    req.line,
                    format!(
                        "{what} names {}, {why}; prove it as a step and cite it",
                        by.head
                    ),
                );
            }
        }
    }
    for d in &thm.defines {
        let Some(reason) = &d.reason else {
            continue;
        };
        if let Ok(by) = &reason.by {
            if let Some(why) = more_than_one_line(&by.head) {
                report.say(
                    &thm.path,
                    reason.line,
                    format!(
                        "the reason under let {} names {}, {why}; prove it as a step and cite it",
                        d.label, by.head
                    ),
                );
            }
        }
    }
}

/// Why a reason naming `head` cannot stand on one line, where it cannot:
/// its method opens a block, or introduces letters.
fn more_than_one_line(head: &Head) -> Option<&'static str> {
    if head.takes_block() {
        Some("which opens a block, and one line holds none")
    } else if head.is(Method::Obtain) {
        Some("which introduces letters, and one line introduces none")
    } else {
        None
    }
}

/// The step numbered `number` that `step` stands under or is: the nearest
/// written at or above it. A number written twice is `check_numbering`'s to
/// report, and each of its steps keeps the blocks it is written in.
fn on_the_way<'t>(
    thm: &'t Theorem,
    step: &Step,
    number: &StepPlace,
) -> Option<&'t Step> {
    thm.steps
        .iter()
        .rfind(|s| &s.number == number && s.line <= step.line)
}

/// The productions of `GRAMMAR.md`, one per justification form, as the
/// skeleton reader cut the line by them (`Justification::unproduced`); the
/// build refuses what this reports with the rest of the checker's problems.
pub fn check_justification_form(
    report: &mut Report,
    path: &str,
    just: &Justification,
) -> bool {
    match &just.unproduced {
        Some(why) => {
            report.say(path, just.line, why.clone());
            false
        }
        None => true,
    }
}

/// The reason of each of `step`'s requires lines, its block's included,
/// held to the productions of `GRAMMAR.md` as a step's is: a reason cut
/// by no production is checked as no step would be. A reason the reader
/// could not cut at all is reported where it is read.
pub fn check_requires_forms(report: &mut Report, path: &str, step: &Step) {
    for req in step.requires.iter().chain(&step.requires_within) {
        if let Ok(by) = req.by() {
            check_justification_form(report, path, by);
        }
    }
}

/// What declares a label, which says where it holds.
enum Declaring<'t> {
    /// A hypothesis, or a define of the file or one it imports: it holds
    /// throughout the theorem.
    Throughout,
    /// A define in the proof, by its place among the theorem's.
    Define(usize),
    /// A block's opening line, with the step whose block it opens.
    Opener { owner: &'t Step, opener: &'t Opener },
}

/// A label, where it is declared and what declares it; `own` where the
/// theorem declares it, and not its file or an import.
struct LabelAt<'t> {
    label: &'t str,
    line: usize,
    declaring: Declaring<'t>,
    own: bool,
}

/// A label's letters and its number, `K` and 12 of `K12`; None for a label
/// with no number, `S` or `IH`.
fn label_number(label: &str) -> Option<(&str, u32)> {
    let at = label.find(|c: char| c.is_ascii_digit())?;
    let n = label[at..].parse().ok()?;
    Some((&label[..at], n))
}

/// The labels a theorem sees declared, in the order written: its file's
/// defines above it and its imports' labels, its hypotheses, its defines
/// and its blocks' opening lines.
fn labels_declared<'t>(thm: &'t Theorem, scopes: &'t [FileScope]) -> Vec<LabelAt<'t>> {
    let mut out = Vec::new();
    for v in visible(scopes, thm.scope, thm.line) {
        if v.scope == thm.scope {
            out.push(LabelAt {
                label: &v.define.label,
                line: v.define.line,
                declaring: Declaring::Throughout,
                own: false,
            });
        }
    }
    for p in scopes[thm.scope]
        .phrases
        .iter()
        .filter(|p| p.line < thm.line)
    {
        out.push(LabelAt {
            label: &p.label,
            line: p.line,
            declaring: Declaring::Throughout,
            own: false,
        });
    }
    for i in &scopes[thm.scope].imports {
        if let Some(label) = &i.label {
            out.push(LabelAt {
                label,
                line: i.line,
                declaring: Declaring::Throughout,
                own: false,
            });
        }
    }
    for h in &thm.hypotheses {
        if let Some(label) = &h.label {
            out.push(LabelAt {
                label,
                line: h.line,
                declaring: Declaring::Throughout,
                own: true,
            });
        }
    }
    for (i, d) in thm.defines.iter().enumerate() {
        out.push(LabelAt {
            label: &d.label,
            line: d.line,
            declaring: Declaring::Define(i),
            own: true,
        });
    }
    for owner in &thm.steps {
        for opener in &owner.openers {
            out.push(LabelAt {
                label: &opener.label,
                line: opener.line,
                declaring: Declaring::Opener { owner, opener },
                own: true,
            });
        }
    }
    out.sort_by_key(|l| l.line);
    out
}

/// The first step a label's declaration stands over: the step below a
/// define, or the first of the block or part an opening line opens; None
/// for one declared throughout, and for a part that has no steps.
fn first_under<'t>(thm: &'t Theorem, at: &LabelAt) -> Option<&'t Step> {
    match &at.declaring {
        Declaring::Throughout => None,
        Declaring::Define(_) => thm.step_after(at.line),
        Declaring::Opener { owner, opener } => {
            let k = owner.number.depth();
            thm.steps.iter().find(|s| {
                s.line > opener.line
                    && s.number.depth() == k + 1
                    && s.number.prefix(k) == owner.number
                    && (opener.part.is_none() || s.part == opener.part)
            })
        }
    }
}

/// Whether the label `earlier` declares holds at `step`, as `labels_in_scope`
/// reads it; where there is no step to ask at, it is taken to hold.
fn holds_at(
    thm: &Theorem,
    shape: &CheckedTheorem,
    earlier: &LabelAt,
    step: Option<&Step>,
) -> bool {
    let Some(step) = step else {
        return true;
    };
    match &earlier.declaring {
        Declaring::Throughout => true,
        Declaring::Define(i) => shape.define_in_scope(thm, *i, step),
        Declaring::Opener { owner, opener } => {
            let k = owner.number.depth();
            step.number.depth() > k
                && step.number.prefix(k) == owner.number
                && (opener.part.is_none()
                    || on_the_way(thm, step, &step.number.prefix(k + 1))
                        .is_some_and(|c| c.part == opener.part))
        }
    }
}

/// The labels of one letter count 1, 2, 3 in the order the text writes
/// them, as step numbers do: a reader meeting K3 after K1 looks for the K2
/// that is not there. A label is written again only where the one before
/// it has closed, as two sibling blocks may each fix their letter as K1.
pub fn check_label_order(
    report: &mut Report,
    thm: &Theorem,
    shape: &CheckedTheorem,
    scopes: &[FileScope],
) {
    let declared = labels_declared(thm, scopes);
    for (i, x) in declared.iter().enumerate() {
        let Some((letters, n)) = label_number(x.label).filter(|_| x.own) else {
            continue;
        };
        let earlier: Vec<(&LabelAt, u32)> = declared[..i]
            .iter()
            .filter_map(|e| {
                let (l, m) = label_number(e.label)?;
                (l == letters).then_some((e, m))
            })
            .collect();
        let highest = earlier.iter().map(|(_, m)| *m).max().unwrap_or(0);
        if n == highest + 1 {
            continue;
        }
        let at = first_under(thm, x);
        let same: Vec<&LabelAt> = earlier
            .iter()
            .filter(|(_, m)| *m == n)
            .map(|(e, _)| *e)
            .collect();
        let holding = same.iter().find(|e| holds_at(thm, shape, e, at));
        let said = match holding {
            Some(e) => format!(
                "label {} is declared again where the {} of line {} holds",
                x.label, x.label, e.line
            ),
            None if !same.is_empty() => continue,
            None => format!(
                "label {} is not the next of its letter, which is {letters}{}: the labels of one letter are numbered 1, 2, 3, … in the order written",
                x.label,
                highest + 1
            ),
        };
        report.say(&thm.path, x.line, said);
    }
}

/// Every number once, under a step that exists, and each run of siblings
/// counting 1, 2, 3 in the order the text writes them: a gap is a defect,
/// since a reader meeting 3 after 1 looks for the 2 that is not there.
pub fn check_numbering(report: &mut Report, thm: &Theorem) {
    let mut seen: IndexSet<StepPlace> = IndexSet::new();
    let mut last: IndexMap<StepPlace, u32> = IndexMap::new();
    for step in &thm.steps {
        // The theorem proved `by` a method has no number to check; its
        // block's steps count from 1 under it.
        let Some(n) = step.number.number() else {
            seen.insert(step.number.clone());
            continue;
        };
        let parent = n.parent();
        let twice = seen.contains(&step.number);
        if twice {
            report.say(&thm.path, step.line, format!("step {n} is numbered twice"));
        }
        if n.depth() > 1 && !seen.contains(&parent) {
            report.say(
                &thm.path,
                step.line,
                format!("step {n} is numbered under {parent}, which does not exist"),
            );
        }
        let expected = last.get(&parent).copied().unwrap_or(0) + 1;
        if !twice && n.last() != expected {
            let should = parent.child(expected);
            report.say(
                &thm.path,
                step.line,
                format!("step {n} comes where step {should} should; numbers run on without gaps"),
            );
        }
        let before = last.get(&parent).copied().unwrap_or(0);
        last.insert(parent, before.max(n.last()));
        seen.insert(step.number.clone());
    }
}

regex!(PARTS_SPLIT, r",\s*");

fn declared_parts(method: &Record) -> Vec<String> {
    match method.field("parts") {
        Some(parts) => PARTS_SPLIT
            .split(parts)
            .filter_map(|p| p.split_whitespace().next())
            .map(String::from)
            .collect(),
        None => Vec::new(),
    }
}

pub fn check_blocks(
    report: &mut Report,
    thm: &Theorem,
    methods: &IndexMap<String, &Record>,
    known: &Known,
) {
    for (at, step) in thm.steps.iter().enumerate() {
        // The theorem proved `by` a method stands at `StepPlace::Theorem`,
        // whose parent is itself again: it is not its own sub-step.
        let has_children = thm
            .steps
            .iter()
            .any(|s| s.number != step.number && s.number.parent() == step.number);
        let head = step.just.head.to_string();
        let method = methods.get(&head);
        let wants_block = step.just.head.takes_block();
        if step.proves_theorem() && !has_children {
            report.say(
                &thm.path,
                step.line,
                format!("the theorem is proved `by {head}` and its block has no steps"),
            );
            continue;
        }
        // A theorem proved by a method with parts holds each of its steps
        // in one of them: a step above the first part marker is in none.
        if step.proves_theorem() && !step.parts.is_empty() {
            for s in thm
                .steps
                .iter()
                .filter(|s| s.number.depth() == 1 && s.part.is_none())
            {
                report.say(
                    &thm.path,
                    s.line,
                    format!(
                        "{} stands outside the theorem's block; under `by` every step is in one of its parts",
                        s.called()
                    ),
                );
            }
        }
        if wants_block && !has_children && !step.just.head.is(Method::Calculation) {
            // A block whose steps are numbered as the step's siblings, 2.4
            // under a step 2.3 where 2.3.1 is meant, is read as the
            // enclosing block's: the numbering is what is wrong, and it is
            // named before what it breaks.
            let parent = step.number.parent();
            let below = thm
                .steps
                .get(at + 1)
                .filter(|s| s.number.parent() == parent);
            let said = match below {
                Some(next) => {
                    let enclosing = match parent.number() {
                        None => "the proof's own steps".to_string(),
                        Some(parent) => format!("part of step {parent}'s block"),
                    };
                    format!(
                        "step {n} is justified by {head}, which needs a block, and has no sub-steps: the step below it is numbered {next}, so what stands under it is read as {enclosing}; a step of {n}'s block is numbered {n}.1",
                        n = step.number,
                        next = next.number
                    )
                }
                None => format!(
                    "{} is justified by {head}, which needs a block, and has no sub-steps",
                    step.called()
                ),
            };
            report.say(&thm.path, step.line, said);
        }
        if has_children && !wants_block {
            report.say(
                &thm.path,
                step.line,
                format!(
                    "{} has sub-steps but its justification {head} takes no block",
                    step.called()
                ),
            );
        }
        // A case split has two cases or more: one case is the step itself.
        if step.just.head.is(Method::Cases) && step.parts.len() == 1 {
            report.say(
                &thm.path,
                step.line,
                format!(
                    "{} takes one case, and a case split takes two or more; prove the one case as a plain step",
                    step.called()
                ),
            );
        }
        // A calculation's chain stands where a block would, and is all of it.
        if has_children && step.just.head.is(Method::Calculation) {
            report.say(
                &thm.path,
                step.line,
                format!(
                    "{} is a calculation, which writes its chain and opens no block of steps",
                    step.called()
                ),
            );
        }
        let declared = method.map(|m| declared_parts(m)).unwrap_or_default();
        if !declared.is_empty() && step.parts.is_empty() && has_children {
            report.say(
                &thm.path,
                step.line,
                format!(
                    "{} cites {head}, whose block carries the parts {}, and has no part markers",
                    step.called(),
                    declared.join(", ")
                ),
            );
        }
        for (marker, no) in &step.parts {
            if declared.is_empty() {
                report.say(
                    &thm.path,
                    *no,
                    format!(
                        "part marker {} under a {head} block, which declares no parts",
                        repr(marker)
                    ),
                );
            } else if !declared.contains(marker) {
                report.say(
                    &thm.path,
                    *no,
                    format!(
                        "part marker {} is not one of the parts {} that {head} declares",
                        repr(marker),
                        declared.join(", ")
                    ),
                );
            }
        }
        let own = step.opening(None).own;
        if step.just.head.is(Method::Contradiction)
            && !own.iter().any(|o| o.kind == Intro::Suppose)
        {
            report.say(
                &thm.path,
                step.line,
                format!(
                    "{} is a contradiction whose block does not open with `suppose`",
                    step.called()
                ),
            );
        }
        if step.just.head.is(Method::Contradiction) {
            check_supposition_used(report, thm, step, None, &own);
        }
        if step.just.head.is(Method::Proof)
            && !own
                .iter()
                .any(|o| matches!(o.kind, Intro::Let | Intro::Assume))
        {
            report.say(
                &thm.path,
                step.line,
                format!(
                    "{} is a proof whose block does not open with `let` or `assume`",
                    step.called()
                ),
            );
        }
        if step.just.head.is(Method::Proof) {
            if let Some(claim) = step
                .claim
                .sentences()
                .into_iter()
                .next()
                .and_then(|first| known.read_as_written(&first))
            {
                let called = step.called();
                check_proof_letters(report, thm, &called, &claim, &own, known);
            }
        }
        check_part_by(report, thm, step, known);
        if step.just.head.is(Method::Induction) {
            check_step_part(report, thm, step, known);
        }
        if method.and_then(|m| m.field("part-opens")) == Some("assume, labelled") {
            for (index, (marker, no)) in step.parts.iter().enumerate() {
                if !step
                    .opening(Some(index))
                    .own
                    .iter()
                    .any(|o| o.kind == Intro::Assume)
                {
                    report.say(
                        &thm.path,
                        *no,
                        format!(
                            "the {} part of {} does not open with a labelled `assume`",
                            repr(marker),
                            step.called()
                        ),
                    );
                }
            }
        }
    }
}

/// A contradiction's block uses what it supposes (`METHODS.md`,
/// contradiction): some step under it, or a requires line of one, names
/// the supposition. A block that reaches its contradiction without it
/// shows that lines above it contradict each other, which is not what
/// supposing the claim false and refuting it says.
fn check_supposition_used(
    report: &mut Report,
    thm: &Theorem,
    owner: &Step,
    part: Option<usize>,
    supposes: &[&Opener],
) {
    let depth = owner.number.depth() + 1;
    // The steps of the part, and every step under one of them.
    let heads: Vec<&StepPlace> = thm
        .steps
        .iter()
        .filter(|s| {
            s.number.depth() == depth
                && s.number.prefix(depth - 1) == owner.number
                && s.part == part
        })
        .map(|s| &s.number)
        .collect();
    let under = |s: &Step| {
        s.number.depth() >= depth && heads.contains(&&s.number.prefix(depth))
    };
    for o in supposes.iter().filter(|o| o.kind == Intro::Suppose) {
        let names = |s: &Step| {
            s.just.refs.contains(&o.label)
                || s.just.contradicting.as_ref() == Some(&o.label)
                || s.requires.iter().any(|r| r.refs().contains(&o.label))
        };
        if !thm.steps.iter().any(|s| under(s) && names(s)) {
            let whose = match owner.opening(part).by {
                Some(_) => format!(
                    "{} is proved by contradiction and",
                    owner.part_called(part)
                ),
                None => format!("{} is a contradiction whose block", owner.called()),
            };
            report.say(
                &thm.path,
                o.line,
                format!("{whose} never uses its supposition {}", o.label),
            );
        }
    }
}

/// A `proof` block of a claim about every member of a set opens with the
/// claim's own `let` lines (`SYNTAX.md`, the `proof` row): "for all u ∈ A, …"
/// is proved by a block letting u, and a block letting v proves it of no u.
/// `called` names the block's owner, `claim` is what the block proves, and
/// `opens` are its openers.
fn check_proof_letters(
    report: &mut Report,
    thm: &Theorem,
    called: &str,
    claim: &Node,
    opens: &[&Opener],
    known: &Known,
) {
    let bound = letters_bound(claim, known);
    if bound.is_empty() {
        return;
    }
    for o in opens.iter().filter(|o| o.kind == Intro::Let) {
        let introduced = Introduction::read(o.body(&thm.path));
        // A group's line lets its identity too.
        let identity = match &introduced.form {
            Form::Group { identity, .. } => Some(identity.as_str()),
            _ => None,
        };
        for name in introduced.name().into_iter().chain(identity) {
            if bound.iter().any(|b| b == name) {
                continue;
            }
            report.say(
                &thm.path,
                o.line,
                format!(
                    "the block of {called} lets {name}, and the claim it proves is about every {}; the block opens with the claim's own letter",
                    bound.join(", ")
                ),
            );
        }
    }
}

/// A part's `by` line opens the block of its method (`SYNTAX.md`, Blocks):
/// under `by contradiction` the part's next line supposes, and the part
/// uses what it supposes; under `by proof` the next lines let and assume,
/// with the letters of what the part owes.
fn check_part_by(report: &mut Report, thm: &Theorem, step: &Step, known: &Known) {
    for by in &step.by_lines {
        let opening = step.opening(by.part);
        let called = step.part_called(by.part);
        match by.method {
            Method::Contradiction => {
                if opening
                    .inner
                    .first()
                    .is_none_or(|o| o.kind != Intro::Suppose)
                {
                    report.say(
                        &thm.path,
                        by.line,
                        format!(
                            "{called} is proved by contradiction and does not open with `suppose` after its `by` line"
                        ),
                    );
                    continue;
                }
                check_supposition_used(report, thm, step, by.part, &opening.inner);
            }
            _ => {
                if !opening
                    .inner
                    .iter()
                    .any(|o| matches!(o.kind, Intro::Let | Intro::Assume))
                {
                    report.say(
                        &thm.path,
                        by.line,
                        format!(
                            "{called} is proved by `proof` and does not open with `let` or `assume` after its `by` line"
                        ),
                    );
                    continue;
                }
                // What the part owes is read where the block's own claims
                // are (`formulas::block_owes`), which reports a claim that
                // does not read.
                let Ok(owed) = super::formulas::block_owes(step, known) else {
                    continue;
                };
                let Some(claim) = owed
                    .iter()
                    .find(|o| o.part == by.part)
                    .and_then(|o| o.claim.first())
                else {
                    continue;
                };
                check_proof_letters(report, thm, &called, claim, &opening.inner, known);
            }
        }
    }
}

/// The letters a claim's leading binders bind, outermost first: "for all
/// x, y ∈ S, …" binds x and y.
fn letters_bound(claim: &Node, known: &Known) -> Vec<String> {
    let mut out = Vec::new();
    let mut node = claim;
    loop {
        let binds = known
            .env
            .g
            .notations
            .iter()
            .find(|n| n.spelling() == node.spelling())
            .and_then(|n| n.node_binds());
        let Some(binds) = binds else {
            return out;
        };
        for h in binds.held_of(node) {
            if let Some(name) = node.children().get(h).filter(|c| c.is_name()) {
                out.push(name.text().to_string());
            }
        }
        let Some(body) = binds
            .body_of(node)
            .last()
            .and_then(|&b| node.children().get(b))
        else {
            return out;
        };
        node = body;
    }
}

/// An induction's step part opens as a textbook's does: `let k ∈ X`, with
/// the letter and the set the claim "for all k ∈ X, …" binds, and `assume
/// step N is true for k, the induction hypothesis`. Its base part opens with
/// nothing.
fn check_step_part(report: &mut Report, thm: &Theorem, step: &Step, known: &Known) {
    // `step 2`, or `the theorem` for one proved `by induction`, which its
    // hypothesis names the same way: `assume the theorem is true for k`.
    let called = step.called();
    let Some(claim) = known.whole_as_written(&step.claim) else {
        return; // `check_formulas` says it does not read
    };
    let (letter, set) = match (claim.notation(), claim.children()) {
        (FOR_ALL, [letter, set, body])
            if letter.is_name() && !body.names().contains(letter.text().as_str()) =>
        {
            report.say(
                &thm.path,
                step.line,
                format!(
                    "{called} inducts on {k}, and what it says of every {k} does not mention {k}; the induction does no work, and the statement is a step of its own",
                    k = letter.text()
                ),
            );
            return;
        }
        (FOR_ALL, [letter, set, _]) if letter.is_name() => (letter, set),
        _ => {
            report.say(
                &thm.path,
                step.line,
                format!(
                    "{called} is an induction whose claim does not say \"for all k ∈ X, …\""
                ),
            );
            return;
        }
    };
    if let Some(over) = step.just.on.as_ref().filter(|on| **on != letter.text()) {
        report.say(
            &thm.path,
            step.line,
            format!(
                "the induction is on {over}, and its claim is not said for all {over}"
            ),
        );
        return;
    }
    check_induction_runs(report, thm, step, set, known);
    // The letter an induction runs over is its own: one the page has
    // introduced where the induction stands would be two things at once.
    if letters_introduced(thm, &CheckedTheorem::of(thm), step, known)
        .contains(letter.text().as_str())
    {
        report.say(
            &thm.path,
            step.line,
            format!(
                "{called} is an induction on {k}, and {k} is a letter already introduced here; an induction runs over a letter of its own",
                k = letter.text()
            ),
        );
    }
    for (index, (marker, no)) in step.parts.iter().enumerate() {
        let opens = step.opening(Some(index)).own;
        if marker == "base" {
            if let Some(o) = opens.first() {
                report.say(
                    &thm.path,
                    o.line,
                    format!("the base part of {called} opens with a {} line", o.kind),
                );
            }
            continue;
        }
        // The part opens with its `let k ∈ X` and then its hypothesis, and
        // with nothing else: the induction lemma takes the statement at k
        // and gives it at k + 1. Over the parts of a set it opens with
        // `let Y ⊆ X`, the hypothesis, and the member it adds, `let a ∈ X ∖
        // Y`: the lemma takes the statement at Y and gives it at Y ∪ {a}.
        let whole = parts_of(set);
        let (head, added) = match (whole, opens.as_slice()) {
            (None, [first, second]) => (Some((*first, *second)), None),
            (Some(_), [first, second, third]) => {
                (Some((*first, *second)), Some(*third))
            }
            _ => (None, None),
        };
        let fixed = head
            .filter(|(first, second)| first.kind == Intro::Let && second.is_hypothesis)
            .and_then(|(first, _)| let_said(first, thm, known));
        let opened = fixed.as_ref().is_some_and(|f| match f.children() {
            [k, x] => k.text() == letter.text() && known.alike(x, set),
            _ => false,
        });
        let adds = match whole {
            None => true,
            Some(whole) => added
                .is_some_and(|third| adds_a_member(third, whole, letter, thm, known)),
        };
        if !opened || !adds {
            let (k, x) = (known.print(letter), known.print(set));
            let said = match whole {
                None => format!(
                    "the step part of {called} does not open with `let {k} ∈ {x}` and `assume {called} is true for {k}, the induction hypothesis`, those two lines in that order and no other"
                ),
                Some(whole) => {
                    let w = known.print(whole);
                    format!(
                        "the step part of {called} does not open with `let {k} ⊆ {w}`, `assume {called} is true for {k}, the induction hypothesis` and `let a ∈ {w} ∖ {k}`, a the member the step adds, those three lines in that order and no other"
                    )
                }
            };
            report.say(&thm.path, *no, said);
        }
        for o in opens.iter().filter(|o| o.is_hypothesis) {
            let Some(said) = o.hypothesis_for.as_ref().filter(|k| **k != letter.text())
            else {
                continue;
            };
            report.say(
                &thm.path,
                o.line,
                format!(
                    "the induction hypothesis is for {said}, and {called} is said for all {}",
                    letter.text()
                ),
            );
        }
    }
}

/// The set whose parts an induction runs over: X of a claim "for all Y ⊆ X,
/// …", which reads as "for all Y ∈ 𝒫X"; None for an induction over numbers.
pub(super) fn parts_of(set: &Node) -> Option<&Node> {
    match (set.notation(), set.children()) {
        (POWERSET, [whole]) => Some(whole),
        _ => None,
    }
}

/// What a `let` line opening an induction's step part says, `k ∈ X`, or
/// `Y ∈ 𝒫X` of `let Y ⊆ X`; None for a line of another form or one that
/// does not read.
pub(super) fn let_said(opener: &Opener, thm: &Theorem, known: &Known) -> Option<Node> {
    let i = Introduction::read(opener.body(&thm.path));
    if !matches!(i.form, Form::Member | Form::Part { .. }) {
        return None;
    }
    let said = i.asserted(known.env.g, &known.sorts).ok()?.pop()?;
    Some(known.systems_read(said))
}

/// Whether `opener` is the third line of a step part over the parts of
/// `whole`, `let a ∈ X ∖ Y`, with `letter` the part's Y.
fn adds_a_member(
    opener: &Opener,
    whole: &Node,
    letter: &Node,
    thm: &Theorem,
    known: &Known,
) -> bool {
    if opener.kind != Intro::Let || opener.is_hypothesis {
        return false;
    }
    let Some(said) = let_said(opener, thm, known) else {
        return false;
    };
    let rest = made(known.env.g, WITHOUT, vec![whole.clone(), letter.clone()]);
    match said.children() {
        [a, from] => {
            a.is_name() && a.text() != letter.text() && known.alike(from, &rest)
        }
        _ => false,
    }
}

/// An induction over the parts of a finite set starts at ∅, which it
/// writes, and says on a requires line that the set is finite, since the
/// rule holds of a finite set only (`SYNTAX.md`, the `induction` row).
fn check_parts_induction_runs(
    report: &mut Report,
    thm: &Theorem,
    step: &Step,
    whole: &Node,
    known: &Known,
) {
    let called = step.called();
    let g = known.env.g;
    let empty = made_by_name(g, EMPTY_SET, Vec::new());
    let written = step.just.start.as_deref().map(str::trim);
    let read = written.map(|w| {
        Written::new(w, &thm.path, step.just.line)
            .formula()
            .and_then(|s| known.parse(&s))
    });
    let starts = matches!(&read, Some(Ok(n)) if known.alike(n, &empty));
    let unread = matches!(&read, Some(Err(_)));
    if !starts && !unread {
        let said = match written {
            Some(w) => format!("the text says {w}"),
            None => "the text says no start".to_string(),
        };
        report.say(
            &thm.path,
            step.just.line,
            format!(
                "an induction over the parts of {} starts at ∅, and {said}",
                known.print(whole)
            ),
        );
    }
    let finite = made_by_name(g, FINITE, vec![whole.clone()]);
    let said = step.requires.iter().any(|r| {
        known
            .whole_as_written(&r.fact)
            .is_some_and(|f| known.alike(&f, &finite))
    });
    if !said {
        let w = known.print(whole);
        report.say(
            &thm.path,
            step.just.line,
            format!(
                "{called} inducts over the parts of {w}, which holds of a finite set only; it carries `requires {w} is finite`"
            ),
        );
    }
}

/// An induction has a `base` part and a `step` part, runs over ℕ or ℕ₀, and
/// starts at the set's first element, which it writes (`SYNTAX.md`, the
/// `induction` row). The sets and where each starts are the induction
/// lemmas' (`rules::INDUCTION`), which the build closes with. An induction
/// over the parts of a set is `check_parts_induction_runs`'s.
fn check_induction_runs(
    report: &mut Report,
    thm: &Theorem,
    step: &Step,
    set: &Node,
    known: &Known,
) {
    let called = step.called();
    for wanted in ["base", "step"] {
        if !step.parts.iter().any(|(marker, _)| marker == wanted) {
            report.say(
                &thm.path,
                step.line,
                format!("{called} is an induction with no {wanted} part"),
            );
        }
    }
    if let Some(whole) = parts_of(set) {
        check_parts_induction_runs(report, thm, step, whole, known);
        return;
    }
    let first_of = |label: &str| rules::digit_of(label).map(|d| d.to_string());
    let begins = (set.notation() == NUMBER_SYSTEMS)
        .then(|| rules::System::of_sign(&set.text()))
        .flatten()
        .and_then(|s| rules::lookup(rules::INDUCTION, s.label()))
        .and_then(|(_, start)| first_of(start));
    let Some(begins) = begins else {
        let runs: Vec<String> = rules::INDUCTION
            .iter()
            .filter_map(|(set, (_, start))| {
                Some(format!("{} from {}", sign_of(set), first_of(start)?))
            })
            .collect();
        report.say(
            &thm.path,
            step.line,
            format!(
                "{called} is an induction over {}, and an induction runs over {}",
                known.print(set),
                runs.join(" or ")
            ),
        );
        return;
    };
    // The start is a formula (`check_formulas` reads it), and is the
    // numeral the set begins at where it reads as that numeral.
    let written = step.just.start.as_deref().map(str::trim);
    let read = written.map(|w| {
        Written::new(w, &thm.path, step.just.line)
            .formula()
            .and_then(|s| known.parse(&s))
    });
    let starts = matches!(&read, Some(Ok(n)) if known.alike(n, &numeral(&begins)));
    let unread = matches!(&read, Some(Err(_)));
    if !starts && !unread {
        let said = match written {
            Some(w) => format!("the text says {w}"),
            None => "the text says no start".to_string(),
        };
        report.say(
            &thm.path,
            step.just.line,
            format!(
                "an induction over {} starts at {begins}, and {said}",
                known.print(set)
            ),
        );
    }
}

/// How the page writes the number system set.mm's `label` names, `ℕ` for
/// `cn`; the label itself where it names none.
fn sign_of(label: &str) -> &str {
    rules::SYSTEM_OF
        .iter()
        .find(|(_, l)| *l == label)
        .map_or(label, |(sign, _)| sign)
}

/// A calculation shows its working, a move to each line, and each line
/// gives its reason: a numbered step or a label it cites, or a reason of
/// its own (`ChainLine::reason`). A reason of its own cuts as a step's
/// does, and its `algebra` cites no line: a move that uses a line's
/// equation is `substitute line L`, a move of its own.
pub fn check_chain(report: &mut Report, thm: &Theorem, step: &Step) {
    if !step.just.head.is(Method::Calculation) {
        return;
    }
    if step.just.chain.is_empty() {
        report.say(
            &thm.path,
            step.line,
            format!("{} is a calculation with no chain", step.called()),
        );
    }
    // A chain the skeleton cannot cut is refused as the build refuses it.
    let cut = proof::chain(&step.just, &thm.path);
    if let Some(Err(problem)) = &cut {
        report.say(&problem.path, problem.line, problem.message.clone());
    }
    // Each line joins by the relation the cut finds where a relation
    // stands: first in the line, after the first line's start.
    if let Some(Ok(chain)) = &cut {
        for line in &chain.lines {
            if !RELATIONS.contains(&line.relation.as_str()) {
                report.say(&thm.path, line.line, "chain line carries no relation");
            }
        }
    }
}

/// The lines and labels a `from` list names more than once, each once: a
/// line cited fills every hypothesis it says, so it is named once
/// (`SYNTAX.md`).
fn named_twice(refs: &[String]) -> Vec<&String> {
    let mut seen: IndexSet<&String> = IndexSet::new();
    let mut twice: IndexSet<&String> = IndexSet::new();
    for r in refs {
        if !seen.insert(r) {
            twice.insert(r);
        }
    }
    twice.into_iter().collect()
}

/// What to say of a line or label `what` names twice in its `from` list.
fn cited_twice(what: &str, cited: &str) -> String {
    format!(
        "{what} cites {cited} more than once; a line is cited once, and fills every hypothesis it says"
    )
}

/// Where a line or label stands in a `from` list: labels first, by their
/// letters and then their number, none before 1, and then lines by their
/// step numbers, 2 before 2.1 before 10 (`SYNTAX.md`).
fn citation_order(cited: &str) -> (bool, String, Vec<u64>) {
    if is_label(cited) {
        let letters: String = cited
            .chars()
            .take_while(|c| c.is_ascii_uppercase())
            .collect();
        let number = cited[letters.len()..].parse::<u64>().ok();
        return (false, letters, number.into_iter().collect());
    }
    let parts = cited.split('.').map(|p| p.parse().unwrap_or(0)).collect();
    (true, String::new(), parts)
}

/// The lines and labels of a `from` list in the order it is written in.
pub fn cited_in_order<S: AsRef<str> + Clone>(refs: &[S]) -> Vec<S> {
    let mut sorted = refs.to_vec();
    sorted.sort_by_key(|r| citation_order(r.as_ref()));
    sorted
}

/// What to say of a `from` list out of order, or None where it is in order.
fn out_of_order(what: &str, refs: &[String]) -> Option<String> {
    let sorted = cited_in_order(refs);
    (sorted != refs).then(|| {
        format!(
            "{what} cites {} out of order; labels come first, by letter and then number, and then lines by number: from {}",
            refs.join(", "),
            sorted.join(", ")
        )
    })
}

/// What to say of a label cited and not in scope: where it is the name of a
/// define the file imports with no label, that the import is to give one,
/// since a define is cited by its label and not by its name.
fn out_of_scope(scope: &FileScope, cited: &str, said: String) -> String {
    match scope
        .imports
        .iter()
        .find(|i| i.alias == cited && i.label.is_none())
    {
        Some(i) => format!(
            "{said}; {cited} is the define import definition {}/{} brings in, which a line cites by a label its import gives, as `(D1)`: add one",
            i.module, i.name
        ),
        None => said,
    }
}

/// What to say of a citation that names nothing.
pub fn unresolved(cited: &str) -> String {
    if cited.contains('/') {
        return format!(
            "{cited} is cited by its path; an item is imported, and cited by the name its import gives it"
        );
    }
    format!("{cited} is neither imported nor a theorem of this file")
}

pub fn check_citations(
    report: &mut Report,
    thm: &Theorem,
    items: &IndexMap<String, Item>,
    methods: &IndexMap<String, &Record>,
    scopes: &[FileScope],
) {
    let numbers: IndexSet<&StepNo> =
        thm.steps.iter().filter_map(|s| s.number.number()).collect();
    let shape = CheckedTheorem::of(thm);
    for step in &thm.steps {
        let just = &step.just;
        let scope = labels_in_scope(thm, &shape, step, scopes);
        // The step's own `from` list: a calculation gathers its links'
        // citations, and two links may cite one line.
        let own = &just.from;
        let what = step.called();
        for r in named_twice(own) {
            report.say(&thm.path, just.line, cited_twice(&what, r));
        }
        // A chain's lines are in the chain's order (`SYNTAX.md`, a list is
        // in order).
        let chained = just.head.is(Method::Transitivity);
        if let Some(said) = out_of_order(&what, own).filter(|_| !chained) {
            report.say(&thm.path, just.line, said);
        }
        for r in &just.refs {
            if is_label(r) {
                if !scope.contains_key(r) {
                    report.say(
                        &thm.path,
                        just.line,
                        out_of_scope(
                            &scopes[thm.scope],
                            r,
                            format!(
                                "{} cites {r}, which is not in scope here",
                                step.called()
                            ),
                        ),
                    );
                }
                continue;
            }
            match StepNo::parse(r).filter(|cited| numbers.contains(cited)) {
                None => report.say(
                    &thm.path,
                    just.line,
                    format!("{} cites line {r}, which does not exist", step.called()),
                ),
                Some(cited) => {
                    let cited = StepPlace::Step(cited);
                    if let Some(why) = out_of_reach(thm, &shape, &cited, step) {
                        report.say(
                            &thm.path,
                            just.line,
                            format!("{} cites line {r}, {why}", step.called()),
                        );
                    }
                }
            }
        }
        if let Some(target) = &just.target {
            if item_kind(target).is_some() {
                report.say(
                    &thm.path,
                    just.line,
                    format!(
                        "{} instantiates {target}; the target of instantiate is a line or a label, never an item",
                        step.called()
                    ),
                );
            }
        }
        if let Head::Method(m) = &just.head {
            if !methods.contains_key(m.as_str()) {
                report.say(
                    &thm.path,
                    just.line,
                    format!(
                        "{} is in no record of corpus/db/methods.records",
                        m.as_str()
                    ),
                );
            }
        }
        // The item a step cites, as its head or as what it obtains from,
        // resolves, and its prefix is its kind.
        if let Some(cited) = just.cited_item() {
            let kind = item_kind(&cited).expect("a citation opens with a prefix");
            match items.get(&just.item(&cited)) {
                None => report.say(&thm.path, just.line, unresolved(&cited)),
                Some(item) if item.cited_as() != kind => report.say(
                    &thm.path,
                    just.line,
                    format!("{cited} names {}", item.described()),
                ),
                Some(_) => {}
            }
        }
        let at = Cited {
            thm,
            items,
            scopes,
            numbers: &numbers,
            scope: &scope,
            shape: &shape,
            step,
        };
        for req in &step.requires {
            at.check_reason(report, req, "requires line");
        }
        // A chain line's or a row's own reason cites as a requires line's
        // does, whatever change a row is read as making.
        for req in &proof::chain_reasons(just, &thm.path, &RowsMet::default()) {
            let what = if just.head.is(Method::Calculation) {
                "chain line"
            } else {
                "row"
            };
            at.check_reason(report, req, what);
        }
    }
    // A let's reason is written as a requires line's is, and is read under
    // the step below the let (`Theorem::step_after`), as its requires lines
    // are.
    for d in &thm.defines {
        if d.reason.is_none() && d.requires.is_empty() {
            continue;
        }
        let Some(step) = thm.step_after(d.line) else {
            continue;
        };
        let scope = labels_in_scope(thm, &shape, step, scopes);
        let at = Cited {
            thm,
            items,
            scopes,
            numbers: &numbers,
            scope: &scope,
            shape: &shape,
            step,
        };
        let reason = d
            .reason
            .as_ref()
            .map(|r| r.shown(Written::new("", &thm.path, r.line)));
        if let Some(req) = &reason {
            at.check_reason(report, req, &format!("the reason under let {}", d.label));
        }
        // So is each requires line under it: its citation resolves as any
        // requires line's does.
        for q in &d.requires {
            at.check_reason(
                report,
                q,
                &format!("the requires line under let {}", d.label),
            );
        }
        // It is the let's, and rests on nothing written below the let; nor
        // do the requires lines under it, which are read as the step's.
        let lines = reason
            .iter()
            .chain(&d.requires)
            .flat_map(|q| q.lines().iter().map(move |r| (r, q)));
        for (r, by) in lines {
            let below = thm
                .steps
                .iter()
                .find(|s| s.number.number().is_some_and(|n| fmt(n) == *r))
                .is_some_and(|s| s.line > d.line);
            if below || *r == d.label {
                let what = if reason.as_ref().is_some_and(|x| x.line == by.line) {
                    "the reason"
                } else {
                    "the requires line"
                };
                report.say(
                    &thm.path,
                    by.line,
                    format!(
                        "{what} under let {} cites {r}, which is not above the let",
                        d.label
                    ),
                );
            }
        }
    }
}

/// Where a requires line's citations are read: its step, and what is in
/// scope there.
struct Cited<'a> {
    thm: &'a Theorem,
    items: &'a IndexMap<String, Item<'a>>,
    scopes: &'a [FileScope],
    numbers: &'a IndexSet<&'a StepNo>,
    scope: &'a IndexMap<String, Declared>,
    shape: &'a CheckedTheorem,
    step: &'a Step,
}

impl Cited<'_> {
    /// A requires line's reason, or a let's, names a method, an item or a
    /// line, and each thing it cites is there to cite. `what` names the line
    /// in a message.
    fn check_reason(&self, report: &mut Report, req: &Requires, what: &str) {
        let (thm, scopes) = (self.thm, self.scopes);
        let text = &req.how;
        let no = req.line;
        let unread = match &req.by {
            Err(_) => true,
            Ok(by) => by.head == Head::Lines && by.unproduced.is_some(),
        };
        if unread {
            report.say(
                &thm.path,
                no,
                format!(
                    "{what} justified by {}, which is neither a method, an item, nor a line",
                    repr(prefix(text, 40))
                ),
            );
        }
        // A manipulation names the one line it manipulates (`GRAMMAR.md`,
        // requires lines): `weakening, from 2.1`.
        if let Ok(by) = &req.by {
            if let (Head::Manipulation(made), Some(_)) = (&by.head, &by.unproduced) {
                report.say(
                    &thm.path,
                    no,
                    format!(
                        "{what} names {made}, which manipulates one line, and cites {}: `{made}, from L`",
                        match by.from.len() {
                            0 => "none".to_string(),
                            n => format!("{n}"),
                        }
                    ),
                );
            }
        }
        // A requires line cites an item like any other citation, so its
        // pointer resolves and its prefix matches the item's kind.
        if let Some((cited, kind)) = req.cited_item() {
            match self.items.get(&self.step.just.item(&cited)) {
                None => report.say(&thm.path, no, unresolved(&cited)),
                Some(item) if item.cited_as() != kind => report.say(
                    &thm.path,
                    no,
                    format!("{cited} names {}", item.described()),
                ),
                Some(_) => {}
            }
        }
        let refs = req.lines();
        for r in named_twice(refs) {
            report.say(&thm.path, no, cited_twice(what, r));
        }
        if let Some(said) = out_of_order(what, refs) {
            report.say(&thm.path, no, said);
        }
        for r in refs {
            if is_label(r) {
                if !self.scope.contains_key(r) {
                    report.say(
                        &thm.path,
                        no,
                        out_of_scope(
                            &scopes[thm.scope],
                            r,
                            format!("{what} cites {r}, which is not in scope here"),
                        ),
                    );
                }
                continue;
            }
            match StepNo::parse(r).filter(|cited| self.numbers.contains(cited)) {
                None => report.say(
                    &thm.path,
                    no,
                    format!("{what} cites line {r}, which does not exist"),
                ),
                Some(cited) => {
                    let cited = StepPlace::Step(cited);
                    if let Some(why) = out_of_reach(thm, self.shape, &cited, self.step)
                    {
                        report.say(
                            &thm.path,
                            no,
                            format!("{what} cites line {r}, {why}"),
                        );
                    }
                }
            }
        }
    }
}

regex!(DECLARED_WORD, r"[A-Za-z]{2,}");

/// Every literal word appearing in a declared pattern.
pub fn declared_words(records: &[Record]) -> IndexSet<String> {
    let mut out = IndexSet::new();
    for r in records {
        if r.kind == RecordKind::Notation {
            for m in DECLARED_WORD.find_iter(r.field_or_empty("pattern")) {
                out.insert(m.as_str().to_string());
            }
        }
    }
    out
}

/// Where a pattern puts two holes side by side, as distance does in |CA|,
/// the names filling them run together in the text. If they spell a
/// declared word, a reader reads the word and so does anything lexing the
/// text.
///
/// Points are capitals throughout this corpus, which keeps |AN| clear of the
/// word `an`, but that is a convention of school geometry and not a rule:
/// topology and differential geometry both name points with lowercase
/// letters, and set.mm's plane is ℂ, where a point would naturally be z or
/// w. So the collision is checked rather than assumed away.
pub fn check_run_together(
    report: &mut Report,
    thm: &Theorem,
    words: &IndexSet<String>,
    g: &Grammar,
) {
    // A run of letters the lexer read whole as a word, between the bars of
    // |xy| or straight after ∠, where two names were meant.
    let whole = |t: &Token, next: Option<&Token>| {
        words.contains(t.text.as_str())
            && t.text.chars().count() > 1
            && !next.is_some_and(|n| {
                n.kind == TokenKind::Name && n.at == t.at + t.text.chars().count()
            })
    };
    for s in &thm.steps {
        for line in written_tokens(slice::from_ref(&s.claim), g) {
            for (i, t) in line.iter().enumerate() {
                let next = line.get(i + 1);
                let end = t.at + t.text.chars().count();
                // The mark touches the run, with no space between: `|xy|`,
                // and not the bars of `|H| divides |G|`.
                let before = i
                    .checked_sub(1)
                    .and_then(|b| line.get(b))
                    .filter(|b| b.at + b.text.chars().count() == t.at);
                let barred = before.is_some_and(|b| b.text == "|")
                    && next.is_some_and(|n| n.text == "|" && n.at == end);
                let angled = before.is_some_and(|b| b.text == "∠") && whole(t, next);
                if !((barred && whole(t, next)) || angled) {
                    continue;
                }
                report.say(
                    &thm.path,
                    s.line,
                    format!(
                        "{} writes {} in a notation whose holes are adjacent, and {} is a declared word; rename one of the names so the two do not run together",
                        s.called(),
                        repr(&t.text),
                        repr(&t.text)
                    ),
                );
            }
        }
    }
}

/// A substitution may not capture. If the term being substituted names a
/// variable bound where it lands, the step is rejected rather than the
/// variable quietly renamed, because renaming would make the machine do
/// something the page does not show.
pub fn check_capture(report: &mut Report, thm: &Theorem, known: &Known) {
    let binders = known.env.g.binders();
    for s in &thm.steps {
        if !s.just.head.is(Method::Instantiate) {
            continue;
        }
        let Some(target) = s.just.target.clone() else {
            continue;
        };
        // The letters a binder in the target line binds: what the grammar
        // says each binding notation holds. A line that does not read is
        // `check_formulas`'s to report.
        let landing = known.scope(s).get(&target).cloned();
        let mut bound: BTreeSet<String> = BTreeSet::new();
        for tree in landing.iter().flat_map(|l| known.sentences(l)) {
            for node in tree.walk() {
                let Some(binds) = binders.get(&node.notation()) else {
                    continue;
                };
                for at in binds.held_of(&node) {
                    if let Some(letter) =
                        node.children().get(at).filter(|l| l.is_name())
                    {
                        bound.insert(letter.text().to_string());
                    }
                }
            }
        }
        // A letter given a value is the one the instantiation takes its
        // binder off, so the value lands where it is no longer bound.
        for name in s.just.values.names() {
            bound.remove(name);
        }
        if bound.is_empty() {
            continue;
        }
        // A value that does not read is the elaborator's to report.
        let Ok(values) = s.just.values.read(known.env.g, &known.sorts) else {
            continue;
        };
        for n in values {
            let value = n.value;
            // Substituting a variable for itself changes nothing and cannot
            // capture. A term that merely mentions the bound name does: that
            // mention refers to an outer binding and would be swallowed.
            if value.is_name() && value.text() == n.name {
                continue;
            }
            let named = value.names();
            let clash: Vec<&String> = named.intersection(&bound).collect();
            if !clash.is_empty() {
                let shown: Vec<&str> = clash.iter().map(|s| s.as_str()).collect();
                report.say(
                    &thm.path,
                    s.just.line,
                    format!(
                        "{} substitutes a term naming {}, which is bound where it lands; a substitution may not capture",
                        s.called(),
                        shown.join(", ")
                    ),
                );
            }
        }
    }
}

/// A statement's range lines say what a short form leans on and nothing
/// more: each letter once, over a set, never against a `let` putting the
/// letter in another set, and only where some quantifier in the theorem
/// writes a bound in place of the letter's set. A line nothing leans on is
/// one a reader reads and then has no use for.
#[allow(clippy::too_many_arguments)]
pub fn check_ranges(
    report: &mut Report,
    path: &str,
    ranges: &[Range],
    lets: &[Written],
    tokens: &[Arc<Vec<Token>>],
    env: crate::sorts::Env,
    sorts: &Sorts,
) {
    let mut said: IndexMap<&str, &Range> = IndexMap::new();
    for range in ranges {
        let set = Written::new(&range.set, path, range.line);
        match set.formula().and_then(|s| s.read(env.g, sorts)) {
            Err(p) => report.say(path, range.line, p.message),
            Ok(set) if holds(set.sort()).is_none() && !set.sort().is("set") => report
                .say(
                    path,
                    range.line,
                    format!(
                        "{} is not a set, so nothing can range over it",
                        repr(&range.set)
                    ),
                ),
            Ok(_) => {}
        }
        for name in &range.names {
            if said.contains_key(name.as_str()) {
                report.say(
                    path,
                    range.line,
                    format!("the statement already says what {name} ranges over"),
                );
                continue;
            }
            said.insert(name, range);
            // `for all ε > 0`, `there is δ > 0`: the quantifier, the name,
            // and an order in place of the set. Its tree is the long form's,
            // so it is told by how it is written.
            const ORDERS: [&str; 5] = [">", "≥", "<", "≤", "≠"];
            let short = tokens.iter().any(|line| {
                line.windows(4).any(|w| {
                    let opens = matches!(
                        (w[0].text.as_str(), w[1].text.as_str()),
                        ("for", "all") | ("there", "is") | ("there", "exists")
                    );
                    opens
                        && w[2].kind == TokenKind::Name
                        && &w[2].text == name
                        && ORDERS.contains(&w[3].text.as_str())
                })
            });
            if !short {
                report.say(
                    path,
                    range.line,
                    format!(
                        "the statement says what {name} ranges over, and no quantifier leaves {name}'s set out"
                    ),
                );
            }
        }
    }
    for body in lets {
        let introduced = Introduction::read(body.clone());
        let (Form::Member, Some(letter)) = (&introduced.form, introduced.name()) else {
            continue;
        };
        let Some(range) = said.get(letter) else {
            continue;
        };
        // A part that does not read is `check_formulas`'s to report.
        let range_set = Written::new(&range.set, path, range.line);
        let (Ok(put), Ok(over)) = (
            introduced.asserted(env.g, sorts),
            range_set.formula().and_then(|s| s.read(env.g, sorts)),
        ) else {
            continue;
        };
        let [membership] = put.as_slice() else {
            continue;
        };
        let set = &membership.children()[1];
        if !set.spelt_alike(&over) {
            report.say(
                path,
                body.line(),
                format!(
                    "the statement says {letter} ranges over {}, and this line puts it in {}",
                    range.set,
                    env.g.print(set)
                ),
            );
        }
    }
}

/// Every variable's sort is on the page, so the parser never infers one.
///
/// A `let` line gives it, and so does the claim of the `obtain` step that
/// introduces a name. Without that rule a parser would have to chase the
/// cited item's conclusion to learn a sort, and sorts are what disambiguate
/// a notation, so two implementations chasing differently would parse the
/// same formula differently.
pub fn check_sorts(report: &mut Report, thm: &Theorem, known: &Known) {
    // What says a name's sort, in the claim's standard form: its
    // membership, `X ⊆ A` among them as X ∈ 𝒫A, its being a set or a point,
    // or a function's type.
    const SAYING: [NotationId; 4] = [MEMBERSHIP, EXISTS, IS_A_POINT, FUNCTION_TYPE];
    for s in &thm.steps {
        if !s.just.head.is(Method::Obtain) {
            continue;
        }
        let Some(claim) = known.whole_as_written(&s.claim) else {
            continue; // `check_formulas` says it does not read
        };
        let said = matching::standard(&claim, known.ctx).walk();
        for v in &s.just.obtained {
            let stated = said.iter().any(|n| {
                let own = |x: &Node| x.is_name() && x.text() == *v;
                // A group's sentence says what its identity is too.
                (SAYING.contains(&n.notation())
                    && n.children().first().is_some_and(own))
                    || (n.notation() == IS_A_GROUP && n.children().iter().any(own))
            });
            if !stated {
                report.say(
                    &thm.path,
                    s.line,
                    format!(
                        "{} obtains {v} without stating its sort; the claim of an obtain states the membership of each name it introduces, so no sort is inferred",
                        s.called()
                    ),
                );
            }
        }
    }
}

/// A define carries a reading, and a note belongs to a block.
///
/// A define names an object and asserts nothing, so the acceptance test has
/// nothing to check about it and a reader can meet a construction with no
/// idea why it is there. The reading is the one line saying what the name
/// means in words. Nothing can judge the words, but their absence is the
/// commonest way for the device to be forgotten, so that much is required.
pub fn check_readings(report: &mut Report, thm: &Theorem) {
    for d in &thm.defines {
        if thm.under.get(&d.label).is_none_or(|u| u.reads.is_none()) {
            report.say(
                &thm.path,
                d.line,
                format!(
                    "let {} carries no `reads` line saying what the name means",
                    d.label
                ),
            );
        }
    }
    for step in &thm.steps {
        if let Some((_, line)) = &step.note {
            if !step.just.head.takes_block() {
                report.say(
                    &thm.path,
                    *line,
                    format!(
                        "{} carries a note and opens no block; a note says what a block is doing",
                        step.called()
                    ),
                );
            }
        }
    }
}

/// A numbered step is there to be used (`SYNTAX.md`, Steps): another step,
/// a requires line, a row or a let's reason cites it, an angle written
/// below rests on the difference it says (`relied`, from
/// `angles::steps_relied_on`), or it is the last step of its part of a
/// block, or of the proof, which says what that part owes. Any other step
/// says something nothing goes on to use.
pub fn check_steps_used(report: &mut Report, thm: &Theorem, relied: &BTreeSet<String>) {
    let mut cited: BTreeSet<String> = relied.clone();
    for step in &thm.steps {
        cites(&step.just, &mut cited);
        for r in step.requires.iter().chain(&step.requires_within) {
            if let Ok(by) = &r.by {
                cites(by, &mut cited);
            }
        }
    }
    for d in &thm.defines {
        if let Some(Ok(by)) = d.reason.as_ref().map(|r| &r.by) {
            cites(by, &mut cited);
        }
    }
    for r in thm.unstepped_requires() {
        if let Ok(by) = &r.by {
            cites(by, &mut cited);
        }
    }
    for (i, step) in thm.steps.iter().enumerate() {
        let number = step.number.to_string();
        // The theorem proved `by` a method is what the proof ends with, and
        // a `suffices` line's step gives the statement after it.
        if cited.contains(&number) || step.proves_theorem() || step.number.is_closing()
        {
            continue;
        }
        let depth = step.number.depth();
        // A step at the theorem's own place stands in no block, so no step
        // follows it there.
        let Some(above) = depth.checked_sub(1) else {
            continue;
        };
        let parent = step.number.prefix(above);
        let followed = thm.steps[i + 1..].iter().any(|s| {
            s.number.depth() == depth
                && s.number.prefix(depth - 1) == parent
                && s.part == step.part
        });
        if !followed {
            continue;
        }
        // What a reason matching no production cites is not known, so no
        // step it may cite, one above it, is said to be cited by nothing:
        // the line is told only that it does not read.
        let unread_below = thm.steps[i + 1..].iter().any(|s| {
            s.just.unproduced.is_some()
                || s.requires
                    .iter()
                    .any(|r| r.by.as_ref().map_or(true, |by| by.unproduced.is_some()))
        });
        if unread_below {
            continue;
        }
        report.say(
            &thm.path,
            step.line,
            format!(
                "{} is cited by nothing, and is not the last step of its part",
                step.called()
            ),
        );
    }
}

/// What a justification cites, into `cited`: its lines and labels, among
/// them those its chain and rows cite (`Justification::refs`), an
/// instantiate's target, and the line it contradicts.
fn cites(just: &Justification, cited: &mut BTreeSet<String>) {
    cited.extend(just.refs.iter().cloned());
    cited.extend(just.target.iter().cloned());
    cited.extend(just.contradicting.iter().cloned());
}

/// The last step of a proof is the theorem's conclusion (`SYNTAX.md`): its
/// sentences, in order, each one formula with the statement's, as
/// `Known::alike` compares two. A sentence that does not read is reported by
/// `check_formulas`, and not compared here.
pub fn check_last_step(report: &mut Report, thm: &Theorem, known: &Known) {
    // A theorem proved `by` a method ends with that method's block, whose
    // claim is the conclusion itself; each part's last step is checked
    // against what the part owes (`formulas::check_block_ends`).
    if thm.steps.first().is_some_and(Step::proves_theorem) {
        return;
    }
    let Some(last) = thm.steps.iter().rev().find(|s| s.number.depth() == 1) else {
        report.say(
            &thm.path,
            thm.line,
            format!("{} {} has no steps", thm.called, thm.name),
        );
        return;
    };
    // A claim of several sentences is their conjunction, and so is one
    // sentence joining them with "and" (`SYNTAX.md`), so each side is
    // compared as the conjuncts it says, in order.
    let read = |w: &Written| -> Option<Vec<Node>> {
        let mut out = Vec::new();
        for s in w.sentences() {
            out.extend(known.conjuncts(&known.read_as_written(&s)?));
        }
        Some(out)
    };
    let stated = Written::new(&thm.conclusion, &thm.path, thm.line);
    let (Some(claimed), Some(stated)) = (read(&last.claim), read(&stated)) else {
        return;
    };
    let same = claimed.len() == stated.len()
        && claimed.iter().zip(&stated).all(|(a, b)| known.alike(a, b));
    if !same {
        report.say(
            &thm.path,
            last.line,
            format!(
                "{} is the last, and does not claim what {} states",
                last.called(),
                thm.name
            ),
        );
    }
}

/// The files of the corpus, each with its theorems, in the order the
/// theorems were read.
fn by_file(theorems: &[Arc<Theorem>]) -> IndexMap<&str, Vec<&Theorem>> {
    let mut files: IndexMap<&str, Vec<&Theorem>> = IndexMap::new();
    for thm in theorems {
        files.entry(thm.module()).or_default().push(thm);
    }
    files
}

/// What a proof file defines outside its theorems and what it imports.
///
/// Two definitions of one name are a defect wherever both could be read:
/// two the file writes, one it writes and one it imports, two it imports,
/// or a proof's own define under a name the file already gives something.
/// A definition imported and never used is a defect, as an import cited
/// from nowhere is. A define outside a theorem carries a reading like any
/// other, and its label is not one a theorem below it also uses.
/// The functions a define gives: a define with an argument, and the
/// sequences of a recursion. A define of a set or a number gives none.
fn functions_defined(text: &str) -> Vec<String> {
    match define_parts(text) {
        Built(said) => match said.one() {
            Some(d) if d.params.is_empty() => Vec::new(),
            _ => said.names(),
        },
        Declined(_) => Vec::new(),
    }
}

/// A file applies each library function it imports. An import is one of a
/// function only where its full name is a function's record
/// (`link_functions`), so where it comes from is not asked again here.
pub fn check_function_imports(
    report: &mut Report,
    scopes: &[FileScope],
    files_tokens: &[Vec<Arc<Vec<Token>>>],
) {
    for (scope, tokens) in scopes.iter().zip(files_tokens) {
        let mut seen: IndexSet<&str> = IndexSet::new();
        for fi in &scope.functions {
            let (path, no, name) = (&scope.path, fi.line, fi.name.as_str());
            if !seen.insert(name) {
                report.say(path, no, format!("{name} is imported twice"));
                continue;
            }
            // Applied: the name written with a bracket after it.
            let applied = tokens.iter().any(|line| {
                line.windows(2).any(|w| {
                    w[0].kind == TokenKind::Name
                        && w[0].text == name
                        && w[1].text == "("
                })
            });
            if !applied {
                report.say(path, no, format!("imports {name} and never applies it"));
            }
        }
    }
}

/// The tokens of every formula each file of `scopes` writes, by the file's
/// place (`file_tokens`).
pub fn files_tokens(
    theorems: &[Arc<Theorem>],
    scopes: &[FileScope],
    g: &Grammar,
) -> Vec<Vec<Arc<Vec<Token>>>> {
    let mut by_scope: Vec<Vec<&Theorem>> = vec![Vec::new(); scopes.len()];
    for t in theorems {
        by_scope[t.scope].push(t);
    }
    scopes
        .iter()
        .zip(by_scope)
        .map(|(scope, thms)| file_tokens(&thms, scope, g))
        .collect()
}

/// The tokens of every formula a file writes: its theorems' and its own
/// defines', of phrases among them (`theorem_tokens`, `define_formulas`).
fn file_tokens(
    theorems: &[&Theorem],
    scope: &FileScope,
    g: &Grammar,
) -> Vec<Arc<Vec<Token>>> {
    let mut out: Vec<Arc<Vec<Token>>> =
        theorems.iter().flat_map(|t| theorem_tokens(t, g)).collect();
    let defines: Vec<Written> = scope
        .defines
        .iter()
        .chain(&scope.phrases)
        .flat_map(define_formulas)
        .collect();
    out.extend(written_tokens(&defines, g));
    out
}

/// A proof's own function does not take the name of a library function its
/// file imports.
///
/// Where the file imports C, `C(n, k)` is the binomial coefficient on every
/// line of it, so a reader never has to ask which C a line means. A define
/// with an argument, a sequence, a `let f : A → B` or a `let f be a function
/// on X`, and a definition imported under the name, are each a function of
/// the proof's; a set or a number with that letter is not, and may be
/// written. A file that does not import C may give the letter to a function
/// of its own.
pub fn check_function_names(
    report: &mut Report,
    theorems: &[Arc<Theorem>],
    scopes: &[FileScope],
    functions: &IndexMap<String, Function>,
) {
    let mut say = |path: &str, no: usize, name: &str, imported: &IndexSet<Symbol>| {
        if let Some(f) = functions.get(name).filter(|_| imported.contains(name)) {
            report.say(
                path,
                no,
                format!(
                    "{name} is the library's function, {}, which this file imports; name this function something else",
                    f.cited()
                ),
            );
        }
    };
    for scope in scopes {
        let imported = scope.function_names();
        for d in &scope.defines {
            for name in functions_defined(&d.text) {
                say(&scope.path, d.line, &name, &imported);
            }
        }
        for (alias, (_, d)) in &scope.linked {
            if !functions_defined(&d.text).is_empty() {
                let no = scope
                    .imports
                    .iter()
                    .find(|i| &i.alias == alias)
                    .map_or(0, |i| i.line);
                say(&scope.path, no, alias, &imported);
            }
        }
    }
    for thm in theorems {
        let imported = scopes[thm.scope].function_names();
        for d in &thm.defines {
            for name in functions_defined(&d.text) {
                say(&thm.path, d.line, &name, &imported);
            }
        }
        let lets = thm
            .hypotheses
            .iter()
            .filter(|h| h.kind == Intro::Let)
            .map(|h| (h.text.as_str(), h.line))
            .chain(thm.steps.iter().flat_map(|s| {
                s.openers
                    .iter()
                    .filter(|o| o.kind == Intro::Let)
                    .map(|o| (o.text.as_str(), o.line))
            }));
        for (text, no) in lets {
            let body = sorts::unlabel(text);
            let body = str::trim(body.trim_start_matches("let"));
            let said = Introduction::read(Written::new(body, &thm.path, no));
            let function = matches!(
                said.form,
                Form::Function | Form::FunctionBeing { .. } | Form::FunctionOn { .. }
            );
            if let (true, Some(name)) = (function, said.name()) {
                say(&thm.path, no, name, &imported);
            }
        }
    }
}

/// Every define a file writes outside its theorems reads: its rule and its
/// arguments' domains, with the sorts the definitions above it give. One
/// that does not read is said here, at its line, whether or not a theorem
/// uses it, and the passes that gather definitions leave it out.
pub fn check_file_defines(report: &mut Report, env: crate::sorts::Env) {
    let binders = env.g.binders();
    for (src, scope) in env.scopes.iter().enumerate() {
        for d in &scope.defines {
            let defined = match sorts::file_define(d, src, env) {
                Ok(Some(defined)) => defined,
                Ok(None) => continue,
                Err(p) => {
                    report.say(
                        &scope.path,
                        d.line,
                        format!("define {}: {}", d.label, p.message),
                    );
                    continue;
                }
            };
            // Outside the theorems no `let` introduces anything, so a letter
            // the define writes is one of its arguments, or a name an import
            // or a define above it gives: `for k ∈ {1, …, N}` written there
            // names an N nothing gives.
            let mut given: BTreeSet<String> = scope
                .function_names()
                .into_iter()
                .map(|name| name.to_string())
                .collect();
            given.extend(
                visible(env.scopes, src, d.line)
                    .into_iter()
                    .map(|v| v.name.clone()),
            );
            let written: Vec<&Node> = match &defined {
                Defined::Term(body) => vec![body],
                Defined::Rule(rule) => {
                    given.extend(rule.params.iter().map(|p| p.name.clone()));
                    iter::once(&rule.body)
                        .chain(rule.read.iter().map(|p| &p.domain))
                        .collect()
                }
            };
            let free: BTreeSet<String> = written
                .into_iter()
                .flat_map(|n| matching::free_names(n, &binders))
                .filter(|n| !given.contains(n))
                .collect();
            for name in free {
                report.say(
                    &scope.path,
                    d.line,
                    format!(
                        "define {} writes {name}, which neither its arguments nor an import or a define above it gives",
                        d.label
                    ),
                );
            }
        }
    }
}

/// Every import of a phrase's define is used: a step cites it, or a formula
/// of the file writes the phrase, its words standing in the tokens in order
/// (`files_tokens`, by scope).
pub fn check_phrase_imports(
    report: &mut Report,
    theorems: &[Arc<Theorem>],
    scopes: &[FileScope],
    records: &[Record],
    files_tokens: &[Vec<Arc<Vec<Token>>>],
) {
    let phrases: IndexMap<String, &Record> = records
        .iter()
        .filter(|r| r.kind == RecordKind::Notation && r.phrase.is_some())
        .map(|r| (r.name.clone(), r))
        .collect();
    for (at, scope) in scopes.iter().enumerate() {
        let cited: IndexSet<String> = theorems
            .iter()
            .filter(|t| t.scope == at)
            .flat_map(|thm| cited_items(thm).into_iter().map(|(name, _)| name))
            .collect();
        for i in &scope.items {
            let full = i.full();
            let Some(notation) = phrases.get(full.as_str()) else {
                continue;
            };
            if cited.contains(full.as_str()) {
                continue;
            }
            let pattern = notation.field("pattern").unwrap_or_default();
            // The words after its first slot, up to the next: `is a Sylow`
            // of `_ is a Sylow _-subgroup of _`.
            let words: Vec<&str> = notation::patterns_of(pattern)
                .first()
                .map(|p| match p.split_once(" ∞)") {
                    None if p.starts_with("∫(") => vec!["∫"],
                    // A phrase over a sequence or a series opens on a
                    // bracket closed by ∞, `lim(_ → ∞)` or `Σ(_ = _ to ∞)`:
                    // the word before it and ∞.
                    Some((before, _)) => before
                        .split_whitespace()
                        .last()
                        .into_iter()
                        .chain(["∞"])
                        .collect(),
                    None => p
                        .split_whitespace()
                        .skip(1)
                        .take_while(|w| !w.starts_with('_'))
                        .collect(),
                })
                .unwrap_or_default();
            let tokens = files_tokens.get(at).map(Vec::as_slice).unwrap_or_default();
            let signs = symbol_signs(pattern);
            // `q is also a B` writes "q is a B" (`Written::sentences`).
            let also: Vec<&str> = match words.split_first() {
                Some((&"is", rest)) => {
                    ["is", "also"].iter().chain(rest).copied().collect()
                }
                _ => Vec::new(),
            };
            let written = tokens.iter().any(|t| {
                writes_words(t, &words)
                    || (!also.is_empty() && writes_words(t, &also))
                    || writes_signs(t, &signs)
            });
            if !written {
                report.say(
                    &scope.path,
                    i.line,
                    format!(
                        "imports {} and neither cites it nor writes its phrase",
                        i.alias
                    ),
                );
            }
        }
    }
}

/// Whether `words` stand in `tokens` one after another. The page's text is
/// split at a hyphen, `torsion-free` into three tokens, so a word is too.
fn writes_words(tokens: &[Token], words: &[&str]) -> bool {
    let words: Vec<&str> = words
        .iter()
        .flat_map(|w| {
            w.split('-')
                .enumerate()
                .flat_map(|(i, p)| (i > 0).then_some("-").into_iter().chain([p]))
        })
        .collect();
    !words.is_empty()
        && tokens
            .windows(words.len())
            .any(|w| w.iter().zip(&words).all(|(t, word)| t.text == *word))
}

/// The signs a symbol's pattern writes after its slot, each a token, up to
/// its index: `′` of `_′`, `^` and `(` of `_^(_)`, which the page writes
/// `f⁽ᵏ⁾`. Empty for a pattern of words, which spaces part.
fn symbol_signs(pattern: &str) -> Vec<String> {
    let Some(first) = notation::patterns_of(pattern).first().copied() else {
        return Vec::new();
    };
    if first.contains(' ') {
        return Vec::new();
    }
    let Some(after) = first.strip_prefix('_') else {
        return Vec::new();
    };
    after
        .split('_')
        .next()
        .unwrap_or_default()
        .chars()
        .map(String::from)
        .collect()
}

/// Whether the tokens write a symbol's signs in order. A single mark may
/// close a name, since a name's prime is part of it to the lexer: `f′`.
fn writes_signs(tokens: &[Token], signs: &[String]) -> bool {
    match signs {
        [] => false,
        [mark] => tokens.iter().any(|t| t.text.ends_with(mark.as_str())),
        _ => {
            let signs: Vec<&str> = signs.iter().map(String::as_str).collect();
            writes_words(tokens, &signs)
        }
    }
}

/// Whether a phrase's slot has a sort the reading of its definition record
/// settles, if only as a set of things of any sort.
fn settles(sorts: &Sorts, slot: &str) -> bool {
    sorts
        .get(slot)
        .and_then(Sort::full)
        .is_some_and(|w| *w != Whole::Open)
}

/// Which phrase define a reading is of (`phrase_readings`): the file the
/// define is in and its label.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PhraseKey {
    pub path: String,
    pub label: String,
}

impl PhraseKey {
    /// The key of the define a phrase line is.
    fn of(d: &DefineLine) -> PhraseKey {
        PhraseKey {
            path: d.path.clone(),
            label: d.label.clone(),
        }
    }
}

/// A phrase define as read once, which its check (`check_phrases`) and
/// every reading built from it (`symbol_recursions`, the slot sets) take
/// (`phrase_readings`).
pub struct PhraseReading {
    /// The define's parts.
    phrase: Phrase,
    /// The definition record the define stands for, by its place among the
    /// records.
    record: usize,
    /// Each statement of the record read, in order, or why it does not.
    trees: Vec<Result<Node, String>>,
    /// The letters of its ranges no quantifier of its meaning binds
    /// (`Written::range_bound_letters`), of every statement that reads.
    range_bound: Vec<Symbol>,
    /// Its `for` conditions read.
    conditions: ConditionsRead,
}

impl PhraseReading {
    /// Every statement read; None where one does not, which
    /// `check_phrases` reports.
    fn all_read(&self) -> Option<Vec<Node>> {
        self.trees
            .iter()
            .map(|t| t.as_ref().ok().cloned())
            .collect()
    }

    /// The set each membership condition of its `for` part puts its slot
    /// in, by slot (`LibraryReading::slot_sets`).
    pub fn slot_sets(&self) -> &IndexMap<String, Node> {
        &self.conditions.sets
    }

    /// The letters of its ranges no quantifier of its meaning binds, which
    /// are no range lines (`Written::range_bound_letters`).
    pub fn range_bound(&self) -> &[Symbol] {
        &self.range_bound
    }

    /// The definition record, by its place among the records.
    pub fn record(&self) -> usize {
        self.record
    }
}

/// Each phrase define read, its record's statements and its `for`
/// conditions, with the sorts the record's reading gives, by the define's
/// file and label. A define that writes no phrase, or makes no definition
/// record, is none.
pub fn phrase_readings(
    records: &[Record],
    record_sorts: &IndexMap<usize, Sorts>,
    env: crate::sorts::Env,
) -> IndexMap<PhraseKey, PhraseReading> {
    let mut out = IndexMap::new();
    for scope in env.scopes {
        for d in &scope.phrases {
            let Built(DefineParts::Phrase(p)) = define_parts(&d.text) else {
                continue;
            };
            let made = records.iter().position(|r| {
                r.kind == RecordKind::Definition
                    && r.path == d.path
                    && r.phrase.as_deref() == Some(d.label.as_str())
            });
            let Some(at) = made else {
                continue;
            };
            // A definition record is an item, whose sorts every reading has.
            let Some(sorts) = record_sorts.get(&at) else {
                continue;
            };
            // A statement is read whole, and its meaning alone for the
            // letters its ranges bind; either not reading is the
            // statement's, which `check_phrases` reports.
            let mut trees = Vec::new();
            let mut range_bound = Vec::new();
            for w in records[at].stated() {
                let read =
                    w.formula()
                        .and_then(|s| s.read(env.g, sorts))
                        .and_then(|t| {
                            range_bound.extend(w.range_bound_letters(env.g, sorts)?);
                            Ok(t)
                        });
                trees.push(read.map_err(|problem| problem.message));
            }
            let conditions = conditions_read(&p, d, env.g, sorts);
            out.insert(
                PhraseKey::of(d),
                PhraseReading {
                    phrase: p,
                    record: at,
                    trees,
                    range_bound,
                    conditions,
                },
            );
        }
    }
    out
}

/// Every define of a phrase says what its phrase means in so many words
/// (`SYNTAX.md`, "A define may name a phrase"): it has a `reads` line and a
/// label of its own; its meaning reads; the letters of its phrase are the
/// letters its meaning leaves free, each a slot, and the meaning settles
/// what each slot takes; and where its phrase is a pattern another notation
/// already writes, the sort of some slot tells the two apart
/// (`phrase_taken`). `records` hold the two records each define stands for
/// (`corpus::phrases`).
pub fn check_phrases(
    report: &mut Report,
    records: &[Record],
    env: crate::sorts::Env,
    record_sorts: &IndexMap<usize, Sorts>,
    readings: &IndexMap<PhraseKey, PhraseReading>,
) {
    let binders = env.g.binders();
    for scope in env.scopes {
        let mut labels: Vec<&str> = scope
            .defines
            .iter()
            .map(|d| d.label.as_str())
            .chain(scope.imports.iter().filter_map(|i| i.label.as_deref()))
            .collect();
        for d in &scope.phrases {
            let Built(DefineParts::Phrase(p)) = define_parts(&d.text) else {
                continue;
            };
            let say = |report: &mut Report, what: String| {
                report.say(&scope.path, d.line, format!("define {}: {what}", d.label));
            };
            if labels.contains(&d.label.as_str()) {
                say(report, "its label is another define's too".to_string());
            }
            labels.push(&d.label);
            if scope.under.get(&d.label).is_none_or(|u| u.reads.is_none()) {
                say(report, "carries no `reads` line".to_string());
            }
            let name = phrases::notation_name(d, &p);
            if let Some(why) = phrase_taken(&p, d, &name, records, env) {
                say(report, why);
                continue;
            }
            // A symbol's mark is a token of its own, so `f†` reads one way.
            let mark = p.pieces.iter().find_map(|piece| match piece {
                Piece::Marked { mark, .. } => *mark,
                _ => None,
            });
            let sharing = mark.and_then(|m| {
                env.g
                    .notations
                    .iter()
                    .find(|n| n.name != name && n.pattern.contains(m))
            });
            if let (Some(m), Some(n)) = (mark, sharing) {
                say(
                    report,
                    format!(
                        "its mark {m} is a token of notation {}, `{}`, so `{}` would read two ways",
                        n.name,
                        n.pattern,
                        p.written()
                    ),
                );
                continue;
            }
            let Some(read) = readings.get(&PhraseKey::of(d)) else {
                continue;
            };
            let made = &records[read.record];
            let Some(sorts) = record_sorts.get(&read.record) else {
                continue;
            };
            let mut trees: Vec<Node> = Vec::new();
            for tree in &read.trees {
                match tree {
                    Ok(node) => trees.push(node.clone()),
                    Err(message) => say(report, unread_meaning(&p, message)),
                }
            }
            let conditions = &read.conditions;
            for wrong in conditions
                .wrong
                .iter()
                .chain(&recursion_wrong(&p, &trees, conditions))
            {
                say(report, wrong.clone());
            }
            // What the define states is its phrase `↔` its meaning, or `=`
            // the value it names.
            let stated = trees
                .last()
                .filter(|t| matches!(t.notation(), BICONDITIONAL | EQUALITY));
            let Some([_, meaning]) = stated.map(|t| t.children()) else {
                continue;
            };
            if let Some(commutes) =
                scope.under.get(&d.label).and_then(|u| u.commutes.as_ref())
            {
                if let Some(wrong) =
                    commutes_wrong(&p, &commutes.text, meaning, records, env)
                {
                    report.say(
                        &scope.path,
                        commutes.line,
                        format!("define {}: {wrong}", d.label),
                    );
                }
            }
            let free = matching::free_names(meaning, &binders);
            let slots = p.slots();
            for s in &slots {
                if !free.contains(*s) {
                    say(
                        report,
                        format!(
                            "{s} stands in its phrase, and its meaning does not use it"
                        ),
                    );
                }
            }
            // A function the library declares, σ of "σ(n) = 2n", is its own
            // name, no letter; and a group's identity is the group's.
            let identities = p.group_identities();
            for f in free.iter().filter(|f| {
                !slots.contains(&f.as_str())
                    && !identities.contains(&f.as_str())
                    && !env.g.functions.contains_key(*f)
            }) {
                say(
                    report,
                    format!("its meaning writes {f}, which is no letter of its phrase and nothing in it binds"),
                );
            }
            for slot in &slots {
                if !settles(sorts, slot) {
                    say(
                        report,
                        format!("its meaning does not say what {slot} is: a number, a set, a point; a `where` part may say it is a point, a number, a set, a group or a function"),
                    );
                }
            }
            // A `where` part says only what the meaning leaves open; a `for`
            // part gives every slot its condition, said or not. A phrase
            // another notation writes too says what every slot is, which is
            // what tells the two apart (`phrase_taken`).
            let shared = records
                .iter()
                .any(|r| r.name != name && phrases::writes_alike(&p, r));
            if p.names == PhraseNames::Statement
                && !shared
                && !made.slot_kinds.is_empty()
            {
                let mut alone = made.clone();
                alone.slot_kinds.clear();
                let unaided = sorts::sorts_of_record(&alone, env);
                // A group's piece also names the operation and the
                // identity the meaning writes, which nothing in it says: gⁿ
                // alone reads as a number's power.
                let kinds = made
                    .slot_kinds
                    .iter()
                    .filter(|said| !matches!(said.kind, KindSaid::Group { .. }));
                for said in kinds {
                    if settles(&unaided, &said.slot) {
                        say(
                            report,
                            format!(
                                "its `where` part says what {} is, which its meaning already says",
                                said.slot
                            ),
                        );
                    }
                }
            }
        }
    }
}

/// What is wrong with a define whose phrase another notation writes too
/// (`phrases::taken_by`), if anything. `name` is the notation the define
/// has, or would have: one that may not stand beside the other is left
/// without, so that everything else reads as before
/// (`sorts::settle_phrases`). Of two defines writing one phrase, the first
/// too says what its slots are.
fn phrase_taken(
    p: &Phrase,
    d: &DefineLine,
    name: &str,
    records: &[Record],
    env: crate::sorts::Env,
) -> Option<String> {
    let has_notation = records
        .iter()
        .any(|r| r.kind == RecordKind::Notation && r.name == name);
    let unsaid = p.unsaid_slots();
    if has_notation && unsaid.is_empty() {
        return None;
    }
    let made = records.iter().find(|r| {
        r.kind == RecordKind::Definition
            && r.path == d.path
            && r.phrase.as_deref() == Some(d.label.as_str())
    })?;
    let sort = sorts::phrase_sort(p, made, env);
    let other = phrases::taken_by(p, &sort, records.iter().filter(|r| r.name != name))?;
    let patterns = p.patterns();
    let shared = patterns
        .iter()
        .find(|s| phrases::writes(other, s))
        .unwrap_or(&patterns[0]);
    let why = if phrases::never_shared(p, other) {
        String::new()
    } else if !unsaid.is_empty() {
        format!(
            ", and its `where` part does not say what {}",
            slots_are(&unsaid)
        )
    } else {
        ", and no slot's sort tells the two apart".to_string()
    };
    Some(format!(
        "its phrase is written `{shared}` as notation {} is{why}",
        other.name
    ))
}

/// What is wrong with a phrase define's `commutes` line, if anything: it
/// names two different slots of the phrase, and the meaning with those two
/// swapped is the meaning, met by the orders the meaning's own notations
/// leave free and by equations turned round (`SYNTAX.md`, "A phrase define
/// may carry a `commutes` line"). The swap is checked here so that a line
/// claiming one the meaning does not have is told at its define, rather
/// than where a backend first fails to make it.
fn commutes_wrong(
    p: &Phrase,
    said: &str,
    meaning: &Node,
    records: &[Record],
    env: crate::sorts::Env,
) -> Option<String> {
    let Some(c) = p.commuting(said) else {
        return Some(format!(
            "its `commutes` line says `{}`, where it names two different slots of its phrase, `commutes A and B`",
            said.trim()
        ));
    };
    let slots = p.slots();
    let (first, second) = (slots[c.first], slots[c.second]);
    // Each slot as its meaning reads it, with its sort; a slot the meaning
    // does not use is told by `check_phrases` already.
    let named = |slot: &str| {
        meaning
            .walk()
            .into_iter()
            .find(|n| n.is_name() && n.text().as_str() == slot)
    };
    let (Some(a), Some(b)) = (named(first), named(second)) else {
        return None;
    };
    let ctx = matching::Context::new(env.g, records);
    let same = swap_meeting(meaning, SwappedSlots { a, b }, &ctx).is_some();
    (!same).then(|| {
        format!("its `commutes` line says {first} and {second} stand in no order, and its meaning with them swapped says something else")
    })
}

/// The two slots of a phrase a `commutes` line names, each as its
/// meaning reads it, with its sort.
pub struct SwappedSlots {
    pub a: Node,
    pub b: Node,
}

/// How a meaning meets itself with two of its letters exchanged: by the
/// orders its own notations leave free and by equations turned round, and
/// by nothing that changes a term. None where the swap says something
/// else.
pub fn swap_meeting(
    meaning: &Node,
    slots: SwappedSlots,
    ctx: &matching::Context,
) -> Option<matching::Meeting> {
    let mut swap = matching::Binding::new();
    swap.insert(slots.a.text(), slots.b.clone());
    swap.insert(slots.b.text(), slots.a);
    let swapped = matching::substitute_apart(meaning, &swap, ctx);
    matching::alike_how(meaning, &swapped, ctx, &IndexMap::new(), &IndexMap::new())
        .filter(|m| !m.changes_term())
}

/// How each phrase define with a `commutes` line meets itself with its two
/// slots swapped, by its notation's name (`LibraryReading::commuting`). The
/// notation record a define makes names the two holes, and the definition
/// record it makes states the phrase and its meaning, as the define's one
/// reading read it (`phrase_readings`); `check_phrases` has told any define
/// whose statement does not read or whose swap fails, which is left out
/// here.
pub fn commuting_meanings(
    records: &[Record],
    readings: &IndexMap<PhraseKey, PhraseReading>,
    ctx: &matching::Context,
) -> IndexMap<String, CommutingMeaning> {
    let mut out = IndexMap::new();
    for n in records
        .iter()
        .filter(|r| r.kind == RecordKind::Notation && r.phrase.is_some())
    {
        let Some(Some(Commutes::AnyOrderOf(i, j))) = commutes_said(n).first().copied()
        else {
            continue;
        };
        let made = readings.values().find(|p| {
            let r = &records[p.record];
            r.kind == RecordKind::Definition && r.path == n.path && r.phrase == n.phrase
        });
        let Some(Ok(read)) = made.and_then(|p| p.trees.last()) else {
            continue;
        };
        let (BICONDITIONAL, [phrase, meaning]) = (read.notation(), read.children())
        else {
            continue;
        };
        let (Some(a), Some(b)) = (phrase.children().get(i), phrase.children().get(j))
        else {
            continue;
        };
        let slots = SwappedSlots {
            a: a.clone(),
            b: b.clone(),
        };
        let Some(meeting) = swap_meeting(meaning, slots, ctx) else {
            continue;
        };
        out.insert(
            n.name.clone(),
            CommutingMeaning {
                slots: phrase.children().iter().map(Node::text).collect(),
                meaning: meaning.clone(),
                meeting,
            },
        );
    }
    out
}

/// What a phrase define's meaning that does not read is told: the reader's
/// own reason, and, where its `where` part leaves slots unsaid, that one
/// may say them. An unsaid slot's kind is guessed from the meaning alone,
/// so |AM| with A and M unsaid reads as a product, and the reason then
/// names a guess, `B is a function`, rather than what is missing. The
/// reason may as well be another, a bracket left out, so the slots are
/// offered and not blamed.
fn unread_meaning(p: &Phrase, reason: &str) -> String {
    let unsaid = p.unsaid_slots();
    if unsaid.is_empty() {
        return format!("its meaning does not read: {reason}");
    }
    format!(
        "its meaning does not read: {reason}. Nothing says what {}; a `where` part may say it, a point, a number, a set or a function",
        slots_are(&unsaid)
    )
}

/// Slots as a message names them before saying what they are: `M is`, `M, A
/// and B are`.
fn slots_are(slots: &[&str]) -> String {
    match slots {
        [] => String::new(),
        [one] => format!("{one} is"),
        [rest @ .., last] => format!("{} and {last} are", rest.join(", ")),
    }
}

/// The `for` conditions of a phrase naming a value, each read as a tree.
struct ConditionsRead {
    /// The set each membership condition puts its slot in, by slot.
    sets: IndexMap<String, Node>,
    /// What is wrong with any, a message for each.
    wrong: Vec<String>,
}

/// Read each `for` condition of `p` that is a formula, which puts the slot
/// its place gives it in a set, `n ∈ ℕ₀`, or inside one, `X ⊆ A`.
fn conditions_read(
    p: &Phrase,
    d: &DefineLine,
    g: &Grammar,
    sorts: &Sorts,
) -> ConditionsRead {
    let mut out = ConditionsRead {
        sets: IndexMap::new(),
        wrong: Vec::new(),
    };
    for c in &p.conditions {
        let read = Written::new(&c.said, &d.path, d.line)
            .formula()
            .and_then(|s| s.read(g, sorts));
        let node = match read {
            Ok(node) => node,
            Err(problem) => {
                out.wrong.push(problem.message);
                continue;
            }
        };
        let puts = node.spelling() == IN || node.spelling() == SUBSET_OF;
        match node.children() {
            [member, set] if puts && member.is_name() && member.text().as_str() == c.slot => {
                if node.spelling() == IN {
                    out.sets.insert(c.slot.clone(), set.clone());
                }
            }
            _ => out.wrong.push(format!(
                "{} in its `for` part does not put {slot} in a set or inside one, as its place there asks: `{slot} ∈ <set>` or `{slot} ⊆ <set>`",
                repr(&c.said),
                slot = c.slot
            )),
        }
    }
    out
}

/// Where a symbol's index stands in a head or a call, read from its tree:
/// at a numeral, or at the index plus a numeral, 0 where it is the index
/// alone.
#[derive(Clone, Copy)]
enum IndexAt {
    Numeral(u32),
    Plus(u32),
}

/// The index tree `node` read as where it stands, `index` the letter of
/// the recursion's index; None where it is neither form.
fn index_at(node: &Node, index: &str) -> Option<IndexAt> {
    let numeral = |n: &Node| {
        (n.notation() == NUMERAL)
            .then(|| n.text().as_str().parse::<u32>().ok())
            .flatten()
    };
    if let Some(c) = numeral(node) {
        return Some(IndexAt::Numeral(c));
    }
    if node.is_name() && node.text().as_str() == index {
        return Some(IndexAt::Plus(0));
    }
    match node.children() {
        [letter, by]
            if node.spelling() == PLUS
                && letter.is_name()
                && letter.text().as_str() == index =>
        {
            numeral(by).map(IndexAt::Plus)
        }
        _ => None,
    }
}

/// What is wrong with the rules of a symbol given by recursion, read from
/// `trees` (`symbol_rules`). Nothing for any other phrase.
fn recursion_wrong(
    p: &Phrase,
    trees: &[Node],
    conditions: &ConditionsRead,
) -> Vec<String> {
    match symbol_rules(p, trees, conditions) {
        SymbolRules::Wrong(wrong) => wrong,
        SymbolRules::Read(_) | SymbolRules::NoSymbol => Vec::new(),
    }
}

/// The rules of a phrase define read as a symbol given by recursion.
enum SymbolRules {
    /// The phrase gives no symbol by recursion.
    NoSymbol,
    /// What is wrong with its rules, a message for each.
    Wrong(Vec<String>),
    Read(SymbolRead),
}

/// A symbol's rules read as a recursion on its index (`symbol_rules`).
struct SymbolRead {
    recursion: Recursion,
    /// Each rule's value, in the order written.
    values: Vec<Node>,
    /// Each rule's calls of the symbol, and where each is below its head.
    calls: Vec<Vec<CallBelow>>,
}

/// The rules of a symbol given by recursion read from `trees`, one `head =
/// value` to each rule, as a recursion on its index alone: each head gives
/// the value at a numeral or at the index plus a numeral; the index runs
/// over ℕ₀ or ℕ; the rules give one value at each index
/// (`define::covered_once`); and each call of the symbol in a value is
/// below its head. Or what is wrong with them.
fn symbol_rules(
    p: &Phrase,
    trees: &[Node],
    conditions: &ConditionsRead,
) -> SymbolRules {
    let Some(Piece::Marked {
        index: Some(index), ..
    }) = p.pieces.first()
    else {
        return SymbolRules::NoSymbol;
    };
    if p.rules.is_empty() || trees.len() != p.rules.len() {
        return SymbolRules::NoSymbol;
    }
    let domain = match conditions.sets.get(index).map(Node::spelling) {
        Some(s) if s == NATURALS0 => "ℕ₀",
        Some(s) if s == NATURALS => "ℕ",
        _ => {
            return SymbolRules::Wrong(vec![format!(
                "its index {index} runs over ℕ₀ or ℕ, which its `for` part says"
            )])
        }
    };
    let least = u32::from(domain == "ℕ");
    let mut wrong = Vec::new();
    let mut heads = Vec::new();
    let mut values = Vec::new();
    let mut calls_below = Vec::new();
    for (rule, tree) in p.rules.iter().zip(trees) {
        let [head, value] = tree.children() else {
            wrong.push(format!(
                "{} reads as no equation of the symbol with its value",
                rule.head
            ));
            continue;
        };
        let at = match head.children().get(1).and_then(|i| index_at(i, index)) {
            Some(IndexAt::Numeral(c)) => HeadArgument::Numeral(c),
            Some(IndexAt::Plus(by)) if by >= 1 => HeadArgument::Step {
                letter: index.clone(),
                by,
            },
            _ => {
                wrong.push(format!(
                    "{} gives no value at a numeral or at {index} plus a numeral",
                    rule.head
                ));
                continue;
            }
        };
        let calls = value
            .walk()
            .into_iter()
            .filter(|n| n.spelling() == head.spelling());
        let mut below_head = Vec::new();
        for call in calls {
            let argument = call.children().get(1);
            let below = match (&at, argument.and_then(|i| index_at(i, index))) {
                (HeadArgument::Numeral(h), Some(IndexAt::Numeral(c))) => c < *h,
                (HeadArgument::Step { by, .. }, Some(IndexAt::Numeral(c))) => {
                    c < least + by
                }
                (HeadArgument::Step { by, .. }, Some(IndexAt::Plus(j))) => j < *by,
                _ => false,
            };
            match (below, argument) {
                (true, Some(argument)) => below_head.push(CallBelow {
                    call: call.clone(),
                    at: 0,
                    head: at.clone(),
                    argument: argument.clone(),
                }),
                _ => wrong.push(format!(
                    "{} calls the symbol at an index not below its head's",
                    rule.head
                )),
            }
        }
        calls_below.push(below_head);
        heads.push(at);
        values.push(value.clone());
    }
    if !wrong.is_empty() {
        return SymbolRules::Wrong(wrong);
    }
    let symbol = p.written();
    let recursion = Recursion {
        names: vec![symbol.clone()],
        arguments: vec![RecursionArgument {
            letter: index.clone(),
            domain: domain.to_string(),
            role: ArgumentRole::Index,
        }],
        rules: p
            .rules
            .iter()
            .zip(heads)
            .map(|(r, at)| RecursionRule {
                name: symbol.clone(),
                head: vec![at],
                rule: RuleText::Term(r.value.clone()),
            })
            .collect(),
    };
    match covered_once(&recursion, &symbol) {
        Some(wrong) => SymbolRules::Wrong(vec![wrong]),
        None => SymbolRules::Read(SymbolRead {
            recursion,
            values,
            calls: calls_below,
        }),
    }
}

/// Each symbol a define gives by recursion, by its notation's name
/// (`LibraryReading::symbol_recursions`), its rules read as
/// `check_phrases` reads them, from the one reading of each define
/// (`phrase_readings`). A define whose statements do not read or whose
/// rules are wrong is `check_phrases`'s to report, and is left out here.
pub fn symbol_recursions(
    records: &[Record],
    readings: &IndexMap<PhraseKey, PhraseReading>,
    env: crate::sorts::Env,
) -> IndexMap<String, SymbolRecursion> {
    let mut out = IndexMap::new();
    for scope in env.scopes {
        for d in &scope.phrases {
            let Some(read) = readings.get(&PhraseKey::of(d)) else {
                continue;
            };
            let p = &read.phrase;
            let Some(Piece::Marked {
                slot,
                index: Some(index),
                ..
            }) = p.pieces.first()
            else {
                continue;
            };
            if p.rules.is_empty() {
                continue;
            }
            let Some(trees) = read.all_read() else {
                continue;
            };
            let SymbolRules::Read(rules) = symbol_rules(p, &trees, &read.conditions)
            else {
                continue;
            };
            // The index's set is what `symbol_rules` read its domain from.
            let Some(index_set) = read.conditions.sets.get(index).cloned() else {
                continue;
            };
            let made = &records[read.record];
            out.insert(
                phrases::notation_name(d, p),
                SymbolRecursion {
                    item: format!("{}/{}", made.module(), made.name),
                    module: made.module().to_string(),
                    name: p.name.clone(),
                    label: d.label.clone(),
                    slot: slot.clone(),
                    recursion: rules.recursion,
                    index_set,
                    values: rules.values,
                    calls: rules.calls,
                },
            );
        }
    }
    out
}

pub fn check_definitions(
    report: &mut Report,
    theorems: &[Arc<Theorem>],
    scopes: &[FileScope],
    files_tokens: &[Vec<Arc<Vec<Token>>>],
) {
    for thms in by_file(theorems).values() {
        let scope_id = thms[0].scope;
        let scope = &scopes[scope_id];
        let mut named: IndexMap<String, usize> = IndexMap::new();
        for alias in scope.linked.keys() {
            let no = scope
                .imports
                .iter()
                .find(|i| &i.alias == alias)
                .unwrap()
                .line;
            named.insert(alias.clone(), no);
        }
        // Every label a file gives outside its theorems is one label, cited
        // from any theorem below it.
        let mut tagged: IndexMap<String, usize> = IndexMap::new();
        let labels = scope
            .imports
            .iter()
            .filter_map(|i| Some((i.label.clone()?, i.line)))
            .chain(scope.defines.iter().map(|d| (d.label.clone(), d.line)));
        for (lab, no) in labels {
            if let Some(at) = tagged.get(&lab) {
                report.say(
                    &scope.path,
                    no,
                    format!("label {lab} is already used at line {at}"),
                );
            }
            tagged.entry(lab).or_insert(no);
        }
        for d in &scope.defines {
            let Built(said) = define_parts(&d.text) else {
                continue;
            };
            for name in said.names() {
                if let Some(at) = named.get(&name) {
                    report.say(
                        &scope.path,
                        d.line,
                        format!("{name} is already defined at line {at}"),
                    );
                }
                named.entry(name).or_insert(d.line);
            }
            if scope.under.get(&d.label).is_none_or(|u| u.reads.is_none()) {
                report.say(
                    &scope.path,
                    d.line,
                    format!(
                        "define {} carries no `reads` line saying what the name means",
                        d.label
                    ),
                );
            }
        }
        let written = names_written(&files_tokens[scope_id]);
        for i in &scope.imports {
            if scope.linked.contains_key(&i.alias)
                && !written.contains(i.alias.as_str())
            {
                let message = if i.alias != i.name {
                    format!(
                        "imports definition {} as {} and never uses it",
                        i.name, i.alias
                    )
                } else {
                    format!("imports definition {} and never uses it", i.name)
                };
                report.say(&scope.path, i.line, message);
            }
        }
        // An imported define's label is what a line writing the define out
        // cites, so a label no line cites is given for nothing.
        let cited: IndexSet<String> = thms
            .iter()
            .flat_map(|t| &t.steps)
            .flat_map(|s| {
                let just = &s.just;
                just.refs
                    .iter()
                    .cloned()
                    .chain(just.defined.clone())
                    .chain(s.requires.iter().flat_map(|r| r.lines().to_vec()))
            })
            .chain(
                thms.iter()
                    .flat_map(|t| &t.defines)
                    .filter_map(|d| d.reason.as_ref())
                    .flat_map(|r| r.lines().to_vec()),
            )
            .chain(
                thms.iter()
                    .flat_map(|t| t.unstepped_requires())
                    .flat_map(|r| r.lines().to_vec()),
            )
            .collect();
        for i in &scope.imports {
            if let Some(label) = i.label.as_ref().filter(|l| !cited.contains(*l)) {
                report.say(
                    &scope.path,
                    i.line,
                    format!(
                        "import definition {}/{} gives the label {label}, which no line cites; a label is given only where a line writes the define out",
                        i.module, i.name
                    ),
                );
            }
        }
        for thm in thms {
            let shown = visible(scopes, scope_id, thm.line);
            let seen: IndexSet<&str> = shown.iter().map(|v| v.name.as_str()).collect();
            let mut labels: IndexSet<&str> = shown
                .iter()
                .filter(|v| v.scope == scope_id)
                .map(|v| v.define.label.as_str())
                .collect();
            labels.extend(scope.imports.iter().filter_map(|i| i.label.as_deref()));
            for d in &thm.defines {
                if let Built(said) = define_parts(&d.text) {
                    for name in said.names() {
                        if seen.contains(name.as_str()) {
                            report.say(
                                &thm.path,
                                d.line,
                                format!(
                                    "{name} is already defined outside theorem {}",
                                    thm.name
                                ),
                            );
                        }
                    }
                }
                if labels.contains(d.label.as_str()) {
                    report.say(
                        &thm.path,
                        d.line,
                        format!(
                            "label {} is already a define's outside theorem {}",
                            d.label, thm.name
                        ),
                    );
                }
            }
            for h in &thm.hypotheses {
                if let Some(lab) = &h.label {
                    if labels.contains(lab.as_str()) {
                        report.say(
                            &thm.path,
                            h.line,
                            format!(
                                "label {lab} is already a define's outside theorem {}",
                                thm.name
                            ),
                        );
                    }
                }
            }
        }
    }
}

/// A proof file imports each item it cites from another file, one to a
/// line, with the item's kind as the keyword, and cites each item it
/// imports.
///
/// Every name the file cites is distinct within it: its own theorems, and
/// each import under the name it gives. The imports have no cycle, because
/// the theorems a file imports are built before its own. A library records
/// file imports nothing and is no part of that order; a library proof file
/// imports as any proof file does and is part of it.
pub fn check_imports(
    report: &mut Report,
    theorems: &[Arc<Theorem>],
    scopes: &[FileScope],
    items: &IndexMap<String, Item>,
    library: &IndexSet<String>,
) {
    let files = by_file(theorems);
    let mut graph: IndexMap<&str, IndexMap<String, usize>> = IndexMap::new();
    for (module, thms) in &files {
        let path = &thms[0].path;
        let scope = &scopes[thms[0].scope];
        // Each name the file gives, and what gives it.
        let mut given: IndexMap<&str, String> = IndexMap::new();
        for thm in thms {
            given
                .entry(thm.name.as_str())
                .or_insert_with(|| format!("{} {} of this file", thm.called, thm.name));
        }
        for i in &scope.imports {
            given
                .entry(i.alias.as_str())
                .or_insert_with(|| format!("the import at line {}", i.line));
        }
        for f in &scope.functions {
            given
                .entry(f.name.as_str())
                .or_insert_with(|| format!("the import at line {}", f.line));
        }
        let mut imported: IndexSet<String> = IndexSet::new();
        let mut edges: IndexMap<String, usize> = IndexMap::new();
        for i in &scope.items {
            let (no, full_name) = (i.line, i.full());
            let keyword = &i.said;
            if !imported.insert(full_name.to_string()) {
                report.say(path, no, format!("{full_name} is imported twice"));
                continue;
            }
            if let Some(other) = given.get(i.alias.as_str()) {
                report.say(
                    path,
                    no,
                    format!(
                        "{} is already the name of {other}; import one of them under another name with `as`",
                        i.alias
                    ),
                );
            } else {
                given.insert(&i.alias, format!("the import at line {no}"));
            }
            // A library subject's records and proofs are one module, so a
            // library proof cites its subject's records as it cites its own
            // theorems.
            if i.module == *module {
                let what = match items.get(full_name.as_str()) {
                    Some(Item::Record(_)) => {
                        format!("an item of {module}, this file's subject")
                    }
                    _ => "a theorem of this file".to_string(),
                };
                report.say(
                    path,
                    no,
                    format!("{full_name} is {what}, which is cited with no import"),
                );
                continue;
            }
            if !library.contains(&i.module) && !files.contains_key(i.module.as_str()) {
                report.say(
                    path,
                    no,
                    format!("import {keyword} {full_name}: {} is no file", i.module),
                );
                continue;
            }
            match items.get(full_name.as_str()) {
                None => report.say(
                    path,
                    no,
                    format!(
                        "import {keyword} {full_name}: {} holds no item {}",
                        i.module, i.name
                    ),
                ),
                Some(item) if item.header() != i.said => report.say(
                    path,
                    no,
                    format!(
                        "import {keyword} {full_name}: {full_name} is {}; import it as `import {} {full_name}`",
                        item.described(),
                        item.header()
                    ),
                ),
                Some(_) => {}
            }
            if files.contains_key(i.module.as_str()) {
                edges.entry(i.module.clone()).or_insert(no);
            }
        }
        let cited: IndexSet<String> = thms
            .iter()
            .flat_map(|thm| cited_items(thm).into_iter().map(|(name, _)| name))
            .collect();
        for i in &scope.items {
            // A phrase's define is imported to write the phrase as much as to
            // cite it, which `check_phrase_imports` asks once the file is
            // lexed.
            let phrase = matches!(items.get(i.full().as_str()), Some(Item::Record(r)) if r.phrase.is_some());
            if !cited.contains(i.full().as_str()) && !phrase {
                report.say(
                    path,
                    i.line,
                    format!("imports {} and cites nothing by it", i.alias),
                );
            }
        }
        // A definition imported is a file read before this one, as a proof
        // file cited is, so it is an edge of the same graph.
        for i in &scope.imports {
            if files.contains_key(i.module.as_str()) && i.module != *module {
                edges.entry(i.module.clone()).or_insert(i.line);
            }
        }
        graph.insert(module, edges);
    }

    fn visit<'g>(
        module: &'g str,
        graph: &'g IndexMap<&str, IndexMap<String, usize>>,
        files: &IndexMap<&str, Vec<&Theorem>>,
        done: &mut IndexSet<&'g str>,
        trail: &mut Vec<&'g str>,
        report: &mut Report,
    ) {
        if done.contains(module) {
            return;
        }
        trail.push(module);
        if let Some(edges) = graph.get(module) {
            for (name, no) in edges {
                if let Some(at) = trail.iter().position(|m| *m == name) {
                    let mut cycle: Vec<&str> = trail[at..].to_vec();
                    cycle.push(name);
                    report.say(
                        &files[module][0].path,
                        *no,
                        format!("import {name} closes a cycle: {}", cycle.join(" → ")),
                    );
                } else {
                    visit(name, graph, files, done, trail, report);
                }
            }
        }
        trail.pop();
        done.insert(module);
    }

    let mut done: IndexSet<&str> = IndexSet::new();
    let mut trail: Vec<&str> = Vec::new();
    let mut modules: Vec<&str> = graph.keys().copied().collect();
    modules.sort();
    for module in modules {
        visit(module, &graph, &files, &mut done, &mut trail, report);
    }
}

/// A file imports nothing it forbids (`GRAMMAR.md`, "A forbid names one item
/// the file does not import"). Each forbid names an item, after the words
/// its record's header says before its name, and names it once. Only the
/// file's own imports are held to its forbids: an item it imports may rest
/// on one it forbids.
pub fn check_forbids(
    report: &mut Report,
    theorems: &[Arc<Theorem>],
    scopes: &[FileScope],
    items: &IndexMap<String, Item>,
) {
    for thms in by_file(theorems).values() {
        let path = &thms[0].path;
        let scope = &scopes[thms[0].scope];
        let mut forbidden: IndexMap<String, usize> = IndexMap::new();
        for f in &scope.forbids {
            let full = f.full();
            if let Some(first) = forbidden.get(&full) {
                report.say(
                    path,
                    f.line,
                    format!("{full} is forbidden twice, here and at line {first}"),
                );
                continue;
            }
            forbidden.insert(full.clone(), f.line);
            let header = match items.get(&full) {
                Some(item) => Some(item.header()),
                None => defined_in(scopes, &f.module, &f.name)
                    .then(|| RecordKind::Definition.to_string()),
            };
            match header {
                None => report.say(
                    path,
                    f.line,
                    format!("forbid {} {full}: {} holds no item {}", f.said, f.module, f.name),
                ),
                Some(header) if header != f.said => report.say(
                    path,
                    f.line,
                    format!(
                        "forbid {} {full}: {full} is {}; forbid it as `forbid {header} {full}`",
                        f.said,
                        described(&header)
                    ),
                ),
                Some(_) => {}
            }
        }
        // Every import, whatever its words and whatever name it gives the
        // item: an item and a library function by their item's path, and a
        // define of a proof file by its file's path and its name there.
        let imported = scope
            .items
            .iter()
            .map(|i| (i.full().to_string(), i.line))
            .chain(
                scope
                    .imports
                    .iter()
                    .map(|i| (format!("{}/{}", i.module, i.name), i.line)),
            )
            .chain(
                scope
                    .functions
                    .iter()
                    .map(|f| (format!("{}/{}", f.module, f.name), f.line)),
            );
        for (full, no) in imported {
            if let Some(at) = forbidden.get(&full) {
                report.say(
                    path,
                    no,
                    format!("imports {full}, which this file forbids at line {at}"),
                );
            }
        }
    }
}

/// Whether the proof file of `module` defines `name` outside its theorems.
fn defined_in(scopes: &[FileScope], module: &str, name: &str) -> bool {
    scopes
        .iter()
        .any(|s| s.module() == module && s.written(name).is_some())
}

/// No theorem cites itself, and no theorems cite one another round a
/// cycle: a proof that rests on its own claim proves nothing. Where the
/// theorems stand in their file does not matter.
///
/// Only citations within one file are followed. A cycle through several
/// files passes through an import of each, and `check_imports` reports the
/// cycle of those imports.
pub fn check_citation_cycles(
    report: &mut Report,
    theorems: &[Arc<Theorem>],
    records: &[Record],
) {
    let ours: IndexMap<String, &Theorem> =
        theorems.iter().map(|t| (t.qualified(), &**t)).collect();
    // A record proved by a Parley proof is reached through that proof, in
    // whichever build proves it so: a proof that cites the record rests on
    // the proof the record names.
    let mut proofs: IndexMap<String, Vec<&str>> = IndexMap::new();
    for r in records.iter().filter(|r| r.kind.is_item()) {
        let named = r.parley_proofs();
        if !named.is_empty() {
            proofs.insert(r.qualified(), named);
        }
    }
    let mut graph: IndexMap<&str, IndexMap<String, usize>> = IndexMap::new();
    for (name, thm) in &ours {
        let mut edges: IndexMap<String, usize> = IndexMap::new();
        for (cited, line) in cited_items(thm) {
            match proofs.get(&cited) {
                Some(named) => {
                    for proof in named.iter().filter(|p| ours.contains_key(**p)) {
                        edges.entry(proof.to_string()).or_insert(line);
                    }
                }
                None if ours.contains_key(&cited) => {
                    edges.entry(cited).or_insert(line);
                }
                None => {}
            }
        }
        graph.insert(name, edges);
    }
    let mut done: IndexSet<&str> = IndexSet::new();
    let mut trail: Vec<&str> = Vec::new();
    for name in graph.keys().copied() {
        cycles_from(name, &graph, &ours, &mut done, &mut trail, report);
    }
}

/// Each cycle of citations reachable from the theorem `name`, reported at
/// the citation that closes it.
fn cycles_from<'g>(
    name: &'g str,
    graph: &'g IndexMap<&str, IndexMap<String, usize>>,
    ours: &IndexMap<String, &Theorem>,
    done: &mut IndexSet<&'g str>,
    trail: &mut Vec<&'g str>,
    report: &mut Report,
) {
    if done.contains(name) {
        return;
    }
    trail.push(name);
    for (cited, line) in &graph[name] {
        let thm = ours[name];
        if cited == name {
            report.say(
                &thm.path,
                *line,
                format!("{} {} cites itself", thm.called, thm.name),
            );
        } else if let Some(at) = trail.iter().position(|t| t == cited) {
            let mut cycle: Vec<&str> =
                trail[at..].iter().map(|t| ours[*t].name.as_str()).collect();
            cycle.push(ours[cited.as_str()].name.as_str());
            report.say(
                &thm.path,
                *line,
                format!(
                    "{} {} cites {}, which closes a cycle of citations: {}",
                    thm.called,
                    thm.name,
                    ours[cited.as_str()].name,
                    cycle.join(" → ")
                ),
            );
        } else {
            cycles_from(cited, graph, ours, done, trail, report);
        }
    }
    trail.pop();
    done.insert(name);
}

/// The names a theorem introduces itself: its `let` lines, a block's, and
/// what its `obtain` steps obtain. Not every name it gives a sort: `c = 5`
/// gives c one, and introduces nothing.
pub fn introduced(thm: &Theorem, known: &Known) -> BTreeSet<String> {
    let mut out = hypotheses_introduce(thm, known);
    for s in &thm.steps {
        for o in &s.openers {
            if o.kind == Intro::Let {
                out.extend(Introduction::read(o.body(&thm.path)).names());
            }
        }
        if s.just.head.is(Method::Obtain) {
            out.extend(s.just.obtained.iter().cloned());
        }
    }
    out
}

/// The letters a line of `step` may write free: the theorem's hypotheses,
/// the defines above it, the library functions in scope, the `let` lines of
/// the blocks around it (of its own part only, as `labels_in_scope` reads
/// labels), and what the steps it may cite obtained, its own included.
pub fn letters_in_scope(
    thm: &Theorem,
    shape: &CheckedTheorem,
    step: &Step,
    known: &Known,
) -> BTreeSet<String> {
    let mut out = letters_introduced(thm, shape, step, known);
    out.extend(
        visible(known.env.scopes, thm.scope, thm.line)
            .into_iter()
            .map(|v| v.name.clone()),
    );
    out.extend(known.sorts.imported.iter().map(Symbol::to_string));
    for (i, d) in thm.defines.iter().enumerate() {
        if shape.define_in_scope(thm, i, step) {
            if let Built(said) = define_parts(&d.text) {
                out.extend(said.names());
            }
        }
    }
    out
}

/// The letters a theorem's hypotheses introduce: each `let`'s names
/// (`Introduction::names`), of a graph given in full the vertices and
/// edges it lists among them, and the name an `assume` line says is in a
/// number system or a group's set, `n ∈ ℕ`, or is a subgroup, `H is a
/// subgroup of G`. A set listed anywhere else names things introduced
/// elsewhere: `let x ∈ {a, b}` introduces x alone.
pub fn hypotheses_introduce(thm: &Theorem, known: &Known) -> BTreeSet<String> {
    let of = |h| hypothesis_introduces(thm, h, known);
    thm.hypotheses.iter().flat_map(of).collect()
}

/// The letters one hypothesis introduces (`hypotheses_introduce`).
fn hypothesis_introduces(thm: &Theorem, h: &Hypothesis, known: &Known) -> Vec<String> {
    let body = h.body(&thm.path);
    if h.kind == Intro::Let {
        return Introduction::read(body).names();
    }
    body.sentences()
        .iter()
        // One that does not read is `check_formulas`'s to report.
        .filter_map(|sentence| known.parse(sentence).ok())
        .filter_map(|said| assumed_name(&said, &known.sorts))
        .collect()
}

/// The name an assumption introduces in so many words: one it says is in
/// a number system or a group's set, or is a subgroup; None for any other
/// assumption.
fn assumed_name(said: &Node, sorts: &Sorts) -> Option<String> {
    let [name, of] = said.children() else {
        return None;
    };
    let group_set = sorts
        .get(of.text().as_str())
        .is_some_and(|s| s.is("group-set"));
    let in_a_group = of.is_name() && group_set;
    let introduces = match said.notation() {
        SUBGROUP => true,
        MEMBERSHIP => of.notation() == NUMBER_SYSTEMS || in_a_group,
        _ => false,
    };
    (introduces && name.is_name()).then(|| name.text().to_string())
}

/// A `let` or an `obtain` introduces a letter not in use where it stands.
///
/// Two things of one name are one thing to every check that reads a line by
/// its letters, so what is said of the second would be said of the first:
/// n > 3 of an obtained n would hold of the n a `let` line lets be any
/// number. A letter is free again where the block that introduced it has
/// closed, and in another part of the same block. A naming line's name is
/// `formulas::check_define_names`'s, and an induction's letter is
/// `check_induction`'s.
pub fn check_letters_new(report: &mut Report, thm: &Theorem, known: &Known) {
    let mut say = |line: usize, how: &str, letter: &str| {
        report.say(
            &thm.path,
            line,
            format!(
                "{how} {letter}, and {letter} is a letter already introduced here; a letter names one thing"
            ),
        );
    };
    let mut used: BTreeSet<String> = BTreeSet::new();
    for h in &thm.hypotheses {
        for letter in hypothesis_introduces(thm, h, known) {
            if used.contains(&letter) && h.kind == Intro::Let {
                say(h.line, "the `let` line introduces", &letter);
            }
            used.insert(letter);
        }
    }
    let shape = CheckedTheorem::of(thm);
    for step in &thm.steps {
        let obtained = obtained_by(step);
        let lets = || step.openers.iter().filter(|o| o.kind == Intro::Let);
        if obtained.is_empty() && lets().next().is_none() {
            continue;
        }
        let before = letters_before(thm, &shape, step, known);
        let mut own: BTreeSet<&String> = BTreeSet::new();
        for letter in obtained {
            if before.contains(letter) || !own.insert(letter) {
                say(step.line, &format!("{} obtains", step.called()), letter);
            }
        }
        // Each part of a block has the letters of its own lines.
        let mut opened: BTreeSet<(Option<usize>, String)> = BTreeSet::new();
        for o in lets() {
            for letter in Introduction::read(o.body(&thm.path)).names() {
                if before.contains(&letter) || !opened.insert((o.part, letter.clone()))
                {
                    say(o.line, "the `let` line introduces", &letter);
                }
            }
        }
    }
}

/// A step said of every member, "for all x ∈ S, …", cites no line that
/// speaks of another x, one a `let` or an `obtain` introduces.
///
/// The step is read at a member, x, and what it cites as said of it: x = 1 of
/// `assume x = 1` would hold of every x in S. What the introducing lines say
/// of the other x is not seen from the step at all (`InScope::says`). A
/// requires line speaks of the member, and is held to the same where it does.
pub fn check_member_letters(
    report: &mut Report,
    thm: &Theorem,
    known: &Known,
    library: &Library,
) {
    for step in &thm.steps {
        let Some(letter) = known.member_letter(step) else {
            continue;
        };
        let mut say = |line: usize, cited: &[String]| {
            let of_another =
                cited.iter().find(|r| known.line_speaks_of(r, letter, step));
            if let Some(r) = of_another {
                let called = step.called();
                report.say(
                    &thm.path,
                    line,
                    format!(
                        "{called} says something for all {letter}, and cites {r}, which speaks of another {letter}; a letter names one thing"
                    ),
                );
            }
        };
        if known.said_of_member(step, library) {
            say(step.just.line, &step.just.refs);
        }
        for req in &step.requires {
            let of_member = known
                .said_written(&req.fact)
                .iter()
                .any(|fact| known.speaks_of(fact, letter));
            if of_member {
                say(req.line, req.refs());
            }
        }
    }
}

/// The letters the page introduces that are in scope at `step`: the
/// theorem's hypotheses, the `let` lines of the blocks around it (of its own
/// part only), and what the steps it may cite obtained, its own included.
/// What a define or the library names is not among them.
pub fn letters_introduced(
    thm: &Theorem,
    shape: &CheckedTheorem,
    step: &Step,
    known: &Known,
) -> BTreeSet<String> {
    let mut out = letters_before(thm, shape, step, known);
    out.extend(obtained_by(step).iter().cloned());
    out
}

/// The letters a step obtains; none of a step that is no `obtain`.
fn obtained_by(step: &Step) -> &[String] {
    match step.just.head.is(Method::Obtain) {
        true => &step.just.obtained,
        false => &[],
    }
}

/// `letters_introduced`, without what the step itself obtains.
fn letters_before(
    thm: &Theorem,
    shape: &CheckedTheorem,
    step: &Step,
    known: &Known,
) -> BTreeSet<String> {
    let mut out = hypotheses_introduce(thm, known);
    for other in &thm.steps {
        let k = other.number.depth();
        let encloses =
            other.number == step.number.prefix(k) && other.number != step.number;
        if encloses {
            let child = on_the_way(thm, step, &step.number.prefix(k + 1));
            for o in &other.openers {
                let own_part =
                    o.part.is_none() || child.is_some_and(|c| c.part == o.part);
                if o.kind == Intro::Let && own_part {
                    out.extend(Introduction::read(o.body(&thm.path)).names());
                }
            }
        }
        if other.number != step.number
            && out_of_reach(thm, shape, &other.number, step).is_none()
        {
            out.extend(obtained_by(other).iter().cloned());
        }
    }
    out
}

/// (name, line) for each name the tokens write that the theorem's file
/// defines outside its theorems only below it, and that the theorem does not
/// introduce itself: `own`, and what the text binds.
pub fn defined_below(
    thm: &Theorem,
    tokens: &[Arc<Vec<Token>>],
    own: &BTreeSet<String>,
    scopes: &[FileScope],
) -> Vec<(String, usize)> {
    let mut seen: BTreeSet<String> = visible(scopes, thm.scope, thm.line)
        .into_iter()
        .map(|v| v.name.clone())
        .collect();
    seen.extend(own.iter().cloned());
    seen.extend(bound_written(tokens));
    let written = names_written(tokens);
    let mut out = Vec::new();
    for d in &scopes[thm.scope].defines {
        let Built(said) = define_parts(&d.text) else {
            continue;
        };
        let Some(name) = said.name() else { continue };
        if d.line < thm.line || seen.contains(name) {
            continue;
        }
        if written.contains(name) {
            out.push((name.to_string(), d.line));
        }
    }
    out
}

/// A theorem uses only the definitions written above it.
///
/// Above its define a name names nothing: `c = 5` would be about a letter
/// nobody introduced, which parses and says nothing, and `U(0)` reads
/// several ways because nothing says U is a function. So a name the file
/// defines outside its theorems only further down, used in a theorem that
/// does not introduce it itself, is said once, at the theorem.
pub fn check_defined_below(report: &mut Report, thm: &Theorem, known: &Known) {
    let tokens = theorem_tokens(thm, known.env.g);
    let introduced = introduced(thm, known);
    for (name, at) in defined_below(thm, &tokens, &introduced, known.env.scopes) {
        report.say(
            &thm.path,
            thm.line,
            format!(
                "{name} is defined at line {at}, below theorem {}; a definition is used only below where it is written",
                thm.name
            ),
        );
    }
}
