//! What dropping an identity element asks (`SYNTAX.md`, "An identity
//! element goes without saying"). Every formula a method reads is read with
//! its identity elements dropped on the way in, the claim and everything it
//! is compared against alike (`ClosureRead::bare`, `matching::bare`). An
//! identity law holds of a number, so what each dropped element leaves is
//! asked here, once, to be one: said once where it is a numeral or a letter
//! a `let` line puts in a number system, and otherwise by a line the step
//! names or a requires line, as any other membership a method asks is
//! (`methods::membership::holds`).

use std::iter;

use super::*;
use crate::formula::page::row_drops;
use crate::matching;

/// Whether a method reads a claim and what it cites with their identity
/// elements dropped.
fn reads_bare(method: Option<Method>) -> bool {
    matches!(
        method,
        Some(
            Method::Algebra
                | Method::Inequalities
                | Method::Membership
                | Method::Inspection
        )
    )
}

/// Each step whose method, or whose requires line's, calculation link's or
/// row's reason, reads formulas with their identity elements dropped, asked
/// that what each dropped element leaves is a number.
pub fn check_identities_numbered(
    report: &mut Report,
    thm: &Theorem,
    known: &Known,
    targets: &Targets,
) {
    for step in &thm.steps {
        let whole = ClosureClaim::step(step);
        let mut left = Vec::new();
        if reads_bare(step.just.head.method()) {
            left.extend(claim_left(&whole, known, targets));
            left.extend(requires_left(step, known));
        }
        left.extend(rows_left(thm, step, known));
        ask(report, thm, &whole, &left, known, targets);
        let carried = row_reasons(step, &thm.path);
        let reasons = step
            .requires
            .iter()
            .map(|req| ClosureClaim::requires(step, req))
            .chain(carried.iter().map(|req| ClosureClaim::row(step, req)));
        for at in reasons {
            let method = at
                .requires
                .and_then(|r| r.by.as_ref().ok())
                .map(|j| j.head.method());
            if reads_bare(method.flatten()) {
                let left = claim_left(&at, known, targets);
                ask(report, thm, &at, &left, known, targets);
            }
        }
    }
}

/// What dropping identity elements leaves of a closure claim and the lines
/// it reads (`ClosureClaim::read`).
fn claim_left(at: &ClosureClaim, known: &Known, targets: &Targets) -> Vec<Node> {
    let Some(read) = at.read(known, targets, true) else {
        return Vec::new();
    };
    iter_left(iter::once(&read.claimed).chain(&read.lines), known)
}

/// What dropping identity elements leaves of the step's own requires lines,
/// which a method reads among its facts (`MembershipIn`).
fn requires_left(step: &Step, known: &Known) -> Vec<Node> {
    let defined = known.citing_step(step);
    let said: Vec<Node> = step
        .requires
        .iter()
        .flat_map(|r| r.fact.sentences())
        .filter_map(|s| known.read_valued(&s, &defined))
        .collect();
    iter_left(said.iter(), known)
}

/// What dropping identity elements leaves of the rows and assumptions a
/// step's method reads them from: an `inequalities` step's rows, the two
/// terms of a calculation link naming `arithmetic`, and the assumptions of
/// a `cases` step's cases; and of a `substitute` step's rows, what each row
/// drops where it parts from the row above (`page::row_drops`).
fn rows_left(thm: &Theorem, step: &Step, known: &Known) -> Vec<Node> {
    let read = |w: &Written| known.whole_as_written(w);
    let mut written: Vec<Node> = Vec::new();
    if let Some(Ok(rows)) = rows(&step.just, &thm.path) {
        written.extend(rows.iter().filter_map(|r| read(&r.formula)));
    }
    let mut dropped: Vec<Node> = Vec::new();
    if let Some(Ok(rows)) = substitute_rows(&step.just, &thm.path) {
        let trees: Vec<Node> = rows.iter().filter_map(|r| read(&r.formula)).collect();
        for pair in trees.windows(2) {
            dropped.extend(row_drops(&pair[0], &pair[1], known.env.g));
        }
    }
    for link in chain_links(&step.just, &thm.path) {
        if link.line.cite == "arithmetic" {
            written.extend(read(&link.from));
            written.extend(read(&link.line.term));
        }
    }
    if step.just.head.is(Method::Cases) {
        written.extend(
            step.openers
                .iter()
                .filter(|o| o.kind == Intro::Assume && o.part.is_some())
                .filter_map(|o| read(&o.body(&thm.path))),
        );
    }
    let mut out = iter_left(written.iter(), known);
    for left in dropped {
        if !out.iter().any(|o| o.spelt_alike(&left)) {
            out.push(left);
        }
    }
    out
}

/// What each identity element dropped from `nodes` leaves, each once.
fn iter_left<'n>(nodes: impl Iterator<Item = &'n Node>, known: &Known) -> Vec<Node> {
    let mut out: Vec<Node> = Vec::new();
    for left in nodes.flat_map(|n| matching::bared(n, known.ctx).left) {
        if !out.iter().any(|o| o.spelt_alike(&left)) {
            out.push(left);
        }
    }
    out
}

/// Report the first of `left` that what `at` rests on does not show is a
/// number.
fn ask(
    report: &mut Report,
    thm: &Theorem,
    at: &ClosureClaim,
    left: &[Node],
    known: &Known,
    targets: &Targets,
) {
    if left.is_empty() {
        return;
    }
    let Some(read) = at.read(known, targets, true) else {
        return;
    };
    let held = MembershipIn::of(at, &read.bare(known), known).bare(known);
    let given = held.given(targets, known);
    let Some(unsaid) = left
        .iter()
        .find(|l| !methods_membership::holds(l, System::C, &given))
    else {
        return;
    };
    let said = format!(
        "{} drops an identity element, and nothing says {} is a number; a requires line says it",
        at.step.called(),
        known.print(unsaid)
    );
    report.say(&thm.path, at.line, at.said(said));
}
