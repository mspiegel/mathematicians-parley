//! A `proof` step's requires lines that name lines its own block proves
//! (`Step::requires_within`, `SYNTAX.md`): a condition the step's claim
//! asks of every member, shown by what the block proves at its `let`.
//!
//! The block's `let` introduces an arbitrary member, so what a line of the
//! block proves of it holds of every member, as the `proof` method itself
//! takes it. Only a `proof` step proving a "for all" by its `let` may name
//! its block so: what an induction's step part or a "there is" proves
//! rests on more than an arbitrary member. A line the block proves under
//! its `assume` holds only where the "if" part does, so where the block
//! assumes, what such lines say is read in the claim's "then" part alone
//! (`formulas::partial`). A step's block never cites the step
//! (`structure::in_scope`), so no line rests on itself this way.

use super::*;
use crate::corpus::proof::StepNo;
use crate::corpus::StepPlace;

/// Each requires line naming a line of its own step's block: the step is
/// a `proof` step proving a "for all" by its `let`, the reason names lines
/// alone, each line it names of the block is one of the block's own steps,
/// not a line inside a block within it, and one of the lines it names says
/// the fact.
pub fn check_requires_within(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
) {
    for step in &thm.steps {
        if step.requires_within.is_empty() {
            continue;
        }
        let what = format!("a requires line of step {}", step.number);
        if !generalises(step, known) {
            for req in &step.requires_within {
                report.say(
                    &thm.path,
                    req.line,
                    format!(
                        "{what} names a line inside the step's own block, which only a `proof` step proving a \"for all\" by its `let` may do"
                    ),
                );
            }
            continue;
        }
        for req in &step.requires_within {
            if !req.is_lines() {
                report.say(
                    &thm.path,
                    req.line,
                    format!(
                        "{what} names a line inside the step's own block, and so says only `from` the lines that say it"
                    ),
                );
                continue;
            }
            for r in req.lines() {
                if let Some(deeper) = deeper_in_block(step, r) {
                    report.say(
                        &thm.path,
                        req.line,
                        format!(
                            "{what} cites line {r}, which is inside the block of step {deeper}, not one of the block's own steps"
                        ),
                    );
                }
            }
            let Some(fact) = known.whole_as_written(&req.fact) else {
                continue;
            };
            let fact = standard(&fact, &library.ctx);
            let said = req
                .lines()
                .iter()
                .flat_map(|r| line_says(thm, step, r, known))
                .any(|s| known.alike(&s, &fact));
            if !said {
                report.say(
                    &thm.path,
                    req.line,
                    format!(
                        "{what} says {}, which none of the lines it names says",
                        req.fact.text()
                    ),
                );
            }
        }
    }
}

/// Whether `step` proves a "for all" by its block's `let`: the `proof`
/// method, a claim whose sentence opens with "for all", and a block opening
/// with `let`.
fn generalises(step: &Step, known: &Known) -> bool {
    let for_all = step
        .claim
        .sentences()
        .first()
        .and_then(|s| known.read_as_written(s))
        .is_some_and(|claim| claim.notation() == FOR_ALL);
    step.just.head.is(Method::Proof)
        && for_all
        && step.openers.first().is_some_and(|o| o.kind == Intro::Let)
}

/// The step of `step`'s block whose own block holds the line `r`, where `r`
/// is that deep; None for a line outside the block or one of its own steps.
fn deeper_in_block(step: &Step, r: &str) -> Option<StepNo> {
    let cited = StepNo::parse(r)?;
    let place = StepPlace::Step(cited.clone());
    if !step.number.contains(&place) || cited.parent() == step.number {
        return None;
    }
    let depth = step.number.depth() + 1;
    Some(cited.prefix(depth))
}

/// What the line `r` says, in the standard order: one of `step`'s block's
/// own steps by its claim, any other line as `step`'s citation reads it.
fn line_says(thm: &Theorem, step: &Step, r: &str, known: &Known) -> Vec<Node> {
    let inside = StepNo::parse(r)
        .map(StepPlace::Step)
        .filter(|p| step.number.contains(p) && *p != step.number);
    let Some(place) = inside else {
        return known.lines_say(step, &[r]);
    };
    thm.steps
        .iter()
        .filter(|s| s.number == place)
        .flat_map(|s| {
            known.says(&super::super::library::Stated::Written(s.claim.clone()))
        })
        .map(|s| s.standard)
        .collect()
}
