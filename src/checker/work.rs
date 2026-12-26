//! Whether each line a reason rests on does work (`DATABASE.md`, a named
//! thing doing no work is an error): the one place that asks it, of every
//! kind of reason.
//!
//! A line does work where, with it taken away, the checks find something
//! wrong with its step that they do not find with it there. The step is
//! checked as a theorem of that one step, under what the checker knows of
//! the whole theorem, once as written and once without each line, so that
//! what the one step's theorem lacks is found alike both times.
//!
//! No check asked of a step says so itself, so a step checked again without
//! a line is asked only whether it holds.

use super::*;

/// Asks every step's lines whether they do work: those its own `from`
/// names and its requires lines, those each requires line's reason names,
/// and those each row's or chain line's does, that one read as the step it
/// would be (`chain_reasons`). A step the checks find something wrong with
/// is asked nothing.
pub(super) fn check_work(
    report: &mut Report,
    c: &Checking<'_>,
    thm: &Theorem,
    k: &Known<'_>,
    clashes: &[infer::Clash],
) {
    let work = Work { c, thm, k, clashes };
    for (i, step) in thm.steps.iter().enumerate() {
        let end = thm.steps.get(i + 1).map_or(usize::MAX, |next| next.line);
        let reported = report
            .problems
            .iter()
            .any(|p| p.path == thm.path && (step.line..end).contains(&p.line.line));
        if reported {
            continue;
        }
        work.of_step(report, step);
    }
}

/// What the lines are asked with.
pub(super) struct Work<'s, 'c> {
    pub(super) c: &'s Checking<'c>,
    pub(super) thm: &'s Theorem,
    pub(super) k: &'s Known<'s>,
    pub(super) clashes: &'s [infer::Clash],
}

/// A line a reason rests on.
#[derive(Clone)]
enum Rests {
    /// A line its `from` names.
    Cited(String),
    /// A requires line, by the page line it is on.
    Requires(usize),
}

/// Which of a step's reasons a line is taken from.
#[derive(Clone, Copy)]
enum Of {
    /// The step's own.
    Step,
    /// That of its requires line on this page line.
    Requires(usize),
}

/// The lines of a reason that it does without.
struct Spare {
    /// Each line it does without, the others kept.
    each: Vec<Rests>,
    /// Whether it does not do without all of them at once: they say one
    /// thing twice, and one of them is enough.
    twice: bool,
}

impl Work<'_, '_> {
    /// Every line a reason of `step` rests on.
    pub(super) fn of_step(&self, report: &mut Report, step: &Step) {
        self.own(report, step);
        for req in &step.requires {
            self.of_requires(report, step, req);
        }
        for row in &chain_reasons(&step.just, &self.thm.path, self.k.rows_met()) {
            // A reason that does not cut is `check_citations`'s to report.
            let Ok(by) = &row.by else {
                continue;
            };
            let mut as_step = reason_as_step(step, row, by);
            as_step.requires = step.requires.clone();
            self.lines_alone(report, &as_step);
        }
    }

    /// The lines `step`'s own `from` names, and its requires lines.
    fn own(&self, report: &mut Report, step: &Step) {
        let mut rests = self.cited(step, &step.just);
        rests.extend(self.requires(step));
        let spare = self.spare(step, Of::Step, rests);
        self.say(
            report,
            step,
            &step.just,
            step.just.line,
            &step.called(),
            spare,
        );
    }

    /// `step`'s requires lines.
    pub(super) fn requires_alone(&self, report: &mut Report, step: &Step) {
        let spare = self.spare(step, Of::Step, self.requires(step));
        self.say(
            report,
            step,
            &step.just,
            step.just.line,
            &step.called(),
            spare,
        );
    }

    /// The lines `step`'s own `from` names.
    fn lines_alone(&self, report: &mut Report, step: &Step) {
        let spare = self.spare(step, Of::Step, self.cited(step, &step.just));
        self.say(
            report,
            step,
            &step.just,
            step.just.line,
            &step.called(),
            spare,
        );
    }

    /// The lines the reason of `step`'s requires line `req` names.
    pub(super) fn of_requires(&self, report: &mut Report, step: &Step, req: &Requires) {
        // A reason that does not cut is `check_citations`'s to report.
        let Ok(by) = &req.by else {
            return;
        };
        let as_step = reason_as_step(step, req, by);
        let spare = self.spare(step, Of::Requires(req.line), self.cited(&as_step, by));
        let called = format!("the requires line of {}", step.called());
        self.say(report, step, by, req.line, &called, spare);
    }

    /// The lines the reason of the let `d` names. `under` is the step below
    /// with that reason its last requires line (`Reason::under`). A let's
    /// reason answers to checks of its own besides a requires line's
    /// (`shown_without`).
    pub(super) fn of_let(&self, report: &mut Report, d: &DefineLine, under: &Step) {
        let Some(req) = under.requires.last() else {
            return;
        };
        let Ok(by) = &req.by else {
            return;
        };
        let as_step = reason_as_step(under, req, by);
        let mut spare =
            self.spare(under, Of::Requires(req.line), self.cited(&as_step, by));
        spare.each.retain(|r| match r {
            Rests::Cited(cited) => self.kind_shown_without(d, cited),
            Rests::Requires(_) => true,
        });
        let called = format!("the reason under let {}", d.label);
        self.say(report, under, by, req.line, &called, spare);
    }

    /// The lines `by`, the reason of `step`, names that are asked. A line
    /// saying a defined function is applied inside its domain is not
    /// (`citations::domains_asked`), nor one an `exhibit` shows the reader
    /// its value by (`citations::shows_value`).
    fn cited(&self, step: &Step, by: &Justification) -> Vec<Rests> {
        let in_domain = citations::domains_asked(self.thm, step, self.c.scopes, self.k);
        let named: IndexSet<&String> = by.from.iter().collect();
        named
            .into_iter()
            .filter(|r| !citations::says_domain(step, r, &in_domain, self.k))
            .filter(|r| {
                !by.head.is(Method::Exhibit)
                    || !citations::shows_value(step, r, self.c.library, self.k)
            })
            .map(|r| Rests::Cited(r.clone()))
            .collect()
    }

    /// The requires lines of `step` that are asked: not one saying a defined
    /// function is applied inside its domain.
    fn requires(&self, step: &Step) -> Vec<Rests> {
        if step.requires.is_empty() {
            return Vec::new();
        }
        let in_domain = citations::domains_asked(self.thm, step, self.c.scopes, self.k);
        step.requires
            .iter()
            .filter(|req| {
                !self
                    .k
                    .whole_as_written(&req.fact)
                    .is_some_and(|n| in_domain.holds(&n, self.k))
            })
            .map(|req| Rests::Requires(req.line))
            .collect()
    }

    /// Which of `rests`, lines the reason `of` of `step` rests on, it does
    /// without.
    fn spare(&self, step: &Step, of: Of, rests: Vec<Rests>) -> Spare {
        // What is wrong with the step as written, by the checks its reason
        // answers to and by every check, read where a line is asked about.
        let (mut quick, mut whole) = (None, None);
        let mut holds = |taken: &[Rests]| -> bool {
            let Some(lighter) = without(step, of, taken) else {
                return false;
            };
            // Most lines do work, and the checks the reason answers to say
            // so without the rest.
            let quick = quick.get_or_insert_with(|| self.found_by_reason(step, of));
            if !self.found_by_reason(&lighter, of).within(quick) {
                return false;
            }
            let whole = whole.get_or_insert_with(|| self.found(step));
            self.found(&lighter).within(whole)
        };
        let mut each = rests;
        each.retain(|r| holds(slice::from_ref(r)));
        let twice = each.len() > 1 && !holds(&each);
        Spare { each, twice }
    }

    /// What every check finds of `step` alone.
    fn found(&self, step: &Step) -> Found {
        found_alone(self.c, self.thm, step, self.k, self.clashes)
    }

    /// What the checks the reason `of` of `step` answers to find of the step
    /// alone, each of them among those `found_alone` runs.
    fn found_by_reason(&self, step: &Step, of: Of) -> Found {
        let alone = Theorem {
            steps: vec![step.clone()],
            ..self.thm.clone()
        };
        let mut seen = Report::default();
        match of {
            Of::Step => {
                link_passes(&mut seen, self.c, &alone, self.k);
                method_passes(&mut seen, self.c, &alone, self.k);
            }
            Of::Requires(_) => requires_passes(&mut seen, self.c, &alone, self.k),
        }
        Found::of(&seen)
    }

    /// Whether the reason of the let `d` shows its name's kind without the
    /// line `cited`: by an item (`citations::check_kinds`), or by a method
    /// (`check_reasons_as_steps`).
    fn kind_shown_without(&self, d: &DefineLine, cited: &str) -> bool {
        let mut at = vec![d.line];
        let mut lighter = self.thm.clone();
        for other in lighter.defines.iter_mut().filter(|o| o.line == d.line) {
            let Some(reason) = &mut other.reason else {
                continue;
            };
            at.push(reason.line);
            if let Ok(by) = &mut reason.by {
                take(by, cited);
            }
        }
        lighter.steps.retain(|s| s.line > d.line);
        lighter.steps.truncate(1);
        let mut seen = Report::default();
        citations::check_kinds(&mut seen, &lighter, self.c.library, self.k);
        check_reasons_as_steps(&mut seen, self.c, &lighter, self.k);
        !seen
            .problems
            .iter()
            .any(|p| p.path == self.thm.path && at.contains(&p.line.line))
    }

    /// Says what `spare` found of the reason `by`, on the page line `line`,
    /// of the step or line `called`.
    fn say(
        &self,
        report: &mut Report,
        step: &Step,
        by: &Justification,
        line: usize,
        called: &str,
        spare: Spare,
    ) {
        let item = by.cited_item();
        let fact = |at: usize| {
            let req = step.requires.iter().find(|r| r.line == at);
            req.map_or("", |r| str::trim(r.fact.text()))
        };
        if spare.twice {
            let named: Vec<String> = spare
                .each
                .iter()
                .map(|r| match r {
                    Rests::Cited(r) => r.clone(),
                    Rests::Requires(at) => format!("the requires line {}", fact(*at)),
                })
                .collect();
            let what = match &item {
                Some(item) => format!("supplies one hypothesis of {item}"),
                None => "is given one fact".to_string(),
            };
            report.say(
                &self.thm.path,
                line,
                format!(
                    "{called} {what} twice, by {}; one of them is enough",
                    named.join(" and ")
                ),
            );
            return;
        }
        for r in &spare.each {
            let (at, said) = match r {
                Rests::Cited(r) => {
                    let spared = match &item {
                        Some(item) => {
                            format!("{called} cites {r}, and {item} asks for nothing it says")
                        }
                        None => format!("{called} cites {r} and uses nothing it says"),
                    };
                    (line, spared)
                }
                Rests::Requires(at) => {
                    let kind = step.kind_word();
                    let asks = match &item {
                        Some(item) => {
                            format!("neither {item} nor the {kind}'s other lines ask for it")
                        }
                        None => format!("the {kind} neither uses nor asks for it"),
                    };
                    let of = step.called();
                    let fact = fact(*at);
                    (
                        *at,
                        format!("the requires line of {of} says {fact}, and {asks}"),
                    )
                }
            };
            report.say(&self.thm.path, at, said);
        }
    }
}

/// `step` with the lines `taken` taken from its reason `of`; None where that
/// leaves a reason that is written only with a `from` naming no line
/// (`Justification::needs_from`). An `exhibit` is asked its one line all the
/// same: a line that says nothing of the value shows the reader none, and
/// another is owed in its place.
fn without(step: &Step, of: Of, taken: &[Rests]) -> Option<Step> {
    let mut lighter = step.clone();
    for r in taken {
        let cited = match r {
            Rests::Cited(cited) => cited,
            Rests::Requires(at) => {
                lighter.requires.retain(|req| req.line != *at);
                continue;
            }
        };
        let by = match of {
            Of::Step => Some(&mut lighter.just),
            Of::Requires(at) => lighter
                .requires
                .iter_mut()
                .find(|req| req.line == at)
                .and_then(|req| req.by.as_mut().ok()),
        };
        let Some(by) = by else {
            continue;
        };
        take(by, cited);
        let bare = by.from.is_empty() && !by.head.is(Method::Exhibit);
        if bare && by.needs_from() {
            return None;
        }
    }
    Some(lighter)
}

/// Takes the line `cited` from what `by` names.
fn take(by: &mut Justification, cited: &str) {
    by.from.retain(|x| x != cited);
    by.refs.retain(|x| x != cited);
}
