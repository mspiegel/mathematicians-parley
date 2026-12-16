//! What dropping an identity element asks (`SYNTAX.md`, "An identity
//! element goes without saying"). Every formula a method reads is read with
//! its identity elements dropped on the way in, the claim and everything it
//! is compared against alike (`ClosureRead::bare`, `matching::bare`), and
//! so are a cited item's hypotheses at the citation's values and the lines
//! the citation names, which it meets them with. An `instantiate` or a
//! `restate` meets its claim with what it reads as well, and drops what
//! the meeting drops; and a membership any check asks reads its facts so
//! (`membership::BaredFacts`), and hands back each fact its derivation
//! took with an element dropped (`Known::used_bare`). A drop no reason
//! uses asks nothing. An identity law holds of a number, so what each
//! element dropped leaves is asked here, once, to be one: said once where
//! it is a numeral or a letter a `let` line puts in a number system, and
//! otherwise by a line the step names or a requires line, as any other
//! membership a method asks is (`methods::membership::shown`). The one
//! walk that asks it records each drop with how what it leaves is a number
//! (`CheckedTheorem::identities_dropped`).

use super::super::citations;
use super::super::record::{
    Cited, DroppedIn, IdentityDropped, Instantiated, ReadWithout, Restated,
};
use super::*;
use crate::citing::filled;
use crate::corpus::proof::reason_as_step;
use crate::formula::page::{row_drops, RowDrops};
use crate::matching::{self, Context, DroppedAt, Rewrite, Rewritten};
use crate::methods::membership::UsedBare;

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

/// The identity elements the theorem's reasons drop (`identities_read`).
#[derive(Default)]
pub struct IdentitiesRead {
    /// Each formula read with elements dropped, by the line its reason is
    /// on, with each drop whose leftover the reason shows is a number.
    pub dropped: IndexMap<usize, Vec<ReadWithout>>,
    /// The first leftover of each reason that nothing it rests on shows is
    /// a number.
    unshown: Vec<Unshown>,
}

/// A term an element dropped leaves that nothing a reason rests on shows
/// is a number, and the refusal said of it.
struct Unshown {
    /// The page line the refusal is said at.
    line: usize,
    said: String,
}

/// A formula a reason reads, and the elements it is read without.
struct Dropping {
    read: DroppedIn,
    formula: Node,
    drops: Vec<DroppedAt>,
}

impl Dropping {
    /// `formula` read with every identity element dropped.
    fn of(read: DroppedIn, formula: Node, known: &Known) -> Dropping {
        let drops = matching::bared(&formula, known.ctx).drops;
        Dropping {
            read,
            formula,
            drops,
        }
    }
}

/// Each step whose method, or whose requires line's, calculation link's or
/// row's reason, reads formulas with their identity elements dropped, and
/// each citing an item, asked that what each dropped element leaves is a
/// number (`identities_read`).
pub fn check_identities_numbered(
    report: &mut Report,
    thm: &Theorem,
    known: &Known,
    library: &Library,
) {
    for u in identities_read(thm, known, library).unshown {
        report.say(&thm.path, u.line, u.said);
    }
}

/// Each identity element the theorem's reasons drop, by the line the
/// reason is on: a step's own, read by its method or its citation, and
/// its rows'; and each requires line's and row reason's. What each leaves
/// is asked to be a number by what that reason rests on. Run after every
/// check of the theorem, as a membership a check asks hands back the facts
/// it took with an element dropped (`Known::used_bare`).
pub fn identities_read(
    thm: &Theorem,
    known: &Known,
    library: &Library,
) -> IdentitiesRead {
    let targets = &library.targets;
    let meetings = Meetings {
        instantiated: citations::instantiations(thm, library, known),
        restated: citations::restatements(thm, library, known),
    };
    let mut out = IdentitiesRead::default();
    for step in &thm.steps {
        let whole = ClosureClaim::step(step);
        let cited = match step.just.cited_item() {
            Some(_) => citations::cited(step, library, known),
            None => None,
        };
        let bare = reads_bare(step.just.head.method());
        let mut read = reason_read(&whole, bare, cited.as_ref(), known, targets);
        if bare {
            read.extend(requires_read(step, known));
        }
        read.extend(rows_read(thm, step, known));
        let met = MetAt {
            instantiated: step.just.line,
            restated: step.just.line,
            said: &step.claim,
        };
        read.extend(meetings.read(&met, known));
        add_handed_back(&mut read, step, known);
        out.ask(&whole, step.just.line, read, known, library);
        let carried = row_reasons(step, &thm.path);
        let reasons = step
            .requires
            .iter()
            .map(|req| ClosureClaim::requires(step, req))
            .chain(carried.iter().map(|req| ClosureClaim::row(step, req)));
        for at in reasons {
            let Some(req) = at.requires else {
                continue;
            };
            let Ok(by) = &req.by else {
                continue;
            };
            let cited = match req.cited_item() {
                Some(_) => citations::cited_requires(step, req, library, known),
                None => None,
            };
            let bare = reads_bare(by.head.method());
            let mut read = reason_read(&at, bare, cited.as_ref(), known, targets);
            let met = MetAt {
                instantiated: by.line,
                restated: req.line,
                said: &req.fact,
            };
            read.extend(meetings.read(&met, known));
            add_handed_back(&mut read, &reason_as_step(step, req, by), known);
            out.ask(&at, by.line, read, known, library);
        }
    }
    out
}

/// How each `instantiate` reason's instance meets its claim, and each
/// `restate` reason's claim the line stating it, by the line each is
/// recorded under (`citations::instantiations`, `citations::restatements`).
struct Meetings {
    instantiated: IndexMap<usize, Instantiated>,
    restated: IndexMap<usize, Restated>,
}

/// Where a reason's meetings are recorded, and what it claims: a step's
/// both by its justification's line; a requires line's instantiation by
/// its reason's line and its restatement by its own line.
struct MetAt<'a> {
    instantiated: usize,
    restated: usize,
    said: &'a Written,
}

impl Meetings {
    /// What the reason at `at` drops where its instance meets its claim, or
    /// its claim the line stating it: of the instance, the line read at its
    /// values (`DroppedIn::Instance`); of a stated line, the part of it the
    /// claim met (`DroppedIn::Cited`); and of the claim.
    fn read(&self, at: &MetAt, known: &Known) -> Vec<Dropping> {
        let ctx = known.ctx;
        let mut out = Vec::new();
        if let Some(inst) = self.instantiated.get(&at.instantiated) {
            let instance = DroppedIn::Instance {
                line: inst.at.line.clone(),
            };
            out.extend(met_drops(
                instance,
                &inst.met_trees.item,
                &inst.meeting.first,
                ctx,
            ));
            out.extend(met_drops(
                DroppedIn::Claim,
                &inst.met_trees.claim,
                &inst.meeting.second,
                ctx,
            ));
        }
        let stated = match self.restated.get(&at.restated) {
            Some(Restated::Stated {
                at: line,
                meeting: Some(meeting),
            }) => Some((line, meeting, true)),
            // The claim's side is the requires line under the claim's
            // binders, which no line of the page writes.
            Some(Restated::UnderClaim {
                at: line,
                meeting: Some(meeting),
                ..
            }) => Some((line, meeting, false)),
            _ => None,
        };
        if let Some((line, meeting, claim_side)) = stated {
            if let (true, Some(claim)) = (claim_side, known.whole_as_written(at.said)) {
                out.extend(met_drops(DroppedIn::Claim, &claim, &meeting.first, ctx));
            }
            let cited = DroppedIn::Cited {
                line: line.line.clone(),
            };
            out.extend(met_drops(cited, &line.written, &meeting.second, ctx));
        }
        out
    }
}

/// What a meeting drops from one of its trees (`met_by`): each fact read
/// with the elements dropped from it, the tree first.
fn met_drops(
    read: DroppedIn,
    tree: &Node,
    changes: &[Rewritten],
    ctx: &Context,
) -> Vec<Dropping> {
    met_by(tree, changes, ctx)
        .into_iter()
        .map(|used| Dropping {
            read: read.clone(),
            formula: used.fact,
            drops: used.drops,
        })
        .collect()
}

/// The identity elements `changes` drop from `tree` as they make them in
/// turn (`Rewritten::made_in`), each with what it leaves, as the facts
/// they are dropped from: `tree`, each placed in it as written where the
/// changes before it leave its place there (`Rewritten::place_before`);
/// and one a change before it moved no part to, a map read as its rule,
/// in the tree that change made. Empty where nothing is dropped.
pub(in crate::checker) fn met_by(
    tree: &Node,
    changes: &[Rewritten],
    ctx: &Context,
) -> Vec<UsedBare> {
    let mut trees = vec![tree.clone()];
    for change in changes {
        let Some(made) = trees.last().and_then(|t| change.made_in(t, ctx)) else {
            break;
        };
        trees.push(made);
    }
    let mut placed = Vec::new();
    let mut out = Vec::new();
    for (k, change) in changes.iter().enumerate().take(trees.len() - 1) {
        let Rewrite::Dropped(dropped) = &change.rewrite else {
            continue;
        };
        let Some(left) = matching::node_at(&trees[k], &change.at)
            .and_then(|here| here.children().get(1 - dropped.hole))
        else {
            continue;
        };
        let drop = |at: Vec<usize>| DroppedAt {
            at,
            dropped: dropped.clone(),
            left: matching::bare(left, ctx),
        };
        let carried = (0..k).rev().try_fold(change.at.clone(), |at, j| {
            changes[j].place_before(&trees[j], &at, ctx)
        });
        match carried {
            Some(at) => placed.push(drop(at)),
            None => out.push(UsedBare {
                fact: trees[k].clone(),
                drops: vec![drop(change.at.clone())],
            }),
        }
    }
    if !placed.is_empty() {
        out.insert(
            0,
            UsedBare {
                fact: tree.clone(),
                drops: placed,
            },
        );
    }
    out
}

/// The facts a membership asked by `reason` took with an element dropped
/// (`Known::bare_used`), each not already among `read`.
fn add_handed_back(read: &mut Vec<Dropping>, reason: &Step, known: &Known) {
    for used in known.bare_used(reason) {
        if read.iter().any(|d| d.formula.spelt_alike(&used.fact)) {
            continue;
        }
        read.push(Dropping {
            read: DroppedIn::Fact,
            formula: used.fact,
            drops: used.drops,
        });
    }
}

/// What a reason reads with its identity elements dropped: where `bare`,
/// as a method reading formulas so reads them, its claim; where `bare` or
/// it cites an item, which meets the item's hypotheses with them, the
/// lines it names and the requires lines above it (`ClosureClaim::read`);
/// and of an item it cites, each hypothesis of the group it takes at the
/// citation's values. A fact a membership reads elsewhere is asked of
/// where the membership hands it back (`add_handed_back`).
fn reason_read(
    at: &ClosureClaim,
    bare: bool,
    cited: Option<&Cited>,
    known: &Known,
    targets: &Targets,
) -> Vec<Dropping> {
    let mut out = Vec::new();
    if let (true, Some(read)) = (bare || cited.is_some(), at.read(known, targets, true))
    {
        if bare {
            out.push(Dropping::of(DroppedIn::Claim, read.claimed.clone(), known));
        }
        out.extend(lines_read(at, &read, known));
    }
    if let Some(cited) = cited {
        let binding = cited.binding_with_written();
        for (index, supplied) in cited.supplied.iter().enumerate() {
            let asked = filled(&supplied.want, &binding, known.ctx);
            out.push(Dropping::of(DroppedIn::Hypothesis { index }, asked, known));
        }
    }
    out
}

/// The lines a closure claim reads, each by the line it is of
/// (`ClosureRead::line_of`): a line it cites, or a requires line above.
fn lines_read(at: &ClosureClaim, read: &ClosureRead, known: &Known) -> Vec<Dropping> {
    read.lines
        .iter()
        .zip(&read.line_of)
        .filter_map(|(line, &of)| {
            let from = match at.refs.get(of) {
                Some(r) => DroppedIn::Cited { line: r.clone() },
                None => DroppedIn::Requires {
                    line: at.above.get(of - at.refs.len())?.line,
                },
            };
            Some(Dropping::of(from, line.clone(), known))
        })
        .collect()
}

/// The step's own requires lines, which a method reads among its facts
/// (`MembershipIn`).
fn requires_read(step: &Step, known: &Known) -> Vec<Dropping> {
    let defined = known.citing_step(step);
    step.requires
        .iter()
        .flat_map(|r| {
            r.fact
                .sentences()
                .into_iter()
                .filter_map(|s| known.read_valued(&s, &defined))
                .map(|said| {
                    Dropping::of(DroppedIn::Requires { line: r.line }, said, known)
                })
                .collect::<Vec<_>>()
        })
        .collect()
}

/// The rows and assumptions a step's method reads them from: an
/// `inequalities` step's rows, the two terms of a calculation link naming
/// `arithmetic`, and the assumptions of a `cases` step's cases; and of a
/// `substitute` step's rows, what each row drops where it parts from the
/// row above (`page::row_drops`).
fn rows_read(thm: &Theorem, step: &Step, known: &Known) -> Vec<Dropping> {
    let read = |w: &Written| known.whole_as_written(w);
    let mut out: Vec<Dropping> = Vec::new();
    if let Some(Ok(rows)) = rows(&step.just, &thm.path) {
        for row in &rows {
            if let Some(tree) = read(&row.formula) {
                out.push(Dropping::of(DroppedIn::Row { line: row.line }, tree, known));
            }
        }
    }
    if let Some(Ok(rows)) = substitute_rows(&step.just, &thm.path) {
        let trees: Vec<Option<Node>> = rows.iter().map(|r| read(&r.formula)).collect();
        let mut drops: Vec<Vec<DroppedAt>> = vec![Vec::new(); rows.len()];
        for i in 1..rows.len() {
            let (Some(above), Some(below)) = (&trees[i - 1], &trees[i]) else {
                continue;
            };
            let RowDrops {
                above: dropped_above,
                below: dropped_below,
            } = row_drops(above, below, known.env.g);
            add_unplaced(&mut drops[i - 1], dropped_above);
            add_unplaced(&mut drops[i], dropped_below);
        }
        for ((row, tree), drops) in rows.iter().zip(trees).zip(drops) {
            if let (Some(formula), false) = (tree, drops.is_empty()) {
                out.push(Dropping {
                    read: DroppedIn::Row { line: row.line },
                    formula,
                    drops,
                });
            }
        }
    }
    for link in chain_links(&step.just, &thm.path) {
        if link.line.cite == "arithmetic" {
            let line = link.line.line;
            for (term, from) in [(&link.from, true), (&link.line.term, false)] {
                if let Some(tree) = read(term) {
                    out.push(Dropping::of(DroppedIn::Link { line, from }, tree, known));
                }
            }
        }
    }
    if step.just.head.is(Method::Cases) {
        for o in &step.openers {
            if o.kind != Intro::Assume || o.part.is_none() {
                continue;
            }
            if let Some(tree) = read(&o.body(&thm.path)) {
                out.push(Dropping::of(DroppedIn::Case { line: o.line }, tree, known));
            }
        }
    }
    out
}

/// `drops` with each of `more` not placed where one of them is already.
fn add_unplaced(drops: &mut Vec<DroppedAt>, more: Vec<DroppedAt>) {
    for d in more {
        if !drops.iter().any(|k| k.at == d.at) {
            drops.push(d);
        }
    }
}

impl IdentitiesRead {
    /// Ask what each element `read` drops leaves to be a number by what
    /// `at` rests on, its lines and requires lines as the page writes them,
    /// and keep each shown under `line`, the line the reason is on. The
    /// first that is not is refused. The facts are read with no element
    /// dropped, since a drop read into them would show its own leftover:
    /// Σ + 0 read as Σ puts Σ beside what the line equates it with.
    fn ask(
        &mut self,
        at: &ClosureClaim,
        line: usize,
        read: Vec<Dropping>,
        known: &Known,
        library: &Library,
    ) {
        let targets = &library.targets;
        let read: Vec<Dropping> =
            read.into_iter().filter(|d| !d.drops.is_empty()).collect();
        if read.is_empty() {
            return;
        }
        let Some(claim) = at.read(known, targets, true) else {
            return;
        };
        let held = MembershipIn::of(at, &claim, known);
        let mut refused = false;
        for Dropping {
            read,
            formula,
            drops,
        } in read
        {
            // A letter the formula binds is the binder's, at every point it
            // ranges over, whatever the page lets under its name.
            let mut given = held.given(targets, known);
            let bound =
                methods_membership::bound_systems(&formula, known.ctx, &given.letters);
            given.letters.extend(bound);
            let mut asked: Vec<(Node, Option<methods_membership::Shown>)> = Vec::new();
            let mut shown_drops = Vec::new();
            for d in drops {
                let shown =
                    match asked.iter().find(|(left, _)| left.spelt_alike(&d.left)) {
                        Some((_, shown)) => shown.clone(),
                        None => {
                            let shown =
                                methods_membership::shown(&d.left, System::C, &given);
                            asked.push((d.left.clone(), shown.clone()));
                            shown
                        }
                    };
                let Some(shown) = shown else {
                    if !refused {
                        refused = true;
                        let said = format!(
                            "{} drops an identity element, and nothing says {} is a number; a requires line says it",
                            at.step.called(),
                            known.print(&d.left)
                        );
                        self.unshown.push(Unshown {
                            line: at.line,
                            said: at.said(said),
                        });
                    }
                    continue;
                };
                shown_drops.push(IdentityDropped {
                    at: d.at,
                    dropped: d.dropped,
                    left: d.left,
                    shown,
                });
            }
            if !shown_drops.is_empty() {
                self.dropped.entry(line).or_default().push(ReadWithout {
                    read,
                    formula,
                    drops: shown_drops,
                });
            }
        }
    }
}
