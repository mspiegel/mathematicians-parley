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
    Chain, Cited, DefineAt, DroppedIn, Exhibit, IdentityDropped, Instantiated, NotZero,
    ObtainedPart, ReadWithout, Restated, Substituted, Supplied, SuppliedBy, Unfolded,
};
use super::*;
use crate::citing::{self, filled, under_claim_binders};
use crate::corpus::proof::reason_as_step;
use crate::formula::page::{row_drops, RowDrops};
use crate::matching::{self, Context, DroppedAt, Rewrite, Rewritten};
use crate::methods::membership::UsedBare;
use crate::notations::{DIVIDED, MEMBERSHIP};
use std::iter;

/// Whether a method reads a claim and what it cites with their identity
/// elements dropped.
fn reads_bare(method: Option<Method>) -> bool {
    matches!(
        method,
        Some(
            Method::Algebra
                | Method::GroupAlgebra
                | Method::RingAlgebra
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
    /// The parts each leftover divides by, with why each is not zero, by
    /// the line its reason is on: what the said-once walk asks of a
    /// quotient's divisor where it shows the leftover a number, a letter
    /// its formula binds read in the set its binder gives it (`n` of `1/n`
    /// under "for all n ≥ N", n ranging over ℕ). They join the reason's
    /// `CheckedTheorem::cleared` (`cleared_with_drops`).
    pub divided: IndexMap<usize, Vec<NotZero>>,
    /// The first leftover of each reason that nothing it rests on shows is
    /// a number.
    unshown: Vec<Unshown>,
}

/// `cleared` with each divisor a drop's leftover writes
/// (`IdentitiesRead::divided`) not already among its reason's.
pub fn cleared_with_drops(
    cleared: &mut IndexMap<usize, Vec<NotZero>>,
    divided: IndexMap<usize, Vec<NotZero>>,
    known: &Known,
) {
    for (line, more) in divided {
        let parts = cleared.entry(line).or_default();
        relations::merge_divisors(parts, more, known);
        if parts.is_empty() {
            cleared.shift_remove(&line);
        }
    }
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
    /// Whether the reason met the formula as it is written, no element
    /// dropped (`met_as_written`): what a drop leaves is then recorded where
    /// it is shown a number, and owed by nothing where it is not.
    as_written: bool,
}

impl Dropping {
    /// `formula` read with every identity element dropped.
    fn of(read: DroppedIn, formula: Node, known: &Known) -> Dropping {
        let drops = matching::bared(&formula, known.ctx).drops;
        Dropping {
            read,
            formula,
            drops,
            as_written: false,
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
    let meetings = Meetings::of(thm, known, library);
    let mut out = IdentitiesRead::default();
    for step in &thm.steps {
        out.ask_step(thm, step, &meetings, known, library);
    }
    for h in &thm.hypotheses {
        let called = h.label.as_deref().unwrap_or("a hypothesis");
        out.ask_statement(thm, h.line, called, known, library);
    }
    let called = format!("the conclusion of {}", thm.name);
    out.ask_statement(thm, thm.conclusion_line, &called, known, library);
    out
}

/// Whether the walk refuses a drop `step` makes, read with the requires
/// lines it has (`identities_read`): a requires line the walk needs for
/// what a drop leaves does work where taking it away makes this true.
pub fn drops_unshown(
    thm: &Theorem,
    step: &Step,
    known: &Known,
    library: &Library,
) -> bool {
    let meetings = Meetings::of(thm, known, library);
    let mut out = IdentitiesRead::default();
    out.ask_step(thm, step, &meetings, known, library);
    !out.unshown.is_empty()
}

/// Whether the walk (`drops_unshown`) refuses `lighter`, `step` with a
/// line taken away, and not `step`: the line is needed for what a drop
/// leaves, and so does work.
pub fn walk_needs(
    thm: &Theorem,
    step: &Step,
    lighter: &Step,
    known: &Known,
    library: &Library,
) -> bool {
    drops_unshown(thm, lighter, known, library)
        && !drops_unshown(thm, step, known, library)
}

impl IdentitiesRead {
    /// Ask the drops `step` makes: its own reason's, read by its method or
    /// its citation, its rows', and each requires line's and row reason's.
    fn ask_step(
        &mut self,
        thm: &Theorem,
        step: &Step,
        meetings: &Meetings,
        known: &Known,
        library: &Library,
    ) {
        let targets = &library.targets;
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
        read.extend(chain_read(thm, step, known));
        read.extend(meetings.links_read(thm, step, known));
        read.extend(meetings.defines_read(thm, step, known));
        let met = MetAt {
            reason: step.just.line,
            restated: step.just.line,
            said: &step.claim,
            under: None,
        };
        read.extend(meetings.read(&met, known));
        // The sums the record says the page says once are read as every
        // check reads a membership, and hand back what they take so.
        super::super::library::sums_said_once(known, step);
        add_handed_back(&mut read, step, known);
        let (obtained, read): (Vec<Dropping>, Vec<Dropping>) = read
            .into_iter()
            .partition(|d| matches!(d.read, DroppedIn::Obtained { .. }));
        self.ask(&whole, step.just.line, read, known, library);
        self.ask_obtained(step, obtained, known, library);
        self.ask_ended(thm, step, known, library);
        let carried = row_reasons(step, &thm.path, known.rows_met());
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
            // A method reads a requires line at the member the step's claim
            // gives, the range it runs over among its facts (`MembershipIn`),
            // which the step's own reason may not read.
            if let (true, true, Some(member)) =
                (bare, step.openers.is_empty(), known.step_member(step))
            {
                read.push(Dropping::of(DroppedIn::Fact, member, known));
            }
            let met = MetAt {
                reason: by.line,
                restated: req.line,
                said: &req.fact,
                under: Some(&step.claim),
            };
            read.extend(meetings.read(&met, known));
            add_handed_back(&mut read, &reason_as_step(step, req, by), known);
            self.ask(&at, by.line, read, known, library);
        }
    }
}

/// Whether `step`, read as `restate` of the lines it cites with no
/// requires line, meets them by dropping an identity element whose
/// leftover nothing says once is a number, so that the walk would refuse
/// it (`identities_read`), or by reading a map at a value nothing it names
/// says is in the map's domain (`citations::map_domains_unsaid`). Such a
/// step is written with a method that takes a requires line.
pub fn restate_refused(step: &Step, known: &Known, library: &Library) -> bool {
    let mut as_restate = step.clone();
    as_restate.just.head = Head::Method(Method::Restate);
    as_restate.requires.clear();
    let Some(restated) = citations::restated_by(&as_restate, known, library) else {
        return false;
    };
    if !citations::map_domains_unsaid(&as_restate, known, library).is_empty() {
        return true;
    }
    let line = step.just.line;
    let meetings = Meetings {
        instantiated: IndexMap::new(),
        restated: IndexMap::from([(line, restated)]),
        substituted: IndexMap::new(),
        recursions: IndexMap::new(),
        exhibited: IndexMap::new(),
        obtained: IndexMap::new(),
        links: LinkPlaces::default(),
        define_links: IndexMap::new(),
        chains: IndexMap::new(),
    };
    let met = MetAt {
        reason: line,
        restated: line,
        said: &as_restate.claim,
        under: None,
    };
    let read = meetings.read(&met, known);
    let mut out = IdentitiesRead::default();
    out.ask(&ClosureClaim::step(&as_restate), line, read, known, library);
    !out.unshown.is_empty()
}

/// How each `instantiate` reason's instance meets its claim, each
/// `restate` reason's claim the line stating it, and what each `substitute`
/// reason makes its claim, by the line each is recorded under
/// (`citations::instantiations`, `citations::restatements`,
/// `citations::substitutions`).
struct Meetings {
    instantiated: IndexMap<usize, Instantiated>,
    restated: IndexMap<usize, Restated>,
    substituted: IndexMap<usize, Substituted>,
    /// Each step citing a define by recursion, the value its rule gives
    /// and how that meets the claim (`recursions_taken`).
    recursions: IndexMap<usize, RecursionTaken>,
    /// Each `exhibit`, for each sentence, the facts it asks of its values
    /// and how the lines showing them meet them
    /// (`citations::exhibit_values`).
    exhibited: IndexMap<usize, Vec<Option<Exhibit>>>,
    /// Each `obtain`, the parts it claims and how each meets the part of
    /// the "there is" it obtains (`citations::obtained_parts`).
    obtained: IndexMap<usize, Vec<ObtainedPart>>,
    /// Each calculation link citing a line, where it stands in that line
    /// and how the two met, by the link's line (`link_places`).
    links: LinkPlaces,
    /// How the sides of each equation a step or a link citing a define
    /// claims meet, by the step's reason line or the link's line
    /// (`define_link_meetings`).
    define_links: IndexMap<usize, Option<Meeting>>,
    /// Each `transitivity` step's chain, by the step's reason line
    /// (`relations::transitivity_links`), whose links citing a define say
    /// how their sides met (`ChainLink::define_met`).
    chains: IndexMap<usize, Chain>,
}

/// Where a reason's meetings are recorded, and what it claims: a step's
/// all by its justification's line; a requires line's or a calculation
/// link's instantiation and substitution by its reason's line, and its
/// restatement by its own line.
struct MetAt<'a> {
    reason: usize,
    restated: usize,
    said: &'a Written,
    /// Of a requires line, its step's claim, whose binders a line said of
    /// every member meets it under (`Restated::UnderClaim`).
    under: Option<&'a Written>,
}

impl Meetings {
    /// Every meeting of `thm`'s reasons, by the line each is recorded under.
    fn of(thm: &Theorem, known: &Known, library: &Library) -> Meetings {
        Meetings {
            instantiated: citations::instantiations(thm, library, known),
            restated: citations::restatements(thm, library, known),
            substituted: citations::substitutions(thm, library, known),
            recursions: recursions_taken(thm, library, known),
            exhibited: citations::exhibit_values(thm, library, known),
            obtained: citations::obtained_parts(thm, library, known).parts,
            links: link_places(thm, library, known),
            define_links: define_link_meetings(thm, known),
            chains: relations::transitivity_links(thm, known, library),
        }
    }

    /// What `step`'s calculation links citing a line drop where each met
    /// that line (`DroppedIn::LinkLine`): the link's equation, and the
    /// line's fact it was met with.
    fn links_read(&self, thm: &Theorem, step: &Step, known: &Known) -> Vec<Dropping> {
        let mut out = Vec::new();
        for link in chain_links(&step.just, &thm.path) {
            let line = link.line.line;
            let (Some(met), Some(at)) =
                (self.links.meetings.get(&line), self.links.places.get(&line))
            else {
                continue;
            };
            let Some(claim) = link.claim(known) else {
                continue;
            };
            for (tree, changes, cited) in [
                (&claim, &met.first, false),
                (&at.written, &met.second, true),
            ] {
                let read = DroppedIn::LinkLine { line, cited };
                out.extend(met_drops(read, tree, changes, known.ctx));
            }
        }
        out
    }

    /// What `step` drops where the sides of an equation citing a define
    /// meet, the define read out (`DroppedIn::DefineEquation`): the step's
    /// claim where its reason is a define, each calculation link citing
    /// one, and each link of its `transitivity` chain citing one, each side
    /// as written.
    fn defines_read(&self, thm: &Theorem, step: &Step, known: &Known) -> Vec<Dropping> {
        let mut equations: Vec<(usize, Node)> = Vec::new();
        if step.just.head == Head::Define {
            if let Some(claim) = known.whole_as_written(&step.claim) {
                equations.push((step.just.line, claim));
            }
        }
        for link in chain_links(&step.just, &thm.path) {
            if let Some(claim) = link.claim(known) {
                equations.push((link.line.line, claim));
            }
        }
        let mut out = Vec::new();
        for (line, claim) in &equations {
            let Some(Some(met)) = self.define_links.get(line) else {
                continue;
            };
            let at = DefineAt {
                line: *line,
                in_chain: None,
            };
            out.extend(define_equation_drops(at, claim, met, known));
        }
        // A `transitivity` chain's link citing a define, the equation it
        // makes between its neighbours (`ChainLink::define_met`).
        let links = self.chains.get(&step.just.line).map(|c| &c.links);
        for (index, link) in links.into_iter().flatten().enumerate() {
            let Some(met) = &link.define_met else {
                continue;
            };
            let at = DefineAt {
                line: step.just.line,
                in_chain: Some(index),
            };
            out.extend(define_equation_drops(at, &link.said, met, known));
        }
        out
    }

    /// What the reason at `at` drops where its instance meets its claim, or
    /// its claim the line stating it: of the instance, the line read at its
    /// values (`DroppedIn::Instance`); of a stated line, the part of it the
    /// claim met (`DroppedIn::Cited`); of what a substitution makes, as it
    /// met the claim (`DroppedIn::Put`); and of the claim.
    fn read(&self, at: &MetAt, known: &Known) -> Vec<Dropping> {
        let ctx = known.ctx;
        let mut out = Vec::new();
        if let Some(sub) = self.substituted.get(&at.reason) {
            out.extend(met_drops(
                DroppedIn::Put,
                &made_by(sub),
                &sub.meeting.first,
                ctx,
            ));
        }
        if let Some(taken) = self.recursions.get(&at.reason) {
            if let Some(meeting) = &taken.meeting {
                for (tree, changes, claim) in [
                    (&taken.value, &meeting.first, false),
                    (&taken.other, &meeting.second, true),
                ] {
                    let read = DroppedIn::RuleValue { claim };
                    out.extend(met_drops(read, tree, changes, ctx));
                }
            }
        }
        for exhibit in self
            .exhibited
            .get(&at.reason)
            .into_iter()
            .flatten()
            .flatten()
        {
            for (index, shown) in exhibit.shown.iter().enumerate() {
                // A fact no line shows, an equation whose sides are one once
                // its elements are dropped at the values, `P = 1·P`, is read
                // without every one.
                if let SuppliedBy::Identity(_) = shown.by {
                    let at_values = filled(&shown.want, &exhibit.values, ctx);
                    let read = DroppedIn::Exhibited { index, line: false };
                    out.push(Dropping::of(read, at_values, known));
                    continue;
                }
                let (Some(meeting), Some(trees)) = (&shown.meeting, &shown.met_trees)
                else {
                    continue;
                };
                for (tree, changes, line) in [
                    (&trees.item, &meeting.first, false),
                    (&trees.claim, &meeting.second, true),
                ] {
                    let read = DroppedIn::Exhibited { index, line };
                    out.extend(met_drops(read, tree, changes, ctx));
                }
            }
        }
        for (index, part) in self
            .obtained
            .get(&at.reason)
            .into_iter()
            .flatten()
            .enumerate()
        {
            for (tree, changes, owed) in [
                (&part.claimed, &part.meeting.first, false),
                (&part.owed_written, &part.meeting.second, true),
            ] {
                let read = DroppedIn::Obtained { index, owed };
                out.extend(met_drops(read, tree, changes, ctx));
            }
        }
        if let Some(inst) = self.instantiated.get(&at.reason) {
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
            for (index, c) in inst.conditions.iter().enumerate() {
                let read = |line| DroppedIn::Condition { index, line };
                out.extend(supplied_drops(
                    read,
                    &c.read,
                    &c.by,
                    c.meeting.as_ref(),
                    ctx,
                ));
            }
            for (index, g) in inst.guards.iter().enumerate() {
                let read = |line| DroppedIn::Guard { index, line };
                out.extend(supplied_drops(
                    read,
                    &g.read,
                    &g.by,
                    g.meeting.as_ref(),
                    ctx,
                ));
            }
        }
        let stated = match self.restated.get(&at.restated) {
            Some(Restated::Stated {
                at: line,
                meeting: Some(meeting),
            }) => Some((line, meeting, true)),
            Some(Restated::UnderClaim {
                at: line,
                meeting: Some(meeting),
                ..
            }) => Some((line, meeting, false)),
            _ => None,
        };
        if let Some((line, meeting, stands_alone)) = stated {
            let said = known.whole_as_written(at.said);
            // Under the claim's binders the requires line is read as the
            // step's claim wraps it (`citing::under_claim_binders`), the tree
            // its meeting is of.
            let under = at
                .under
                .and_then(|c| c.sentences().into_iter().next())
                .and_then(|s| known.read_as_written(&s));
            let claim_side = match (stands_alone, said, under) {
                (true, Some(said), _) => Some((DroppedIn::Claim, said)),
                (false, Some(said), Some(claim)) => Some((
                    DroppedIn::Requires { line: at.restated },
                    under_claim_binders(&claim, &said),
                )),
                _ => None,
            };
            if let Some((read, tree)) = claim_side {
                out.extend(met_drops(read, &tree, &meeting.first, ctx));
            }
            let cited = DroppedIn::Cited {
                line: line.line.clone(),
            };
            out.extend(met_drops(cited, &line.written, &meeting.second, ctx));
        }
        out
    }
}

/// What `met`, the meeting of `claim`'s sides with a define read out, drops
/// from each side as written (`DroppedIn::DefineEquation`).
fn define_equation_drops(
    at: DefineAt,
    claim: &Node,
    met: &Meeting,
    known: &Known,
) -> Vec<Dropping> {
    let Some(EquationSides { left, right }) = equation_sides(claim) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for (tree, changes, right) in
        [(left, &met.first, false), (right, &met.second, true)]
    {
        let read = DroppedIn::DefineEquation { at, right };
        out.extend(met_drops(read, tree, changes, known.ctx));
    }
    out
}

/// What a substitution makes: its equation's one side put into what it
/// starts from at the places it records, as `citations::put_found` made it
/// before meeting the claim.
fn made_by(sub: &Substituted) -> Node {
    let [left, right] = sub.equation.children() else {
        return sub.start.clone();
    };
    let now = match sub.put.turned {
        true => left,
        false => right,
    };
    matching::put_at_places(&sub.start, &sub.put.places, now)
}

/// What dropping identity elements let a line meet what an instantiation
/// asks, `asked`: from the asked fact, and from the line's as it writes it,
/// each named by `read`, given whether it is the line's. Empty where no
/// line writes what supplies it.
fn supplied_drops(
    read: impl Fn(bool) -> DroppedIn,
    asked: &Node,
    by: &SuppliedBy,
    meeting: Option<&Meeting>,
    ctx: &Context,
) -> Vec<Dropping> {
    let (Some(meeting), SuppliedBy::Line(at)) = (meeting, by) else {
        return Vec::new();
    };
    let mut out = met_drops(read(false), asked, &meeting.first, ctx);
    out.extend(met_drops(read(true), &at.written, &meeting.second, ctx));
    out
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
            as_written: false,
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
            placed_before(&changes[j], &trees[j], &at, ctx)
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

/// Where `place`, in the tree `change` made of `before`, stood in `before`
/// as written (`Rewritten::place_before`). None at or under a define read
/// out: its parts are the rule's, which `before` does not hold, so
/// `{1, …, m + 0}` of K(m, 0) read as its rule is placed in the tree the
/// read-out made.
fn placed_before(
    change: &Rewritten,
    before: &Node,
    place: &[usize],
    ctx: &Context,
) -> Option<Vec<usize>> {
    if matches!(change.rewrite, Rewrite::ReadOut(_)) && place.starts_with(&change.at) {
        return None;
    }
    change.place_before(before, place, ctx)
}

/// The facts a membership asked by `reason` took with an element dropped
/// (`Known::bare_used`), each not already among `read` as a line of the
/// page. A hypothesis of a cited item is no such line: a fact spelt as the
/// hypothesis it answers is still read without its element, as it is where
/// it is an equation written the other way round.
fn add_handed_back(read: &mut Vec<Dropping>, reason: &Step, known: &Known) {
    for used in known.bare_used(reason) {
        if read.iter().any(|d| {
            !matches!(d.read, DroppedIn::Hypothesis { .. })
                && d.formula.spelt_alike(&used.fact)
        }) {
            continue;
        }
        read.push(Dropping {
            read: DroppedIn::Fact,
            formula: used.fact,
            drops: used.drops,
            as_written: false,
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
        let mut lines = lines_read(at, &read, known);
        if let (false, Some(cited)) = (bare, cited) {
            for d in &mut lines {
                d.as_written = matches!(&d.read, DroppedIn::Cited { line } if line_met_as_written(cited, line));
            }
        }
        out.extend(lines);
    }
    if let Some(cited) = cited {
        let binding = cited.binding_with_written();
        for (index, supplied) in cited.supplied.iter().enumerate() {
            let asked = filled(&supplied.want, &binding, known.ctx);
            out.push(Dropping {
                as_written: met_as_written(supplied),
                ..Dropping::of(DroppedIn::Hypothesis { index }, asked, known)
            });
        }
        // Where each sentence the citation takes met the claim, what that
        // dropped from either: `C(0 − 0, 0)` met with `C(0, 0)`.
        for (index, (meeting, trees)) in
            cited.meetings.iter().zip(&cited.met_trees).enumerate()
        {
            let (Some(meeting), Some(trees)) = (meeting, trees) else {
                continue;
            };
            let concluded = DroppedIn::Concluded { index };
            out.extend(met_drops(concluded, &trees.item, &meeting.first, known.ctx));
            out.extend(met_drops(
                DroppedIn::Claim,
                &trees.claim,
                &meeting.second,
                known.ctx,
            ));
        }
        // What each reading asks first, where the line supplying it met it.
        for (index, firsts) in cited.firsts.iter().enumerate() {
            for (part, first) in firsts.iter().enumerate() {
                let (Some(meeting), Some(trees)) = (&first.meeting, &first.met_trees)
                else {
                    continue;
                };
                let asked = DroppedIn::Asked { index, part };
                out.extend(met_drops(asked, &trees.item, &meeting.first, known.ctx));
            }
        }
        // Each fact of a definition's right side read backwards that no
        // line shows, read without every element it drops.
        for (index, parts) in cited.unfolded.iter().enumerate() {
            let mut facts = Vec::new();
            unfolded_facts(parts.iter().flatten(), &mut facts);
            for (part, fact) in facts.into_iter().enumerate() {
                if let Some(fact) = fact {
                    let read = DroppedIn::Unfolded { index, part };
                    out.push(Dropping::of(read, fact.clone(), known));
                }
            }
        }
    }
    out
}

/// Whether one line the citation names says the hypothesis, and the two met
/// with no identity element dropped from either: "for all x ∈ ℝ, w(x) =
/// v(x) − 1·s(x)" cited of a theorem that assumes it so.
fn met_as_written(supplied: &Supplied) -> bool {
    matches!(supplied.by, SuppliedBy::Line(_) | SuppliedBy::SaidOnce(_))
        && supplied
            .meeting
            .as_ref()
            .is_some_and(|m| !m.drops_identity())
}

/// Whether all the citation takes from the line `line` names is hypotheses
/// it says as they are written (`met_as_written`).
fn line_met_as_written(cited: &Cited, line: &str) -> bool {
    let names = |by: &SuppliedBy| matches!(by, SuppliedBy::Line(at) if at.line == line);
    let mut says = cited.supplied.iter().filter(|s| names(&s.by)).peekable();
    says.peek().is_some()
        && says.all(met_as_written)
        && !cited.firsts.iter().flatten().any(|first| names(&first.by))
}

/// The facts of `parts` in order, each witness's membership then its
/// body's, each that no line shows (`SuppliedBy::Identity`) by its tree
/// and every other as None, so that a fact's place counts them all.
fn unfolded_facts<'u>(
    parts: impl Iterator<Item = &'u Unfolded>,
    out: &mut Vec<Option<&'u Node>>,
) {
    for part in parts {
        match part {
            Unfolded::Fact { fact, by, .. } => {
                out.push(matches!(by, SuppliedBy::Identity(_)).then_some(fact));
            }
            Unfolded::Witness { member, body, .. } => {
                unfolded_facts(iter::once(member.as_ref()), out);
                unfolded_facts(body.iter(), out);
            }
        }
    }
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
    if let Some(Ok(rows)) = substitute_rows(&step.just, &thm.path, known.rows_met()) {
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
                    as_written: false,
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

/// What `step` drops where it ends a block, a part of one or the proof
/// (`endings`): each part of its "and" and what that part owes, as the two
/// met (`ended_meetings`), by the part's place.
fn ended_read(thm: &Theorem, step: &Step, known: &Known) -> Vec<Dropping> {
    let mut out = Vec::new();
    for (part, ending) in endings(thm, step, known).iter().enumerate() {
        let Some(met) = known.alike_how(&ending.said, &ending.owed) else {
            continue;
        };
        for (tree, changes, owed) in [
            (&ending.said, &met.first, false),
            (&ending.owed, &met.second, true),
        ] {
            let read = DroppedIn::Ended { part, owed };
            out.extend(met_drops(read, tree, changes, known.ctx));
        }
    }
    out
}

/// What a `transitivity` step drops where its chain's ends meet its
/// claim's sides (`relations::chain_ends_met`), `n·1` of a chain from
/// `n·1 ≤ n·n` read as the claim's `n`, and where each link of it meets the
/// one before (`relations::faced`), `c/1` of `b ≤ c/1` read as the `c` of
/// `c ≤ d`.
fn chain_read(thm: &Theorem, step: &Step, known: &Known) -> Vec<Dropping> {
    if !step.just.head.is(Method::Transitivity) {
        return Vec::new();
    }
    let Ok(links) = relations::cited_links(thm, step, known, "transitivity") else {
        return Vec::new();
    };
    let Some(met) = relations::chain_ends_met(thm, step, &links, known) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for (end, last) in [(&met.first, false), (&met.last, true)] {
        for (tree, changes, claim) in [
            (&end.claim, &end.meeting.first, true),
            (&end.end, &end.meeting.second, false),
        ] {
            let read = DroppedIn::ChainEnd { last, claim };
            out.extend(met_drops(read, tree, changes, known.ctx));
        }
    }
    let Ok(chain) = relations::faced(thm, step, &links, known) else {
        return out;
    };
    for (i, met) in chain.windows(2).enumerate() {
        let (left, right) = (&met[0].right, &met[1].left);
        let Some(joint) = known.alike_how(left, right) else {
            continue;
        };
        for (tree, changes, before) in
            [(left, &joint.first, true), (right, &joint.second, false)]
        {
            let link = i + 1;
            let read = DroppedIn::ChainJoint { link, before };
            out.extend(met_drops(read, tree, changes, known.ctx));
        }
    }
    out
}

/// The number system each letter an `obtain` step obtains is put in by a
/// membership sentence of its claim: ℤ for q of `q ∈ ℤ. q·N = A.`
fn obtained_systems(step: &Step, known: &Known) -> citing::Introduced {
    let mut letters = super::super::library::introduced(known, step);
    let mut out = citing::Introduced::new();
    for sentence in step.claim.sentences() {
        let Some(said) = known.read_as_written(&sentence) else {
            continue;
        };
        let [member, set] = said.children() else {
            continue;
        };
        if said.notation() != MEMBERSHIP || !member.is_name() {
            continue;
        }
        let name = member.text().to_string();
        if !step.just.obtained.contains(&name) {
            continue;
        }
        if let Some(system) = citing::set_system(set, &letters) {
            letters.insert(name.clone(), system);
            out.insert(name, system);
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
        self.keep_divided(at, line, &read, &held, known, library);
        // A restate carries no requires line, so it drops an element only
        // where what it leaves is said once; a step that needs a line saying
        // so is an algebra step.
        let restates = at.requires.is_none() && at.step.just.head.is(Method::Restate);
        let refusal = |left: &Node| {
            let said = match restates {
                true => format!(
                    "{} restates a line by dropping an identity element, and nothing says once that {} is a number; it is an algebra step, with a requires line saying so",
                    at.step.called(),
                    known.print(left)
                ),
                false => format!(
                    "{} drops an identity element, and nothing says {} is a number; a requires line says it",
                    at.step.called(),
                    known.print(left)
                ),
            };
            Unshown {
                line: at.line,
                said: at.said(said),
            }
        };
        self.ask_of(
            line,
            read,
            &|| held.given(targets, known),
            Some(&refusal),
            known,
        );
    }

    /// Ask what each element dropped where `step` ends a block, a part of
    /// one or the proof leaves (`ended_read`), as its own reason's drops
    /// are asked, and keep each shown under the line of its justification.
    /// What is not shown is `formulas::ends_unnumbered`'s to refuse, in the
    /// words it says of every ending.
    fn ask_ended(
        &mut self,
        thm: &Theorem,
        step: &Step,
        known: &Known,
        library: &Library,
    ) {
        let read = ended_read(thm, step, known);
        if read.is_empty() {
            return;
        }
        let targets = &library.targets;
        let at = ClosureClaim::step(step);
        let Some(claim) = at.read(known, targets, true) else {
            return;
        };
        let held = MembershipIn::of(&at, &claim, known);
        self.keep_divided(&at, step.just.line, &read, &held, known, library);
        let given = || held.given(targets, known);
        self.ask_of(step.just.line, read, &given, None, known);
    }

    /// Ask what each element dropped where an `obtain`'s parts meet the
    /// "there is" leaves (`DroppedIn::Obtained`), as its own reason's drops
    /// are asked, each letter the step obtains in the set its own
    /// membership sentence puts it in (`q ∈ ℤ` of `q ∈ ℤ. q·N = A.`), and
    /// keep each shown under the line of its justification. What the
    /// obtain claims is `check_obtained_claims`'s to refuse.
    fn ask_obtained(
        &mut self,
        step: &Step,
        read: Vec<Dropping>,
        known: &Known,
        library: &Library,
    ) {
        if read.is_empty() {
            return;
        }
        let targets = &library.targets;
        let at = ClosureClaim::step(step);
        let Some(claim) = at.read(known, targets, true) else {
            return;
        };
        let held = MembershipIn::of(&at, &claim, known);
        let obtained = obtained_systems(step, known);
        self.keep_divided(&at, step.just.line, &read, &held, known, library);
        let given = || {
            let mut given = held.given(targets, known);
            given.letters.extend(
                obtained
                    .iter()
                    .map(|(name, system)| (name.clone(), *system)),
            );
            given
        };
        self.ask_of(step.just.line, read, &given, None, known);
    }

    /// Keep under `line` each part a leftover of `read` divides by, as
    /// `at`'s membership facts `held` show it not zero, a letter its
    /// formula binds in the set the binder gives it
    /// (`IdentitiesRead::divided`).
    fn keep_divided(
        &mut self,
        at: &ClosureClaim,
        line: usize,
        read: &[Dropping],
        held: &MembershipIn,
        known: &Known,
        library: &Library,
    ) {
        let letters = held.given(&library.targets, known).letters;
        for d in read {
            let quotients: Vec<Node> = d
                .drops
                .iter()
                .flat_map(|drop| drop.left.walk())
                .filter(|n| n.spelling() == DIVIDED && n.children().len() == 2)
                .collect();
            if quotients.is_empty() {
                continue;
            }
            let bound = methods_membership::bound_systems(
                &d.formula,
                known.ctx,
                &letters,
                &held.facts,
            );
            let more =
                relations::nonzero_bound_in(at, &quotients, &bound, known, library);
            let parts = self.divided.entry(line).or_default();
            relations::merge_divisors(parts, more, known);
        }
    }

    /// Ask what each element `read` drops leaves to be a number by the
    /// facts `given` makes, and keep each shown under `line`; the first
    /// that is not is refused as `refusal` says, where another check does
    /// not refuse it. A letter a formula binds
    /// is the binder's, at every point it ranges over, whatever the page
    /// lets under its name (`membership::bound_systems`).
    fn ask_of<'g>(
        &mut self,
        line: usize,
        read: Vec<Dropping>,
        given: &dyn Fn() -> methods_membership::Facts<'g>,
        refusal: Option<&dyn Fn(&Node) -> Unshown>,
        known: &Known,
    ) {
        let mut refused = false;
        for Dropping {
            read,
            formula,
            drops,
            as_written,
        } in read
        {
            let mut given = given();
            let bound = methods_membership::bound_systems(
                &formula,
                known.ctx,
                &given.letters,
                given.facts,
            );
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
                    if let (false, false, Some(refusal)) =
                        (as_written, refused, refusal)
                    {
                        refused = true;
                        self.unshown.push(refusal(&d.left));
                    }
                    continue;
                };
                let bound_inside = methods_membership::bound_inside(
                    &formula,
                    &d.left,
                    known.ctx,
                    &given.letters,
                    given.facts,
                );
                shown_drops.push(IdentityDropped {
                    bound: matching::letters_bound_around(
                        &formula,
                        &d.at,
                        &known.env.g.binders(),
                    ),
                    at: d.at,
                    dropped: d.dropped,
                    left: d.left,
                    shown,
                    bound_inside,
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

    /// Ask what each element a membership of the statement's line at page
    /// line `line`, a hypothesis or the conclusion, took a fact without
    /// leaves (`Known::bare_used_in_statement`), by what the statement says
    /// above that line as the page writes it, the letters the `let` lines
    /// put in number systems and the function types they give.
    fn ask_statement(
        &mut self,
        thm: &Theorem,
        line: usize,
        called: &str,
        known: &Known,
        library: &Library,
    ) {
        let read: Vec<Dropping> = known
            .bare_used_in_statement(line)
            .into_iter()
            .map(|used| Dropping {
                read: DroppedIn::Fact,
                formula: used.fact,
                drops: used.drops,
                as_written: false,
            })
            .collect();
        let Some(first) = thm.steps.first().filter(|_| !read.is_empty()) else {
            return;
        };
        let facts: Vec<Node> = thm
            .hypotheses
            .iter()
            .filter(|h| h.line < line)
            .flat_map(|h| h.body(&thm.path).sentences())
            .filter_map(|s| known.read_as_written(&s))
            .collect();
        let typed = super::super::library::typed_in_scope(known, first);
        let given = || methods_membership::Facts {
            facts: &facts,
            letters: super::super::library::introduced(known, first),
            ranged: IndexMap::new(),
            typed: &typed,
            in_sums: &typed,
            shapes: known.shapes(),
            targets: &library.targets,
            ctx: known.ctx,
        };
        let refusal = |left: &Node| {
            Unshown {
            line,
            said: format!(
                "{called} drops an identity element, and nothing says {} is a number; a hypothesis above it says it",
                known.print(left)
            ),
        }
        };
        self.ask_of(line, read, &given, Some(&refusal), known);
    }
}
