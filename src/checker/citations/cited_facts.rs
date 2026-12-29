//! What a step cites: requires, facings, meetings and restatements.

use std::ptr;

use super::*;
use crate::checker::record::{
    requires_label, BodyPart, ChainTerms, MatrixPointwise, MetTrees, Narrowed,
    Pointwise, SubsetLine,
};
use crate::citing::over_sets;
use crate::corpus::proof::{self, reason_as_step};
use crate::matching::{Definitions, Meeting};
use crate::methods::membership;
use crate::{citing, matching};

/// A requires line whose cited item does not give its fact.
pub(super) struct Unconcluded {
    /// The requires line.
    pub(super) line: usize,
    /// The item it cites, as it names it.
    pub(super) item: String,
    /// The item's hypotheses the line's facts do not supply, where that is
    /// why; None where they are supplied and the item concludes something
    /// else.
    pub(super) missing: Option<Vec<String>>,
}

/// The requires lines of a step whose item does not conclude them.
pub(super) fn unconcluded(
    step: &Step,
    known: &Known,
    library: &Library,
) -> Vec<Unconcluded> {
    let mut out = Vec::new();
    for req in &step.requires {
        let Some((named, _)) = req.cited_item() else {
            continue;
        };
        let Some(groups) = library.groups(&step.just.item(&named)) else {
            continue;
        };
        let Some(parts) = requires_parts(step, req, &[], known, library) else {
            continue;
        };
        // One use of the item, as a step's citation is read: a line that
        // needs the item applied again writes each use as its own line.
        let cite = parts.cite(library);
        if concludes(&groups, &parts.claims, &parts.facts, &parts.seed, &cite) {
            continue;
        }
        let alone = || Some(Arc::new(concluded_alone(&groups, &parts, library)));
        out.push(Unconcluded {
            line: req.line,
            item: named,
            missing: missing_hypotheses(&groups, &parts, false, &alone, library),
        });
    }
    out
}

/// The member a requires line said of every member, "for all n ∈ ℕ, P", is
/// read at, `n ∈ ℕ`, where the item it cites says no "for all" of its own
/// (`citing::at_a_member`), read as written; None for any other requires
/// line.
pub(super) fn requires_member(
    step: &Step,
    req: &Requires,
    known: &Known,
    library: &Library,
) -> Option<Node> {
    let item = req.cited_item().map(|(named, _)| step.just.item(&named));
    let at_member = item
        .as_deref()
        .and_then(|name| library.item(name))
        .is_some_and(|i| !i.says_for_all());
    if !at_member {
        return None;
    }
    let claims: Vec<Node> = req
        .fact
        .sentences()
        .iter()
        .filter_map(|s| known.read_as_written(s))
        .collect();
    let [claim] = claims.as_slice() else {
        return None;
    };
    claimed_member(claim, library.env.g).map(|at| at.member)
}

/// What a requires line's citation supplies and claims: the line's fact is
/// its claim, and its facts are the lines its reason names, the requires
/// lines above it, and the member a claim said of every member names, each
/// as the page writes it, with the defines the line cites carried beside
/// them (`Parts::unfolds`), all but those `without` names. None where the
/// fact does not read, which `check_formulas` reports.
pub(super) fn requires_parts(
    step: &Step,
    req: &Requires,
    without: &[&str],
    known: &Known,
    library: &Library,
) -> Option<Parts> {
    let scope = known.scope(step);
    let mut refs = req.lines().to_vec();
    refs.retain(|r| !without.contains(&r.as_str()));
    // A define is one formula with its name where the line cites it
    // (`Known::citing`).
    let item = req.cited_item().map(|(named, _)| step.just.item(&named));
    let cited = known.citing_item(&refs, item.as_deref());
    let read_all = |written: &Written| known.said_written(written);
    let mut claims = read_all(&req.fact);
    if claims.is_empty() {
        return None;
    }
    let mut read: Vec<Node> = Vec::new();
    // A requires line said of every member, "for all n ∈ ℕ, P", is read at
    // the member as a step is, where the item it cites says no "for all"
    // (`citing::at_a_member`): the membership is a fact, P the claim.
    let at_member = item
        .as_deref()
        .and_then(|name| library.item(name))
        .is_some_and(|i| !i.says_for_all());
    if at_member {
        if let [claim] = claims.as_slice() {
            if let Some(citing::ReadAtMember { member, body }) =
                claimed_member(claim, library.env.g)
            {
                read.push(member);
                claims = vec![body];
            }
        }
    }
    for r in &refs {
        if let Some(written) = scope.get(r) {
            read.extend(known.supplied(written));
        }
    }
    // A let's reason rests on the let's requires lines as well
    // (`Step::requires_under`).
    for o in step.requires_under(req.line) {
        read.extend(read_all(&o.fact));
    }
    // A step said of every member in one line: its requires lines speak
    // of the member, whose membership the claim gives (`SYNTAX.md`), and
    // which it introduces as the step's citation has it introduced
    // (`library::citation_parts`): x of "for all x ∈ [0, 1]" is in ℝ.
    let mut in_scope = introduced(known, step);
    if step.openers.is_empty() {
        if let [claim] = read_all(&step.claim).as_slice() {
            if let Some(citing::ReadAtMember { member, .. }) =
                claimed_member(claim, library.env.g)
            {
                if let Some((letter, system)) = citing::introduction(&member, &in_scope)
                {
                    in_scope.insert(letter, system);
                }
                read.push(member);
            }
        }
    }
    let letters = req
        .cited_item()
        .and_then(|(named, _)| library.item_sorts(&step.just.item(&named)));
    let mut seed = known.seed(req.values(), letters);
    if let Some((named, _)) = req.cited_item() {
        listed_seed(&mut seed, &step.just.item(&named), req.line, known, library);
    }
    // The facts a step's own citation is given, so that an item cited
    // on a requires line reaches what it reaches cited by a step, the
    // memberships the page says once among them.
    let mut parts = finished(read, claims, seed, library, &known.sorts);
    parts.unfolds = Some(Arc::new(matching::Unfolds {
        defines: (*cited).clone(),
    }));
    if let Some((named, _)) = req.cited_item() {
        citing::shaped_seed(
            &mut parts,
            &step.just.item(&named),
            known.shapes(),
            library,
        );
    }
    let typed = super::super::library::typed_in_scope(known, step);
    said_once(
        &mut parts,
        &in_scope,
        &super::super::library::points_introduced(known, step),
        &typed,
        known.shapes(),
        library,
        &known.sorts,
    );
    if let Ok(by) = &req.by {
        let reason = reason_as_step(step, req, by);
        for walked in &parts.said_once {
            known.used_bare(&reason, &walked.used);
        }
    }
    if let Some((named, _)) = req.cited_item() {
        typed_seed(&mut parts, &step.just.item(&named), step, known, library);
    }
    Some(parts)
}

/// What the item an obtain cites says there is, at the step: the item's
/// statements, each letter as the step's lines fix it (`obtained`). None
/// where the step obtains from no item, or from a definition that unfolds,
/// which gives the existence the step claims, reached from the claim and
/// never asked of the item; declined where no group of the item gives a
/// "there is" from what the step names.
pub fn obtained_there(
    step: &Step,
    library: &Library,
    known: &Known,
) -> Option<Route<Vec<Node>>> {
    if !step.just.head.is(Method::Obtain) {
        return None;
    }
    let name = step.just.item(&step.just.cited_item()?);
    if library.item(&name)?.unfolds() {
        return None;
    }
    let groups = library.groups(&name)?;
    let route = searched(step, Search::Obtains, known, library)?;
    Some(route.borrowed().map(|taken| {
        // An item saying "A ↔ there is …" gives the "there is", the
        // reading whose target it is, as the build obtains from it.
        let group = &groups[taken.group];
        group
            .gives
            .iter()
            .map(|said| {
                let there_is = readings(said, group, library)
                    .into_iter()
                    .map(|r| r.claimed)
                    .find(|t| library.ctx.existences.contains(&t.notation()))
                    .unwrap_or_else(|| said.clone());
                filled(&there_is, &taken.binding, &library.ctx)
            })
            .collect()
    }))
}

/// How a step's citation of an item is read: the group it takes and the
/// binding, by `taken` for a step that concludes what it claims and by
/// `obtained` for an obtain, over the parts the checks read; None where the
/// step cites no item or no group reads the citation, which the checks
/// report.
pub fn cited(step: &Step, library: &Library, known: &Known) -> Option<Cited> {
    let item = step.just.item(&step.just.cited_item()?);
    let groups = library.groups(&item)?;
    let parts = known.parts(step, library);
    let read = searched(step, search_of(step), known, library)?;
    let Built(taken) = &*read else {
        return None;
    };
    let before: usize = groups[..taken.group].iter().map(|g| g.gives.len()).sum();
    let cite = parts.cite(library);
    let stated = taken.first_pairs(&groups, &parts.facts, &cite);
    let firsts = firsts_at(step, &step.just.refs, &item, &stated, None, known, library);
    let mut supplying = taken.supplying_facts(&groups, &parts.facts, &cite);
    supplying.extend(typed_supplying(&item, library));
    let supplied = supplied_at(
        step,
        &step.just.refs,
        Some(&item),
        supplying,
        Values {
            binding: &with_seed(&taken.binding, &parts.seed),
            bound: Some(&taken.bound),
        },
        None,
        known,
        library,
    );
    let kinds = kinds_said(
        step,
        &item,
        &with_seed(&taken.binding, &parts.seed),
        known,
        library,
    );
    let item_letters = item_letters(
        &groups[taken.group],
        &taken.binding,
        step,
        &parts,
        known,
        library,
    );
    let facings = facings(&groups, taken, &parts, known, library);
    let met = meetings(&groups, taken, &parts, known, library);
    let within = parts_within(&groups, taken, &parts, known, library);
    let sought = Sought {
        refs: &step.just.refs,
        requires: None,
    };
    let unfolded = unfolded(
        step,
        sought,
        &groups[taken.group],
        taken,
        &item,
        known,
        library,
    );
    let mut out = Cited {
        item,
        group: taken.group,
        obtained: taken.obtained.map(|k| before + k),
        concluded: across_groups(taken, before),
        firsts,
        supplied,
        kinds,
        item_letters,
        facings,
        meetings: met.meetings,
        met_trees: met.trees,
        given: met.given,
        counted_as: Vec::new(),
        within,
        binding: taken.binding.clone(),
        bound: taken.bound.clone(),
        written: parts.seed.clone(),
        unfolded,
        recursions: IndexMap::new(),
    };
    out.recursions = recursions_met(&out, known, library);
    Some(out)
}

/// Each step and requires line read at a member of its claim's "for all"
/// (`CheckedTheorem::at_member`), by the line of its justification: what
/// `citing::at_a_member` decides of it, or an instantiation reading a letter
/// its line binds at the claim's own (`Instantiated::at_claim`), its claim
/// read as written.
pub fn at_member(
    thm: &Theorem,
    library: &Library,
    known: &Known,
    instantiated: &IndexMap<usize, Instantiated>,
) -> IndexMap<usize, AtMember> {
    let mut out = IndexMap::new();
    for step in &thm.steps {
        at_member_of(step, library, known, instantiated, &mut out);
    }
    // A requires line of a let or an `assume` is one of the step it would
    // be.
    for step in thm.steps.iter().chain(&thm.carried_requires()) {
        for req in &step.requires {
            if let Some(as_step) = requires_read_as_step(step, req) {
                at_member_of(&as_step, library, known, instantiated, &mut out);
            }
        }
    }
    out
}

/// `at_member` of one step, added to `out` where it is read at a member.
fn at_member_of(
    step: &Step,
    library: &Library,
    known: &Known,
    instantiated: &IndexMap<usize, Instantiated>,
    out: &mut IndexMap<usize, AtMember>,
) {
    let claims: Option<Vec<Node>> = step
        .claim
        .sentences()
        .iter()
        .map(|s| known.read_as_written(s))
        .collect();
    let Some(claims) = claims else {
        return; // `check_formulas` says it does not read
    };
    let at_claim = instantiated
        .get(&step.just.line)
        .is_some_and(|i| i.at_claim.is_some());
    let read = match (at_claim, claims.as_slice()) {
        (true, [claim]) => citing::claimed_member(claim, library.env.g),
        _ => citing::at_a_member(step, &claims, library),
    };
    let Some(citing::ReadAtMember { member, .. }) = read else {
        return;
    };
    if member.notation() != MEMBERSHIP {
        return;
    }
    if let [letter, set] = member.children() {
        out.insert(
            step.just.line,
            AtMember {
                letter: letter.text().to_string(),
                set: set.clone(),
            },
        );
    }
}

/// For each sentence `taken` concludes read backwards, what the right side
/// of its `↔` asks at the citation's values, with where each fact stands
/// among the lines `refs` names, the step's requires lines, or the `let`
/// lines in scope (`Cited::unfolded`); None for one read otherwise.
pub(super) fn unfolded(
    step: &Step,
    sought: Sought<'_>,
    group: &Group,
    taken: &Taken,
    item: &str,
    known: &Known,
    library: &Library,
) -> Vec<Option<Vec<Unfolded>>> {
    taken
        .concluded
        .iter()
        .map(|c| {
            if c.way != Way::Backward {
                return None;
            }
            let said = group.gives.get(c.sentence)?;
            let [_, right] = said.children() else {
                return None;
            };
            if said.notation() != BICONDITIONAL {
                return None;
            }
            let at = filled(right, &taken.binding, &library.ctx);
            let witnesses = Binding::new();
            let bound = bound_renamed(right, &at, &taken.bound);
            Some(unfolded_parts(
                step, sought, &at, &bound, &witnesses, item, known, library,
            ))
        })
        .collect()
}

/// Where a citation's facts are sought: the lines it names, the step's or
/// a requires line's, and that requires line where it is one
/// (`supplied_at`).
#[derive(Clone, Copy)]
pub(super) struct Sought<'a> {
    pub refs: &'a [String],
    pub requires: Option<usize>,
}

/// The witnesses `bound` gives the "there is" letters of `right`, given as
/// well to the letters `at`, `right` filled at the citation's values, renames
/// them to: filling renames a letter a value names apart from it, h of `there
/// is h ∈ H` as a where u := t(h). The two have one shape, so their "there
/// is" letters pair in order.
fn bound_renamed(right: &Node, at: &Node, bound: &Binding) -> Binding {
    let letters = |n: &Node| -> Vec<Symbol> {
        n.walk()
            .iter()
            .filter(|m| matches!(m.notation(), THERE_IS | THERE_IS_SOME))
            .filter_map(|m| m.children().first().map(|l| l.text()))
            .collect()
    };
    let mut out = bound.clone();
    for (own, renamed) in letters(right).into_iter().zip(letters(at)) {
        if own != renamed {
            if let Some(value) = bound.get(&own) {
                out.entry(renamed).or_insert_with(|| value.clone());
            }
        }
    }
    out
}

/// The parts of `node`, a definition's right side at a citation's values,
/// joined by "and" (`conjuncts`): a "there is" whose letter the citation
/// gives a witness in `bound` taken apart into the witness's membership and
/// the parts of its body, any other part a fact; each fact placed as a
/// citation's hypothesis is (`supplied_at`). `outer` holds the witnesses of
/// the "there is"es around `node`, put in each fact as it is recorded and
/// not in `node` first, where putting a witness that names a letter of an
/// inner "there is" would rename that letter apart from its witness.
#[allow(clippy::too_many_arguments)]
pub(super) fn unfolded_parts(
    step: &Step,
    sought: Sought<'_>,
    node: &Node,
    bound: &Binding,
    outer: &Binding,
    item: &str,
    known: &Known,
    library: &Library,
) -> Vec<Unfolded> {
    // Each fact is sought as the citing lines are read, with the defines
    // the citation cites written out (`Known::read_valued`): g(s) as f(s).
    // A requires line cites its own lines, not the step's.
    let defined = known.citing_item(sought.refs, Some(item));
    let fact = |fact: Node, at: &Binding| {
        let fact = substitute_apart(&fact, at, &library.ctx);
        let read = expand(&fact, &defined, &library.ctx.binders);
        let supplied = supplied_at(
            step,
            sought.refs,
            Some(item),
            vec![Supplying {
                want: fact.clone(),
                fact: Some(read),
                at: None,
            }],
            Values {
                binding: &Binding::new(),
                bound: None,
            },
            sought.requires,
            known,
            library,
        )
        .pop();
        let (by, meeting) = match supplied {
            Some(s) => (s.by, s.meeting.map(Box::new)),
            None => (SuppliedBy::Unstated, None),
        };
        Unfolded::Fact { fact, by, meeting }
    };
    conjuncts(node, library)
        .into_iter()
        .map(|part| {
            let (letter, domain, body) = match (part.notation(), part.children()) {
                (THERE_IS, [letter, domain, body]) => (letter, domain, Some(body)),
                (THERE_IS_SOME, [letter, domain]) => (letter, domain, None),
                _ => return fact(part.clone(), outer),
            };
            let Some(value) = bound.get(&letter.text()) else {
                return fact(part.clone(), outer);
            };
            // A "there is" a cited line states whole, where the reading
            // gives its letter that line's own bound letter, which names
            // nothing in scope, is taken from the line, and no witness is
            // shown for it.
            if value.is_name() {
                let whole = fact(part.clone(), outer);
                if let Unfolded::Fact {
                    by: SuppliedBy::Line(at),
                    ..
                } = &whole
                {
                    let bound_there = at.written.notation() == THERE_IS
                        && at
                            .written
                            .children()
                            .first()
                            .is_some_and(|l| l.text() == value.text());
                    if bound_there {
                        return whole;
                    }
                }
            }
            // The witness is a term of the page, which may name a letter as
            // the item's own letters are named; the outer witnesses are put
            // in the item's terms only, its domain and body.
            let value = value.clone();
            let mut inner = outer.clone();
            inner.insert(letter.text(), value.clone());
            // The domain may name the witnesses before this one.
            let member = bound_in(letter, domain, library.env.g);
            let member = fact(member, &inner);
            let body = body.map_or_else(Vec::new, |b| {
                unfolded_parts(step, sought, b, bound, &inner, item, known, library)
            });
            Unfolded::Witness {
                value,
                member: Box::new(member),
                body,
            }
        })
        .collect()
}

/// For each sentence `taken` concludes, which way the item's equation read
/// at the binding faces the claim's sentence it gives, the claim's
/// sentences by their place (`record::Cited::facings`). Sides are compared
/// as `Known::alike_through` compares, bound letters renamed, spellings
/// read alike, and the citation's defines read out where a side asks.
pub(super) fn facings(
    groups: &[Group],
    taken: &Taken,
    parts: &Parts,
    known: &Known,
    library: &Library,
) -> Vec<Option<Facing>> {
    let group = &groups[taken.group];
    let claims = &citing::claims_taken(group, &parts.claims, library);
    taken
        .concluded
        .iter()
        .enumerate()
        .map(|(k, c)| {
            let said = group.gives.get(c.sentence)?;
            let read = readings(said, group, library)
                .into_iter()
                .find(|r| r.way == c.way)?;
            let item = filled(&read.claimed, &taken.binding, &library.ctx);
            facing_of(&item, claims.get(k)?, parts.unfolds.as_deref(), known)
        })
        .collect()
}

/// Which way a step writes the equation a define gives, `equation`, beside
/// the define's own (`Substituted::define_facing`): a define of a name by
/// its equation, `named` (`formulas::define_equation`), as `facing_of`
/// meets the two; a define of a function by the side that applies it,
/// `q(a)` of `q(a) = a + 1`. None where neither side is so.
pub(in crate::checker) fn define_facing(
    thm: &Theorem,
    label: &str,
    equation: &Node,
    named: Option<&Node>,
    known: &Known,
) -> Option<Facing> {
    if let Some(named) = named {
        return facing_of(named, equation, None, known);
    }
    let d = thm.defines.iter().find(|d| d.label == label)?;
    let Built(DefineParts::One(function)) = define_parts(&d.text) else {
        return None;
    };
    if function.params.is_empty() {
        return None;
    }
    let applies = |side: &Node| {
        matching::applies(side)
            && side
                .children()
                .first()
                .is_some_and(|f| f.is_name() && f.text() == function.name)
    };
    match equation.children() {
        [left, _] if applies(left) => Some(Facing::Straight),
        [_, right] if applies(right) => Some(Facing::Turned),
        _ => None,
    }
}

/// Which way one equation, or one congruence, faces another: a side of the
/// one alike the same side of the other, or only the other side, as
/// `Known::alike_through` compares them with `unfolds`; None where the two
/// are not both equations, or both congruences with moduli alike, or no
/// side meets.
pub(in crate::checker) fn facing_of(
    item: &Node,
    claim: &Node,
    unfolds: Option<&Unfolds>,
    known: &Known,
) -> Option<Facing> {
    let meets = |a: &Node, b: &Node| known.alike_through(a, b, unfolds).is_some();
    let sided = match (item.notation(), claim.notation()) {
        (EQUALITY, EQUALITY) => true,
        (CONGRUENT_MOD, CONGRUENT_MOD) => {
            meets(&item.children()[2], &claim.children()[2])
        }
        _ => false,
    };
    if !sided {
        return None;
    }
    let (il, ir) = (&item.children()[0], &item.children()[1]);
    let (cl, cr) = (&claim.children()[0], &claim.children()[1]);
    // A side dropping an identity element meets both of the other's, K + 0
    // and K of `K + 0 = K`: the way both sides are written alike is the way
    // the two face.
    let written = |a: &Node, b: &Node| a.spelt_alike(b);
    if written(il, cl) && written(ir, cr) {
        Some(Facing::Straight)
    } else if written(il, cr) && written(ir, cl) {
        Some(Facing::Turned)
    } else if meets(il, cl) || meets(ir, cr) {
        Some(Facing::Straight)
    } else if meets(il, cr) || meets(ir, cl) {
        Some(Facing::Turned)
    } else {
        None
    }
}

/// For each sentence `taken` concludes, how the item's sentence read at the
/// binding met the claim's sentence it gives (`record::Cited::meetings`), as
/// `Known::alike_through` meets them with the citation's defines: the
/// whole, or else the part its reading's "and" gives (`Concluded::part`);
/// and where that is an "and" of which the claim is one part
/// (`parts_within`), that part. None where nothing of it meets the claim's
/// sentence, or more than one part does.
pub(super) fn meetings(
    groups: &[Group],
    taken: &Taken,
    parts: &Parts,
    known: &Known,
    library: &Library,
) -> Meetings {
    let group = &groups[taken.group];
    let claims = &citing::claims_taken(group, &parts.claims, library);
    let unfolds = parts.unfolds.as_deref();
    let mut out = Meetings {
        meetings: Vec::new(),
        trees: Vec::new(),
        given: Vec::new(),
    };
    for (k, c) in taken.concluded.iter().enumerate() {
        let read = group.gives.get(c.sentence).and_then(|said| {
            readings(said, group, library)
                .into_iter()
                .find(|r| r.way == c.way)
        });
        out.given.push(
            read.as_ref()
                .map(|r| filled(&r.claimed, &taken.binding, &library.ctx)),
        );
        let met = read.and_then(|read| {
            let claim = claims.get(k)?;
            let (meeting, item) = meeting_of(
                &read.claimed,
                c.part,
                taken,
                claim,
                unfolds,
                known,
                library,
            )?;
            Some((
                meeting,
                MetTrees {
                    item,
                    claim: claim.clone(),
                },
            ))
        });
        let (meeting, trees) = met.unzip();
        out.meetings.push(meeting);
        out.trees.push(trees);
    }
    out
}

/// How each concluded sentence met the claim (`Cited::meetings`), and the
/// two trees each meeting is of (`Cited::met_trees`).
pub(super) struct Meetings {
    pub(super) meetings: Vec<Option<Meeting>>,
    pub(super) trees: Vec<Option<MetTrees>>,
    /// For each concluded sentence, what the item's sentence gives at the
    /// citation's values, read the recorded way, whole (`Cited::given`).
    pub(super) given: Vec<Option<Node>>,
}

/// How `claim` meets what an item's sentence `claimed` gives at the
/// citation's values: the whole, or part `part` of it, or the one part of
/// that which meets it; with that tree.
fn meeting_of(
    claimed: &Node,
    part: Option<usize>,
    taken: &Taken,
    claim: &Node,
    unfolds: Option<&Unfolds>,
    known: &Known,
    library: &Library,
) -> Option<(Meeting, Node)> {
    let binding = &taken.binding;
    let met = |item: Node| {
        known
            .alike_through(&item, claim, unfolds)
            .map(|m| (m, item))
    };
    let whole = filled(claimed, binding, &library.ctx);
    if let Some(found) = met(whole.clone()) {
        return Some(found);
    }
    // A letter bound to a rule standing alone, function-into's f at x ↦
    // f(x) where the claim reads the define g it names as that rule (`g : L
    // → U`), is the rule there, as the claim has it.
    if let Some(found) = met(substitute_apart(claimed, binding, &library.ctx)) {
        return Some(found);
    }
    let item = match part {
        Some(j) => {
            let part = conjuncts(claimed, library).into_iter().nth(j)?;
            filled(&part, binding, &library.ctx)
        }
        None => whole,
    };
    if let Some(found) = met(item.clone()) {
        return Some(found);
    }
    let parts = conjuncts(&item, library);
    let mut each = parts.into_iter().filter_map(met);
    match (each.next(), each.next()) {
        (Some(one), None) => Some(one),
        _ => None,
    }
}

/// For each sentence `taken` concludes, where the claim's sentence it gives
/// is one part of the item's part read at the binding, which part, counted
/// from 0 with every conjunction taken apart (`record::Cited::within`). The
/// item's part is the one its reading's "and" gives (`Concluded::part`), a
/// property applied in it read as the property's body at its argument; None
/// where that meets the claim's sentence whole, as `Known::alike_through`
/// meets them with the citation's defines, or no part of it does, or more
/// than one does.
pub(super) fn parts_within(
    groups: &[Group],
    taken: &Taken,
    parts: &Parts,
    known: &Known,
    library: &Library,
) -> Vec<Option<usize>> {
    let group = &groups[taken.group];
    let claims = &citing::claims_taken(group, &parts.claims, library);
    let unfolds = parts.unfolds.as_deref();
    let meets = |a: &Node, b: &Node| known.alike_through(a, b, unfolds).is_some();
    taken
        .concluded
        .iter()
        .enumerate()
        .map(|(k, c)| {
            let said = group.gives.get(c.sentence)?;
            let read = readings(said, group, library)
                .into_iter()
                .find(|r| r.way == c.way)?;
            let part = match c.part {
                Some(j) => conjuncts(&read.claimed, library).into_iter().nth(j)?,
                None => read.claimed.clone(),
            };
            let item = filled(&part, &taken.binding, &library.ctx);
            let claim = claims.get(k)?;
            if meets(&item, claim) {
                return None;
            }
            let parts = conjuncts(&item, library);
            let mut meet = parts
                .iter()
                .enumerate()
                .filter(|(_, p)| meets(p, claim))
                .map(|(j, _)| j);
            match (parts.len() > 1, meet.next(), meet.next()) {
                (true, Some(j), None) => Some(j),
                _ => None,
            }
        })
        .collect()
}

/// For each letter of the group a citation takes that the binding gives a
/// value, the number system the item takes it in, by the group's own
/// hypothesis `x ∈ S`, and the narrowest the page says its value is in,
/// by the one membership rule (`membership::shown`) over the step's facts
/// (`record::ItemLetter`).
pub(super) fn item_letters(
    group: &Group,
    binding: &Binding,
    step: &Step,
    parts: &Parts,
    known: &Known,
    library: &Library,
) -> Vec<ItemLetter> {
    let letters = super::super::library::introduced(known, step);
    let item_system = |letter: Symbol| {
        group
            .asked()
            .find_map(|want| match (want.notation(), want.children()) {
                (MEMBERSHIP, [x, set])
                    if x.is_name()
                        && x.text() == letter
                        && set.notation() == NUMBER_SYSTEMS =>
                {
                    System::of_sign(&set.text())
                }
                _ => None,
            })
    };
    let typed: Vec<Node> = parts
        .facts
        .iter()
        .filter(|f| types_a_function(f))
        .cloned()
        .collect();
    let in_sums = super::super::library::typed_in_scope(known, step);
    let given = membership::Facts {
        facts: &parts.facts,
        letters,
        ranged: IndexMap::new(),
        typed: &typed,
        in_sums: &in_sums,
        shapes: known.shapes(),
        targets: &library.targets,
        ctx: known.ctx,
    };
    let bared = given.bared();
    // What the rule takes with an element dropped is handed back for the
    // walk to ask (`Known::used_bare`).
    let narrowest = |value: &Node| {
        [
            System::N,
            System::N0,
            System::Z,
            System::Q,
            System::R,
            System::C,
        ]
        .into_iter()
        .find_map(|s| {
            let found = bared.shown(value, s)?;
            known.used_bare(step, &found.used);
            Some(s)
        })
    };
    binding
        .iter()
        .map(|(letter, value)| ItemLetter {
            letter: *letter,
            item_system: item_system(*letter),
            value_system: narrowest(value),
            value_set: (value.notation() == NUMBER_SYSTEMS)
                .then(|| System::of_sign(&value.text()))
                .flatten(),
        })
        .collect()
}

/// Each requires line's citation of an item, by the line it is on
/// (`cited_requires`), and the citation of the reason under a let saying a
/// kind of number, read as a requires line of the step below the let, as
/// `check_requires` reads it.
pub fn requires_cited(
    thm: &Theorem,
    library: &Library,
    known: &Known,
) -> IndexMap<usize, Cited> {
    let mut out = IndexMap::new();
    for step in &thm.steps {
        // A chain line's own reason is read as a requires line's is
        // (`ChainLine::reason`), resting on every requires line of its step.
        let reasons = chain_reasons(&step.just, &thm.path, known.rows_met());
        for req in step.requires.iter().chain(&reasons) {
            if let Some(read) = cited_requires(step, req, library, known) {
                out.insert(req.line, read);
            }
        }
    }
    for under in lines_read_as_steps(thm, known) {
        for req in &under.requires {
            if let Some(read) = cited_requires(&under, req, library, known) {
                out.insert(req.line, read);
            }
        }
    }
    out
}

/// Whether `step`, one of `lines_read_as_steps`, is the line itself read as
/// the step it would be, its requires lines that step's: a let with no
/// reason, or an `assume` of the statement.
pub(in crate::checker) fn read_whole(thm: &Theorem, step: &Step) -> bool {
    match &step.reason_of {
        Some(ReadAs::Let(label)) => thm
            .defines
            .iter()
            .any(|d| &d.label == label && d.reason.is_none()),
        Some(ReadAs::Assume(_)) => true,
        None => false,
    }
}

/// The step each line with a reason or requires lines, and no step of its
/// own, is read as. For a let with a reason (`Reason::under`), the step
/// below it, with the let's requires lines and then its reason as requires
/// lines, each resting on those above it; for a let that says no kind, the
/// step it would be, its requires lines that step's (`DefineLine::as_step`);
/// for an `assume` of the statement with requires lines, the step it would
/// be (`Theorem::assumed_steps`). A let whose kind does not read is
/// reported where the checker judges the let, and the build builds nothing
/// with a problem.
pub(in crate::checker) fn lines_read_as_steps(
    thm: &Theorem,
    known: &Known,
) -> Vec<Step> {
    let mut out: Vec<Step> = thm
        .assumed_steps()
        .into_iter()
        .filter(|s| !s.requires.is_empty())
        .collect();
    for d in &thm.defines {
        let Some(after) = thm.step_after(d.line) else {
            continue;
        };
        match (d.kinded(&thm.path, &known.env.g.members), d.reason.as_ref()) {
            (Ok(Some(kinded)), Some(reason)) => {
                out.push(reason.under(d, after, kinded.shown.fact.clone()));
            }
            (Ok(None), None) if !d.requires.is_empty() => {
                out.extend(d.as_step(after, &thm.names));
            }
            _ => {}
        }
    }
    out
}

/// How a requires line's citation of an item is read, over the parts the
/// line's check reads (`requires_parts`): what its reason names, the lines
/// above it, and the member its step's claim is said of. None where the
/// line cites no item or no group concludes its fact, the item then applied
/// as often as it takes (`check_requires`).
pub fn cited_requires(
    step: &Step,
    req: &Requires,
    library: &Library,
    known: &Known,
) -> Option<Cited> {
    let (named, _) = req.cited_item()?;
    let item = step.just.item(&named);
    let groups = library.groups(&item)?;
    let parts = requires_parts(step, req, &[], known, library)?;
    let cite = parts.cite(library);
    let Built(taken) = taken(&groups, &parts.claims, &parts.facts, &parts.seed, &cite)
    else {
        return None;
    };
    let before: usize = groups[..taken.group].iter().map(|g| g.gives.len()).sum();
    let stated = taken.first_pairs(&groups, &parts.facts, &cite);
    let firsts = firsts_at(
        step,
        req.lines(),
        &item,
        &stated,
        Some(req.line),
        known,
        library,
    );
    let mut supplying = taken.supplying_facts(&groups, &parts.facts, &cite);
    supplying.extend(typed_supplying(&item, library));
    let supplied = supplied_at(
        step,
        req.lines(),
        Some(&item),
        supplying,
        Values {
            binding: &with_seed(&taken.binding, &parts.seed),
            bound: Some(&taken.bound),
        },
        Some(req.line),
        known,
        library,
    );
    let kinds = kinds_said(
        step,
        &item,
        &with_seed(&taken.binding, &parts.seed),
        known,
        library,
    );
    let item_letters = item_letters(
        &groups[taken.group],
        &taken.binding,
        step,
        &parts,
        known,
        library,
    );
    let facings = facings(&groups, &taken, &parts, known, library);
    let met = meetings(&groups, &taken, &parts, known, library);
    let within = parts_within(&groups, &taken, &parts, known, library);
    let sought = Sought {
        refs: req.lines(),
        requires: Some(req.line),
    };
    let unfolded = unfolded(
        step,
        sought,
        &groups[taken.group],
        &taken,
        &item,
        known,
        library,
    );
    let mut out = Cited {
        item,
        group: taken.group,
        obtained: taken.obtained.map(|k| before + k),
        concluded: across_groups(&taken, before),
        firsts,
        supplied,
        kinds,
        item_letters,
        facings,
        meetings: met.meetings,
        met_trees: met.trees,
        given: met.given,
        counted_as: Vec::new(),
        within,
        binding: taken.binding.clone(),
        bound: taken.bound,
        written: parts.seed,
        unfolded,
        recursions: IndexMap::new(),
    };
    out.recursions = recursions_met(&out, known, library);
    Some(out)
}

/// Where `fact`, a line's "for all", is over a set that holds the one
/// `asked` is over, which the search reads it over (`supply::narrowed`, by
/// `set_within`): the two sets. None where they are the same, or either is
/// no "for all".
pub(super) fn narrowed_of(
    asked: &Node,
    fact: &Node,
    ctx: &Context,
) -> Option<Narrowed> {
    let ([_, to, _], [_, from, _]) = (asked.children(), fact.children()) else {
        return None;
    };
    let none = IndexMap::new();
    let apart = asked.notation() == FOR_ALL
        && fact.notation() == FOR_ALL
        && !alike(to, from, ctx, &none, &none);
    (apart && citing::set_within(to, from)).then(|| Narrowed {
        from: from.clone(),
        to: to.clone(),
    })
}

/// The search's binding with what the citation's seed gives the letters it
/// leaves out: the sets of an item's function type, which the search does
/// not match and `typed_seed` fixes from the citing proof's lets
/// (`typed_supplying`).
pub(super) fn with_seed(binding: &Binding, seed: &Binding) -> Binding {
    let mut out = binding.clone();
    for (letter, value) in seed {
        out.entry(*letter).or_insert_with(|| value.clone());
    }
    out
}

/// Where each part of what each reading asks first stands, by the
/// reading's place, searched as a hypothesis the citation needs is
/// (`Suppliers`): among the lines `refs` names at `step`, the sentence of
/// a line it is, or is a part of, or the line where it is the line's
/// sentences together, each read as the citation of `item` reads them;
/// else a requires line, the `let` line that says it once, or the
/// said-once walk. A part no fact states is `Unstated`. Within a reading,
/// each place once.
pub(super) fn firsts_at(
    step: &Step,
    refs: &[String],
    item: &str,
    readings: &[Vec<FirstFact>],
    below: Option<usize>,
    known: &Known,
    library: &Library,
) -> Vec<Vec<First>> {
    let suppliers = Suppliers::new(step, refs, Some(item), below, known, library);
    readings
        .iter()
        .map(|firsts| reading_firsts(&suppliers, firsts))
        .collect()
}

/// `firsts_at` of one reading.
fn reading_firsts(suppliers: &Suppliers, firsts: &[FirstFact]) -> Vec<First> {
    let mut out: Vec<First> = Vec::new();
    for first in firsts {
        let Some(fact) = &first.fact else {
            // No fact states it: numerals may settle it, or one side of an
            // "or" stand, as for a hypothesis (`Suppliers::unwritten`).
            let asked = first.asked.clone();
            out.push(First {
                asked: first.asked.clone(),
                by: suppliers.unwritten(&asked).unwrap_or(SuppliedBy::Unstated),
                meeting: None,
                met_trees: None,
            });
            continue;
        };
        let by = suppliers.by(fact);
        let placed = |o: &First| match (&o.by, &by) {
            (SuppliedBy::Line(a), SuppliedBy::Line(b))
            | (SuppliedBy::SaidOnce(a), SuppliedBy::SaidOnce(b)) => a.same_place(b),
            _ => false,
        };
        if !out.iter().any(placed) {
            let met = suppliers.met(&first.asked, &by, None);
            let (meeting, met_trees) = match met {
                Some(met) => (Some(met.meeting), Some(met.trees)),
                None => (None, None),
            };
            out.push(First {
                asked: first.asked.clone(),
                by,
                meeting,
                met_trees,
            });
        }
    }
    out
}

/// Where `fact` stands among the lines `refs` names at `step`, each read as
/// the citation of `item` reads them (`firsts_at`), or as the step reads
/// them where it cites no item; None where no line names says it.
pub(in crate::checker) fn fact_at(
    step: &Step,
    refs: &[String],
    item: Option<&str>,
    fact: &Node,
    known: &Known,
    library: &Library,
) -> Option<FirstAt> {
    fact_at_through(step, refs, item, fact, None, known, library)
}

/// `fact_at`, with a define of `unfolds` read out where `fact` and a line
/// differ (`states_through`).
pub(super) fn fact_at_through(
    step: &Step,
    refs: &[String],
    item: Option<&str>,
    fact: &Node,
    unfolds: Option<&Unfolds>,
    known: &Known,
    library: &Library,
) -> Option<FirstAt> {
    let states = |said: &Node, place: &Unfolds| {
        states_through(said, fact, Some(unfolds.unwrap_or(place)), library)
    };
    line_at(step, refs, item, &states, known, library)
}

/// Where a "there is", `fact`, stands among the lines `refs` names at
/// `step` as a line states its body at a witness, `3·k·(k + 1) =
/// 6·(m·(2m + 1))` of "there is k′ ∈ ℤ with 3·k·(k + 1) = 6·k′" (`SYNTAX.md`,
/// exhibit), each read as the citation of `item` reads them: the search's
/// own reading of a "there is" (`supply::supplier`), the witness shown in
/// its domain among the step's `facts`. None for a fact of another kind,
/// or where no line states it so.
pub(super) fn witnessed_at(
    step: &Step,
    refs: &[String],
    item: Option<&str>,
    fact: &Node,
    facts: &[Node],
    known: &Known,
    library: &Library,
) -> Option<FirstAt> {
    if !library.ctx.existences.contains(&fact.notation()) {
        return None;
    }
    let none = Binding::new();
    let open = BTreeSet::new();
    let sites = Sites::new();
    // The line first, then the step's facts, among which the search finds
    // the witness in its domain (`supply::witnessed_in`); the line states it
    // where the search takes the line.
    let states = |said: &Node, place: &Unfolds| {
        let mut with: Vec<Node> = vec![said.clone()];
        with.extend(facts.iter().cloned());
        let cite = Cite {
            library,
            unfolds: Some(place),
        };
        citing::supplier(fact, &with, &none, &open, &cite, &sites)
            .is_some_and(|took| ptr::eq(took, &with[0]))
    };
    line_at(step, refs, item, &states, known, library)
}

/// Where a line `refs` names at `step` says what `states` accepts, each
/// line read as the citation of `item` reads it (`fact_at`).
pub(super) fn line_at(
    step: &Step,
    refs: &[String],
    item: Option<&str>,
    states: &dyn Fn(&Node, &Unfolds) -> bool,
    known: &Known,
    library: &Library,
) -> Option<FirstAt> {
    let scope = known.scope(step);
    let defined = known.citing_item(refs, item);
    refs.iter().find_map(|r| {
        let stated = scope.get(r)?;
        place_on(r, stated, states, &defined, known, library)
    })
}

/// Where the requires line `req` states `fact`, read as a line
/// the step cites is (`place_on`), with the defines `refs` cites written
/// out: the place of a fact an order step takes from a requires line above
/// it.
pub(in crate::checker) fn fact_in_requires(
    refs: &[String],
    req: &Requires,
    fact: &Node,
    known: &Known,
    library: &Library,
) -> Option<FirstAt> {
    let defined = known.citing_item(refs, None);
    let states =
        |said: &Node, place: &Unfolds| states_through(said, fact, Some(place), library);
    let stated = super::super::library::Stated::Written(req.fact.clone());
    let label = requires_label(req.line);
    place_on(&label, &stated, &states, &defined, known, library)
}

/// Where the requires lines of `step` say what `states` accepts, each read
/// as a line the step cites is (`place_on`) and named as the record names a
/// requires line (`requires_label`): all of them where the step's citation
/// asks, and where the citation of the reason on the line `below` asks,
/// those it rests on (`Step::requires_under`).
pub(super) fn requires_at(
    step: &Step,
    below: Option<usize>,
    defined: &Definitions,
    states: &dyn Fn(&Node, &Unfolds) -> bool,
    known: &Known,
    library: &Library,
) -> Option<FirstAt> {
    let under: Vec<&Requires> = match below {
        Some(line) => step.requires_under(line).collect(),
        None => step.requires.iter().collect(),
    };
    under.into_iter().find_map(|r| {
        let stated = super::super::library::Stated::Written(r.fact.clone());
        let label = requires_label(r.line);
        place_on(&label, &stated, states, defined, known, library)
    })
}

/// Where the line `stated`, named `line`, says what `states` accepts, read
/// with the defines `defined` written out: a sentence, a part of one, a
/// "for all" read at a block's letter, the line's sentences together, the
/// equation between two terms of a chain it writes, or what it implies.
/// Counted as the page writes them: the line's sentences by their place,
/// then each "for all" of it read at a block's letter, in order, past the
/// line's own.
fn place_on(
    line: &str,
    stated: &super::super::library::Stated,
    states: &dyn Fn(&Node, &Unfolds) -> bool,
    defined: &Definitions,
    known: &Known,
    library: &Library,
) -> Option<FirstAt> {
    let says = known.says(stated);
    let own = known.sentence_count(stated);
    let unfolds = Unfolds {
        defines: defined.clone(),
    };
    let sentences = says.iter().filter_map(|s| match s.from {
        SaidFrom::Sentence(k) => Some((k, s)),
        _ => None,
    });
    let at = says
        .iter()
        .filter(|s| matches!(s.from, SaidFrom::AtLetter { part: None, .. }))
        .enumerate()
        .map(|(k, s)| (own + k, s));
    let said: Vec<(usize, &super::super::library::Said)> =
        sentences.chain(at).collect();
    line_states(states, &unfolds, line, &said, library)
        .or_else(|| {
            // The equation between two terms of a chain the line writes,
            // x² = 0 of x² = y = 0 (`FirstAt::pair`).
            says.iter()
                .filter(|s| matches!(s.from, SaidFrom::Pair { .. }))
                .find(|s| states(&s.written, &unfolds))
                .and_then(|s| placed(line, s, &says, own))
        })
        .or_else(|| {
            // What the line implies, where it writes nothing that states
            // the fact.
            says.iter()
                .filter(|s| s.implied.is_some())
                .find(|s| states(&s.written, &unfolds))
                .and_then(|s| placed(line, s, &says, own))
        })
}

/// Where each `restate` step's claim of one sentence, and each requires line
/// reasoned from lines alone, stands in a line it names
/// (`CheckedTheorem::restated`): a sentence, a part of one, a "for all"
/// read at a block's letter, or what a line implies (`fact_at`). By the
/// line of the justification; one no line it names states, a fact only the
/// lines together give, is left out.
pub fn restatements(
    thm: &Theorem,
    library: &Library,
    known: &Known,
) -> IndexMap<usize, Restated> {
    let mut out = IndexMap::new();
    // A let that says no kind, and an `assume` of the statement, are read
    // as the step each would be, and their requires lines are that step's;
    // a let with a reason is below.
    let lets: Vec<Step> = lines_read_as_steps(thm, known)
        .into_iter()
        .filter(|s| read_whole(thm, s))
        .collect();
    for step in thm.steps.iter().chain(&lets) {
        if step.just.head.is(Method::Restate) && step.claim.sentences().len() == 1 {
            if let Some(found) =
                restated_at(step, &step.just.refs, &step.claim, known, library)
            {
                out.insert(step.just.line, stated(found));
            }
        }
        // A requires line of a letter the claim says "for all" of, which no
        // line states at that letter: where a line states it under the
        // claim's "for all", g′(x) ≠ 0 of "for all x ∈ D" from H11 "for all
        // x ∈ D, g′(x) ≠ 0", that line, the fact said of every member.
        let claimed = step
            .claim
            .sentences()
            .first()
            .and_then(|s| known.read_as_written(s));
        for req in step.requires.iter().filter(|r| r.is_lines()) {
            if let Some(found) =
                restated_at(step, req.lines(), &req.fact, known, library)
            {
                out.insert(req.line, stated(found));
                continue;
            }
            let Some(fact) = known.whole_as_written(&req.fact) else {
                continue;
            };
            let under_claim = claimed.as_ref().filter(|claim| {
                citing::speaks_of_claim_letter(claim, &fact, &library.ctx.binders)
            });
            if let Some(claim) = under_claim {
                let under = citing::under_claim_binders(claim, &fact);
                if let Some(at) =
                    fact_at(step, req.lines(), None, &under, known, library)
                {
                    let meeting = known
                        .alike_how(&under, &at.written)
                        .filter(|m| !m.carries_nothing());
                    out.insert(
                        req.line,
                        Restated::UnderClaim {
                            at,
                            meeting,
                            part: None,
                        },
                    );
                    continue;
                }
                if let Some((at, part)) =
                    part_under_claim(step, req.lines(), &under, known, library)
                {
                    out.insert(
                        req.line,
                        Restated::UnderClaim {
                            at,
                            meeting: None,
                            part: Some(part),
                        },
                    );
                    continue;
                }
            }
            if let Some(found) = narrowed_at(step, req, &fact, known, library) {
                out.insert(req.line, found);
                continue;
            }
            if let Some(by) = lines_give(step, req, &fact, known, library) {
                out.insert(req.line, Restated::Lines(by));
            }
        }
    }
    // The reason under a define that says a kind, read as the requires line
    // it is checked as, under the step after the define
    // (`citations::check_kinds`, `Reason::under`), by its reason's line.
    for d in &thm.defines {
        let Ok(Some(kinded)) = d.kinded(&thm.path, &known.env.g.members) else {
            continue;
        };
        let (Some(after), Some(reason)) = (thm.step_after(d.line), d.reason.as_ref())
        else {
            continue;
        };
        let under = reason.under(d, after, kinded.shown.fact.clone());
        // The let's own requires lines that name lines alone, each where a
        // line states it, as a step's are.
        let own = under.requires.len().saturating_sub(1);
        for r in under.requires[..own].iter().filter(|r| r.is_lines()) {
            if let Some(found) = restated_at(&under, r.lines(), &r.fact, known, library)
            {
                out.insert(r.line, stated(found));
            }
        }
        let Some(req) = under.requires.last().filter(|r| r.is_lines()) else {
            continue;
        };
        let Ok(by) = &req.by else {
            continue;
        };
        if let Some(found) = restated_at(&under, req.lines(), &req.fact, known, library)
        {
            out.insert(by.line, stated(found));
        }
    }
    out
}

/// How the lines give each sentence of a `restate` step of several
/// (`CheckedTheorem::restated_sentences`).
pub fn restated_sentences(
    thm: &Theorem,
    library: &Library,
    known: &Known,
) -> IndexMap<usize, Vec<Option<Restated>>> {
    let mut out = IndexMap::new();
    for step in &thm.steps {
        let sentences = step.claim.sentences();
        if !step.just.head.is(Method::Restate) || sentences.len() < 2 {
            continue;
        }
        let each = sentences
            .iter()
            .map(|s| {
                let said = known.read_as_written(s)?;
                restated_node_at(step, &step.just.refs, &said, known, library)
                    .map(stated)
            })
            .collect();
        out.insert(step.just.line, each);
    }
    out
}

/// A line stating a restatement (`Restated::Stated`), with how it met it
/// where not as written.
fn stated((at, meeting): (FirstAt, Option<Meeting>)) -> Restated {
    Restated::Stated {
        at,
        meeting: meeting.filter(|m| !m.carries_nothing()),
    }
}

/// Where a line a requires line names says its "for all" over a set that
/// holds the requires line's (`narrowed_of`), the body the same once read
/// over the wider set: the line's place and the two sets
/// (`Restated::Narrowed`). None where no line does.
fn narrowed_at(
    step: &Step,
    req: &Requires,
    fact: &Node,
    known: &Known,
    library: &Library,
) -> Option<Restated> {
    let ctx = &library.ctx;
    let asked = fact.clone();
    let scope = known.scope(step);
    let unfolds = known.unfolds_citing(req.lines());
    req.lines().iter().find_map(|r| {
        let stated = scope.get(r)?;
        let says = known.says(stated);
        let own = known.sentence_count(stated);
        says.iter().find_map(|s| {
            let narrowed = narrowed_of(&asked, &s.written, ctx)?;
            // The asked "for all" over the line's set is the line's.
            let [letter, _, body] = asked.children() else {
                return None;
            };
            let widened = asked.with_children(vec![
                letter.clone(),
                narrowed.from.clone(),
                body.clone(),
            ]);
            known.alike_through(&widened, &s.written, Some(&unfolds))?;
            let at = placed(r, s, &says, own)?;
            Some(Restated::Narrowed { at, narrowed })
        })
    })
}

/// What supplies the fact of a requires line reasoned from lines that no one
/// of them states (`CheckedTheorem::restated_by`): what the lines it names
/// give together, a function's value in its codomain from its type and its
/// argument's membership, before the said-once walk, since the requires line
/// is reasoned from them (`Suppliers::derived`, `Suppliers::by`). None where
/// nothing supplies it.
fn lines_give(
    step: &Step,
    req: &Requires,
    fact: &Node,
    known: &Known,
    library: &Library,
) -> Option<SuppliedBy> {
    let suppliers =
        Suppliers::new(step, req.lines(), None, Some(req.line), known, library);
    let by = suppliers
        .derived(fact)
        .unwrap_or_else(|| suppliers.by(fact));
    (!matches!(by, SuppliedBy::Unstated)).then_some(by)
}

/// Where a line `refs` names says `under`, a fact under the claim's "for
/// all", as one part of the body of its own "for all" over the same set:
/// `for all x ∈ ℚ, s(x) ∈ ℕ₀` of line 4 "for all x ∈ ℚ, s(x) ∈ ℕ₀ and
/// numer(x) = (1 − 2·s(x))·|numer(x)|". The sentence, and the part.
fn part_under_claim(
    step: &Step,
    refs: &[String],
    under: &Node,
    known: &Known,
    library: &Library,
) -> Option<(FirstAt, BodyPart)> {
    let (FOR_ALL, [letter, set, fact]) = (under.notation(), under.children()) else {
        return None;
    };
    let scope = known.scope(step);
    let unfolds = known.unfolds_citing(refs);
    refs.iter().find_map(|r| {
        let stated = scope.get(r)?;
        let says = known.says(stated);
        let own = known.sentence_count(stated);
        says.iter()
            .filter(|s| matches!(s.from, SaidFrom::Sentence(_)))
            .find_map(|s| {
                let (FOR_ALL, [bound, over, body]) =
                    (s.written.notation(), s.written.children())
                else {
                    return None;
                };
                if !states_through(over, set, Some(&unfolds), library) {
                    return None;
                }
                let put = Binding::from([(bound.text(), letter.clone())]);
                let body = substitute_apart(body, &put, &library.ctx);
                let parts = citing::conjuncts(&body, library);
                let part = parts
                    .iter()
                    .position(|p| states_through(p, fact, Some(&unfolds), library))?;
                let at = placed(r, s, &says, own)?;
                Some((
                    at,
                    BodyPart {
                        part,
                        of: parts.len(),
                    },
                ))
            })
    })
}

/// Where `said`, a restatement, stands among the lines `refs` names
/// (`fact_at`), and how the line as written met it (`Known::alike_how`).
/// The fact is read in the standard order, as the lines it is sought among
/// are (`states_through`): `k ≥ 1` as `1 ≤ k`.
pub(super) fn restated_at(
    step: &Step,
    refs: &[String],
    said: &Written,
    known: &Known,
    library: &Library,
) -> Option<(FirstAt, Option<Meeting>)> {
    let written = known.whole_as_written(said)?;
    restated_node_at(step, refs, &written, known, library)
}

/// How `step`'s claim would be met as `restate` of the lines it cites, as
/// `restatements` records a restate step's.
pub fn restated_by(step: &Step, known: &Known, library: &Library) -> Option<Restated> {
    restated_at(step, &step.just.refs, &step.claim, known, library).map(stated)
}

/// `restated_at` of a restatement read, `written`.
fn restated_node_at(
    step: &Step,
    refs: &[String],
    written: &Node,
    known: &Known,
    library: &Library,
) -> Option<(FirstAt, Option<Meeting>)> {
    let fact = written.clone();
    let at = fact_at(step, refs, None, &fact, known, library)?;
    // The fact as the requires line writes it met with the line's part as
    // the page writes it, a define the line cites read out where the two
    // differ: `a + 1 ≠ 0` meets `0 ≠ e` turned, e read as a + 1.
    let unfolds = Unfolds {
        defines: (*known.citing_item(refs, None)).clone(),
    };
    let meeting = known.alike_through(written, &at.written, Some(&unfolds));
    Some((at, meeting))
}

/// Where `fact`, a membership the page says once, stands among the lines
/// in scope at `step` that introduce a letter (`SYNTAX.md`, a membership is
/// said once): a `let`, or an `obtain` above the step in a block around it,
/// as `library::introducing` reads them; the line itself, or what it
/// implies, `n > 0` of `let n ∈ ℕ`. None where no such line states it.
pub(super) fn said_once_at(
    step: &Step,
    item: Option<&str>,
    fact: &Node,
    unfolds: Option<&Unfolds>,
    known: &Known,
    library: &Library,
) -> Option<FirstAt> {
    let scope = known.scope(step);
    let mut lines: Vec<String> = scope
        .iter()
        .filter(|(_, stated)| {
            // A letter's `let`, or a naming `let` that says what kind of
            // number its name is.
            matches!(
                stated,
                super::super::library::Stated::Introduced(_)
                    | super::super::library::Stated::Kind { .. }
            )
        })
        .map(|(label, _)| label.clone())
        .collect();
    lines.extend(
        known
            .thm
            .steps
            .iter()
            .filter(|o| o.just.head.is(Method::Obtain) && o.line < step.line)
            .filter(|o| o.number.parent().contains(&step.number))
            .filter_map(|o| o.number.number().map(|n| n.to_string()))
            .filter(|n| scope.contains_key(n)),
    );
    // A line in another case of the same "cases" is in no reach of the
    // step, 3.1's m ∈ ℕ of the first case for a step of the second.
    lines.retain(|n| known.in_reach(n, step));
    fact_at_through(step, &lines, item, fact, unfolds, known, library)
}

/// Whether `said`, read in the standard order, states `fact`, a define of
/// `unfolds` read out where the two differ and one asks for what it names
/// (`matching::Reading`).
pub(super) fn states_through(
    said: &Node,
    fact: &Node,
    unfolds: Option<&Unfolds>,
    library: &Library,
) -> bool {
    let ctx = &library.ctx;
    let none = IndexMap::new();
    let reading = match unfolds {
        Some(u) => matching::Reading::with(ctx, u),
        None => matching::Reading::plain(ctx),
    };
    alike(said, fact, reading, &none, &none)
}

/// Where `s`, one of the things the line `line` says (`says`, of a line
/// writing `own` sentences), stands as `FirstAt` counts it: a sentence, a
/// part of one, the sentences together, a chain's equation between two of
/// its terms (`FirstAt::pair`), or a "for all" read at a block's letter
/// past the line's own; or what one of those implies. None for a subset's
/// members, or a part of a "for all" read at a letter.
pub(in crate::checker) fn placed(
    line: &str,
    s: &super::super::library::Said,
    says: &[super::super::library::Said],
    own: usize,
) -> Option<FirstAt> {
    let (from, implied) = match (s.from, s.implied) {
        (SaidFrom::Implied(_), Some(i)) => (i.source, Some(i.rule)),
        (SaidFrom::Implied(_), None) => return None,
        (from, _) => (from, None),
    };
    let mut pair = None;
    let (sentence, part) = match from {
        SaidFrom::Whole => (None, None),
        SaidFrom::Sentence(k) => (Some(k), None),
        SaidFrom::Part { sentence, part }
        | SaidFrom::PartAtLetter { sentence, part } => (Some(sentence), Some(part)),
        // The equation between two terms of the chain the sentence is.
        SaidFrom::Pair { sentence, from, to } => {
            pair = Some(ChainTerms { from, to });
            (Some(sentence), None)
        }
        // A "for all" read at a block's letter, numbered past the line's own
        // sentences in the order read; a part of one, that reading's part.
        SaidFrom::AtLetter { sentence, part } => {
            let whole = SaidFrom::AtLetter {
                sentence,
                part: None,
            };
            let reading = says
                .iter()
                .filter(|o| matches!(o.from, SaidFrom::AtLetter { part: None, .. }))
                .position(|o| o.from == whole)?;
            (Some(own + reading), part)
        }
        SaidFrom::Implied(_) | SaidFrom::Members(_) => return None,
    };
    let implying = implied
        .and_then(|_| says.iter().find(|o| o.from == from && o.implied.is_none()))
        .map(|o| Box::new(o.written.clone()));
    Some(FirstAt {
        line: line.to_string(),
        sentence,
        part,
        at_letter: matches!(from, SaidFrom::PartAtLetter { .. }),
        written: s.written.clone(),
        implied,
        implying,
        pair,
    })
}

/// Where the line `line`, whose sentences read as `said`, says what `states`
/// accepts, each sentence by its place (`FirstAt::sentence`), with what the
/// page writes there.
pub(super) fn line_states(
    states: &dyn Fn(&Node, &Unfolds) -> bool,
    unfolds: &Unfolds,
    line: &str,
    said: &[(usize, &super::super::library::Said)],
    library: &Library,
) -> Option<FirstAt> {
    let at = |sentence, part, written| FirstAt {
        line: line.to_string(),
        sentence,
        part,
        at_letter: false,
        written,
        implied: None,
        implying: None,
        pair: None,
    };
    for &(i, s) in said {
        if states(&s.written, unfolds) {
            return Some(at(Some(i), None, s.written.clone()));
        }
        // Counted as written.
        if let Some(j) = conjuncts(&s.written, library)
            .iter()
            .position(|c| states(c, unfolds))
        {
            let written = conjuncts(&s.written, library)
                .get(j)
                .cloned()
                .unwrap_or_else(|| s.written.clone());
            return Some(at(Some(i), Some(j), written));
        }
    }
    let whole = conjoined(
        library.env.g,
        said.iter().map(|(_, s)| s.written.clone()).collect(),
    )?;
    let written = conjoined(
        library.env.g,
        said.iter().map(|(_, s)| s.written.clone()).collect(),
    )?;
    states(&whole, unfolds).then(|| at(None, None, written))
}

/// Each function-type `let` line of the item, `f : X → Y`, and what a
/// finite group's `let` line says, `G is finite`, as a fact the citation
/// supplies, after the group's hypotheses: the group leaves them out
/// (`Library::function_types`, `Library::group_assertion_lines`), and a
/// backend that states them as hypotheses, Lean's `Set.MapsTo f X Y` and
/// `(Set.univ : Set G).Finite`, finds where each stands by its place.
pub(super) fn typed_supplying(item: &str, library: &Library) -> Vec<Supplying> {
    library
        .function_type_lines(item)
        .into_iter()
        .chain(library.group_assertion_lines(item))
        .map(|w| Supplying {
            want: w.tree,
            fact: None,
            at: Some(w.at),
        })
        .collect()
}

/// Each hypothesis of `item` that names a thing of a kind
/// (`Library::kind_lines`), with the line in scope at `step` that
/// introduces the citation's value for its letter (`KindSaid::line`): the
/// last `let` or `obtain` in reach whose names hold it, as a later
/// introduction stands over an earlier one.
pub(super) fn kinds_said(
    step: &Step,
    item: &str,
    binding: &Binding,
    known: &Known,
    library: &Library,
) -> Vec<KindSaid> {
    let scope = known.scope(step);
    library
        .kind_lines(item)
        .into_iter()
        .map(|kind| {
            let value = binding
                .get(kind.letter.as_str())
                .filter(|v| v.is_name())
                .map(|v| v.text().to_string());
            let line = value.and_then(|v| {
                let lets = scope.iter().filter_map(|(label, stated)| match stated {
                    super::super::library::Stated::Introduced(i)
                        if i.names().contains(&v) =>
                    {
                        Some(label.clone())
                    }
                    _ => None,
                });
                let obtains = known
                    .thm
                    .steps
                    .iter()
                    .filter(|o| o.just.head.is(Method::Obtain) && o.line < step.line)
                    .filter(|o| o.just.obtained.contains(&v))
                    .filter_map(|o| o.number.number().map(|n| n.to_string()));
                lets.chain(obtains)
                    .filter(|label| known.in_reach(label, step))
                    .last()
            });
            KindSaid {
                at: kind.at,
                letter: kind.letter,
                line,
            }
        })
        .collect()
}

/// What supplies each hypothesis of the group `taken` takes, in the group's
/// order (`Cited::supplied`): the fact the search took for it, placed among
/// the lines `refs` names, or among the step's requires lines the citation
/// reads: all of them for the step's own, those above it for a citation on
/// the line `below` (`Step::requires_above`). A hypothesis the search took
/// no fact for, one the citation's values make true, is placed where a line
/// states it at those values (`binding`) all the same, since a backend that
/// cannot work it out takes that line. A "there is" no line states whole is
/// supplied at the witnesses the search gave its letters (`bound`), each
/// with where its membership stands (`Supplied::witnesses`).
#[allow(clippy::too_many_arguments)]
pub(super) fn supplied_at(
    step: &Step,
    refs: &[String],
    item: Option<&str>,
    supplying: Vec<Supplying>,
    values: Values,
    below: Option<usize>,
    known: &Known,
    library: &Library,
) -> Vec<Supplied> {
    let Values { binding, bound } = values;
    let ctx = &library.ctx;
    let suppliers = Suppliers::new(step, refs, item, below, known, library);
    supplying
        .into_iter()
        .map(|Supplying { want, fact, at }| {
            // The hypothesis at the citation's values, where the fact the
            // search took is alike it: the search takes `1·(m + 1) ∈ ℕ₀` for
            // `m + 1 ∈ ℕ₀`, which `alike` reads the same, and what supplies
            // it is looked for as the citation writes it.
            let at_values = substitute_apart(&want, binding, ctx);
            let none = IndexMap::new();
            let fact = match fact {
                Some(f) if !alike(&f, &at_values, ctx, &none, &none) => f,
                _ => at_values,
            };
            let by = match suppliers.by(&fact) {
                SuppliedBy::Unstated => {
                    // A rule's type is held as `terms_unsaid` accepts it: by a
                    // line saying its term at every point, and where none
                    // does, by the one membership rule.
                    let typed_at = substitute_apart(&want, binding, ctx);
                    if let Some(by) = rule_said_pointwise(&typed_at, known, &suppliers)
                    {
                        by
                    } else if let Some(rule) =
                        rule_typed(&typed_at, step, known, library, &suppliers)
                    {
                        SuppliedBy::Pointwise(rule)
                    } else if let Some(rule) =
                        rule_matrix_typed(&typed_at, step, known, library, &suppliers)
                    {
                        SuppliedBy::MatrixPointwise(rule)
                    } else {
                        typed_on_a_set(
                            &typed_at, step, below, known, library, &suppliers,
                        )
                        .unwrap_or(SuppliedBy::Unstated)
                    }
                }
                by => by,
            };
            // The hypothesis as the citation asks it, a property given read
            // as its body where it is applied (`filled`), as a conclusion's
            // meeting reads it, met with the line as the line writes it.
            let asked = filled(&want, binding, ctx);
            let narrowed = narrowed_of(&asked, &fact, ctx);
            let met = suppliers.met(&asked, &by, narrowed.as_ref());
            let (meeting, met_trees) = match met {
                Some(met) => (Some(met.meeting), Some(met.trees)),
                None => (None, None),
            };
            let witnesses = match (bound, &meeting) {
                (Some(bound), None) => {
                    witnesses_in(&want, &by, binding, bound, &suppliers)
                }
                _ => Vec::new(),
            };
            Supplied {
                meeting,
                met_trees,
                narrowed,
                want,
                by,
                at,
                witnesses,
            }
        })
        .collect()
}

/// Why a function's type the citation's values give as a rule holds,
/// `t : {1, …, n + 1} → ℝ` of b ↦ 1/2^(b!): the rule's term in the
/// codomain at its letter, put in the domain, by the one membership rule
/// (`rule_term_shown`), from the facts the step reads out, with where the
/// line stands that puts a set that is no range inside the letter's system
/// (`Pointwise::within`). None for any other fact, or where the rule does
/// not show it, as where its term divides by its letter and a line must
/// say it (`terms_unsaid`).
fn rule_typed(
    fact: &Node,
    step: &Step,
    known: &Known,
    library: &Library,
    suppliers: &Suppliers,
) -> Option<Pointwise> {
    let (FUNCTION_TYPE, [rule, domain, codomain]) = (fact.notation(), fact.children())
    else {
        return None;
    };
    if rule.notation() != PROPERTY_OF {
        return None;
    }
    let [term] = rule.children() else {
        return None;
    };
    let at = PointOfASet {
        term,
        letter: &rule.text(),
        domain,
        codomain,
    };
    // The rule's term from what the citation holds, which a backend holds
    // there, besides numerals, the letter in its domain and the types in
    // scope: a fact the checker works out is no line a backend can name.
    let lines = held_at_citation(suppliers);
    let made = rule_term_shown(&at, step, &lines, known, library)?;
    let within = made.within.map(|inside| SubsetLine {
        system: inside.system,
        by: Box::new(suppliers.by(&inside.line)),
        line: inside.line,
    });
    Some(Pointwise {
        letter: rule.text().to_string(),
        term: term.clone(),
        domain: domain.clone(),
        system: made.system,
        shown: made.shown,
        within,
    })
}

/// Why a function's type the citation's values give as a rule into a set
/// of square matrices holds, `(k ↦ t^k·F(k)) : {0, …, n} → the n × n
/// matrices over ℂ`: the rule's term in the set at its letter, put in the
/// domain, by the matrix membership rule (`rule_matrix_held`), from what
/// the citation holds (`held_at_citation`). None for any other fact, or
/// where the rule does not hold the term.
fn rule_matrix_typed(
    fact: &Node,
    step: &Step,
    known: &Known,
    library: &Library,
    suppliers: &Suppliers,
) -> Option<MatrixPointwise> {
    let (FUNCTION_TYPE, [rule, domain, set]) = (fact.notation(), fact.children())
    else {
        return None;
    };
    if rule.notation() != PROPERTY_OF {
        return None;
    }
    let [term] = rule.children() else {
        return None;
    };
    let at = PointOfASet {
        term,
        letter: &rule.text(),
        domain,
        codomain: set,
    };
    let lines = held_at_citation(suppliers);
    rule_matrix_held(&at, step, &lines, known, library).then(|| MatrixPointwise {
        letter: rule.text().to_string(),
        term: term.clone(),
        domain: domain.clone(),
        set: set.clone(),
    })
}

/// A rule's type `(k ↦ e) : D → E` held by a line the step names saying e
/// at every point of a set holding D, `for all k ∈ {0, …, m}, C(m, k)·
/// x^((m + 1) − k)·y^k ∈ ℝ`, as `AskedType::said_pointwise` accepts it for
/// `terms_unsaid`: the line, and where it stands. None where no line says
/// it, or the fact is no rule's type.
fn rule_said_pointwise(
    fact: &Node,
    known: &Known,
    suppliers: &Suppliers,
) -> Option<SuppliedBy> {
    let (FUNCTION_TYPE, Some(rule)) = (fact.notation(), fact.children().first()) else {
        return None;
    };
    if rule.notation() != PROPERTY_OF {
        return None;
    }
    let asked = AskedType {
        asked: fact.clone(),
        open: BTreeSet::new(),
        filled: false,
        rule: None,
        itself: false,
    };
    let ctx = known.ctx;
    let line = held_at_citation(suppliers)
        .into_iter()
        .find(|f| asked.said_pointwise(f, ctx))?;
    let domain = fact.children().get(1)?;
    Some(SuppliedBy::DefinedValues {
        by: Box::new(suppliers.by(&line)),
        over: dropped_to_domain(&line, domain, ctx),
        values: line,
    })
}

/// The domain a "for all" line is asked over, where the line's set is it
/// only with identity elements dropped, {0, …, 0 + 1} for a line over
/// {0, …, 1} (`SuppliedBy::DefinedValues::over`). None where the set is
/// written as the domain, or is a number system holding it.
fn dropped_to_domain(line: &Node, domain: &Node, ctx: &Context) -> Option<Node> {
    let set = line.children().get(1)?;
    if set.notation() == NUMBER_SYSTEMS {
        return None;
    }
    let none = IndexMap::new();
    let met = matching::alike_how(set, domain, ctx, &none, &none)?;
    met.drops_identity().then(|| domain.clone())
}

/// The facts `check_defined_types` reads a citation's define types against,
/// by the line the citation is on (`below`), each as written: the step's
/// (`Known::parts`); a requires line's parts (`requires_parts`); a
/// calculation's row read as a step resting on its step's requires lines
/// (`check_link_reasons`).
fn defines_checked_facts(
    step: &Step,
    below: Option<usize>,
    known: &Known,
    library: &Library,
) -> Vec<Node> {
    let Some(line) = below else {
        return known.parts(step, library).facts.clone();
    };
    if let Some(req) = step.requires.iter().find(|r| r.line == line) {
        return requires_parts(step, req, &[], known, library)
            .map(|p| p.facts.clone())
            .unwrap_or_default();
    }
    let rows = chain_reasons(&step.just, &known.thm.path, known.rows_met());
    let Some(row) = rows.iter().find(|r| r.line == line) else {
        return Vec::new();
    };
    let Ok(by) = &row.by else {
        return Vec::new();
    };
    let mut as_step = reason_as_step(step, row, by);
    as_step.requires = step.requires.clone();
    known.parts(&as_step, library).facts.clone()
}

/// A page function's type the citation asks on a set, as the checker
/// accepts it. Of a function the page does not define: the type its `let`
/// line declares where that domain holds the asked one
/// (`declared_domain_holds`), and otherwise a line saying its values there
/// (`types_unstated`'s `values_said`). Of a define, by
/// `check_defined_types`' routes: a line typing it (`said`), and otherwise a
/// line saying its values (`values_said`). Each over the facts the check
/// reads (`defines_checked_facts`). None for any other fact, or where none
/// of these gives it.
fn typed_on_a_set(
    fact: &Node,
    step: &Step,
    below: Option<usize>,
    known: &Known,
    library: &Library,
    suppliers: &Suppliers,
) -> Option<SuppliedBy> {
    let (FUNCTION_TYPE, [function, ..]) = (fact.notation(), fact.children()) else {
        return None;
    };
    let defined = defined_functions(&proof::in_scope(known.thm, known.env.scopes))
        .iter()
        .any(|d| d.name == function.text().as_str());
    let facts = defines_checked_facts(step, below, known, library);
    if !defined {
        let declared: Vec<Node> = super::super::library::typed_in_scope(known, step)
            .into_iter()
            .filter(|d| {
                d.children()
                    .first()
                    .is_some_and(|g| g.text() == function.text())
            })
            .collect();
        if declared_holds(fact, &declared, known) {
            return declared_on_a_part(fact, declared, known, suppliers);
        }
    } else {
        let said: Vec<Node> = facts
            .iter()
            .filter(|f| {
                TYPING.contains(&f.notation())
                    && f.children()
                        .first()
                        .is_some_and(|g| g.text() == function.text())
            })
            .cloned()
            .collect();
        if let Some(by) = declared_on_a_part(fact, said, known, suppliers) {
            return Some(by);
        }
    }
    let values = values_fact(fact, &facts, library)?;
    match suppliers.by(values) {
        SuppliedBy::Unstated => None,
        by => Some(SuppliedBy::DefinedValues {
            over: fact
                .children()
                .get(1)
                .and_then(|domain| dropped_to_domain(values, domain, &library.ctx)),
            values: values.clone(),
            by: Box::new(by),
        }),
    }
}

/// Whether the types a function's `let` lines declare, `declared`, hold the
/// domain the citation asks, as `declared_domain_holds` reads it: there is
/// one, and each is on the same set or on a number system the asked range or
/// system lies inside.
fn declared_holds(fact: &Node, declared: &[Node], known: &Known) -> bool {
    let [_, domain, _] = fact.children() else {
        return false;
    };
    let inside = match domain.notation() {
        INTEGER_RANGE => citing::range_system(domain),
        NUMBER_SYSTEMS => System::of_sign(&domain.text()),
        _ => None,
    };
    !declared.is_empty()
        && declared.iter().all(|d| {
            let own = &d.children()[1];
            known.alike(own, domain)
                || system_named(own)
                    .zip(inside)
                    .is_some_and(|(own, asked)| asked.within(own))
        })
}

/// A page function's type the citation asks on a part of the domain one of
/// `types` gives it, `B : {1, …, p} → ℝ` of `B : ℕ → ℝ`: the type whose
/// domain holds the asked one, as `declared_domain_holds` reads it, a range
/// or a number system inside the declared system, its codomain the same or
/// a system the declared one is inside, ℝ of `B : ℤ → ℚ`, with where it
/// stands (`Suppliers::by`). None for any other fact, or where no such type
/// holds it or nothing places one.
fn declared_on_a_part(
    fact: &Node,
    types: Vec<Node>,
    known: &Known,
    suppliers: &Suppliers,
) -> Option<SuppliedBy> {
    let (FUNCTION_TYPE, [function, domain, codomain]) =
        (fact.notation(), fact.children())
    else {
        return None;
    };
    if !function.is_name() {
        return None;
    }
    let inside = match domain.notation() {
        INTEGER_RANGE => citing::range_system(domain),
        NUMBER_SYSTEMS => System::of_sign(&domain.text()),
        _ => None,
    }?;
    let valued_in = |own: &Node, asked: &Node| {
        known.alike(own, asked)
            || system_named(own)
                .zip(system_named(asked))
                .is_some_and(|(own, asked)| own.within(asked))
    };
    types
        .into_iter()
        .filter(|d| {
            d.children()
                .first()
                .is_some_and(|f| f.text() == function.text())
        })
        .find_map(|declared| {
            let [_, own_domain, own_codomain] = declared.children() else {
                return None;
            };
            let part = system_named(own_domain).is_some_and(|own| inside.within(own))
                && !known.alike(own_domain, domain);
            if !part || !valued_in(own_codomain, codomain) {
                return None;
            }
            let typed = match suppliers.by(&declared) {
                SuppliedBy::Unstated => return None,
                by => by,
            };
            Some(SuppliedBy::OnAPart {
                narrowed: Narrowed {
                    from: own_domain.clone(),
                    to: domain.clone(),
                },
                declared: declared.clone(),
                typed: Box::new(typed),
            })
        })
}

/// What the lines a step's reason cites write, and the step's requires
/// lines themselves, as written: the facts a backend holds at the step,
/// which are what the step may rest on (`RestsOn::steps`). The lines a
/// requires line cites are its own reason's and not the step's: a backend
/// holds the requires line's claim, proved from them, and not what else
/// they say. A rule's term is judged from these, by the check and the
/// record alike (`terms_unsaid`, `rule_typed`).
pub(super) fn cited_line_facts(step: &Step, known: &Known) -> Vec<Node> {
    let scope = known.scope(step);
    let mut out: Vec<Node> = step
        .requires
        .iter()
        .flat_map(|r| r.fact.sentences())
        .filter_map(|s| known.read_as_written(&s))
        .collect();
    for r in &step.just.refs {
        if let Some(stated) = scope.get(r) {
            out.extend(known.writes(stated));
        }
    }
    out
}

/// What a citation holds, as `cited_line_facts` gives a step's own: the
/// lines its `refs` name, and the requires lines it reads, all of the step's
/// for the step's own citation and those above it for one on the requires
/// line `below` (`Suppliers`), as written. A citation on a requires line
/// holds the lines that line cites, and the step's citation does not.
fn held_at_citation(suppliers: &Suppliers) -> Vec<Node> {
    let Suppliers {
        step,
        refs,
        below,
        known,
        ..
    } = suppliers;
    let read: Vec<&Requires> = match below {
        Some(line) => step.requires_under(*line).collect(),
        None => step.requires.iter().collect(),
    };
    let mut out: Vec<Node> = read
        .iter()
        .flat_map(|r| r.fact.sentences())
        .filter_map(|s| known.read_as_written(&s))
        .collect();
    let scope = known.scope(step);
    for r in refs.iter() {
        if let Some(stated) = scope.get(r) {
            out.extend(known.writes(stated));
        }
    }
    out
}

/// The values a citation supplies a hypothesis at, where it is a "there
/// is": what goes in `supplied_at`, the citation's values and, where a
/// "there is" was supplied, the witnesses (`Taken::bound`).
pub(super) struct Values<'b> {
    pub(super) binding: &'b Binding,
    /// The value the search gave each letter a hypothesis's "there is"
    /// binds; None where nothing supplied is a "there is" of the item's.
    pub(super) bound: Option<&'b Binding>,
}

/// Each letter of `want`'s "there is", outermost first, with its witness
/// in `bound` and where the witness's membership of the domain at the
/// values stands (`Supplied::witnesses`); empty for any other fact, or
/// where a letter has no witness. A "there is" with no body, "there is s ∈
/// S", has for its witness the member the line that supplies it, `by`,
/// says is in S, `a ∈ S`.
fn witnesses_in(
    want: &Node,
    by: &SuppliedBy,
    binding: &Binding,
    bound: &Binding,
    suppliers: &Suppliers,
) -> Vec<WitnessIn> {
    let library = suppliers.library;
    let ctx = &library.ctx;
    let mut at = binding.clone();
    let mut body = Some(want);
    let mut out = Vec::new();
    while let Some(node) = body.filter(|n| over_sets(n, library)) {
        let (letter, domain, inner) = match node.children() {
            [letter, domain, inner] => (letter, domain, Some(inner)),
            [letter, domain] => (letter, domain, None),
            _ => break,
        };
        let stated_member = || match by {
            SuppliedBy::Line(at) | SuppliedBy::SaidOnce(at) if inner.is_none() => {
                match (at.written.notation(), at.written.children()) {
                    (MEMBERSHIP, [member, _]) => Some(member.clone()),
                    _ => None,
                }
            }
            _ => None,
        };
        // A bodiless "there is" takes the member its line states: the
        // search's `bound` also holds what a conclusion's own binder of the
        // same letter met, the s of "for all s ∈ S".
        let Some(value) =
            stated_member().or_else(|| bound.get(&letter.text()).cloned())
        else {
            return Vec::new();
        };
        let domain = substitute_apart(domain, &at, ctx);
        let member = standard(&bound_in(&value, &domain, library.env.g), ctx);
        out.push(WitnessIn {
            letter: letter.text().to_string(),
            member: suppliers.by(&member),
            said: member,
            value: value.clone(),
        });
        at.insert(letter.text(), value);
        body = inner;
    }
    out
}
