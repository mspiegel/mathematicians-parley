//! What a `group algebra` step holds by, and what it asks
//! (`METHODS.md`, group algebra).

use std::iter;

use indexmap::IndexMap;

use super::closures::{ClosureClaim, ClosureRead};
use super::relations::order_fact;
use super::relations::polynomial_node;
use crate::checker::library::{Known, Stated};
use crate::checker::record::{EquationUsed, GroupMade};
use crate::checker::Report;
use crate::citing::Library;
use crate::corpus::proof::{Method, Step, Theorem};
use crate::formula::node::walk;
use crate::formula::page;
use crate::formula::symbol::Symbol;
use crate::formula::{Grammar, Node};
use crate::matching;
use crate::methods::field;
use crate::methods::group_algebra::{
    self, group_of, Power, Reader, Sides, Used, Verdict,
};
use crate::methods::ring_algebra::ring_of;
use crate::methods::terms::{term_of_node, Targets};
use crate::notations::{
    EQUALITY, GROUP_INVERSE, GROUP_OPERATION, GROUP_POWER, MEMBERSHIP,
};
use crate::term::{FloatLabels, Rpn};

/// An equation a cited line says between elements of the claim's group, or
/// of its ring, with its sides as `S` reads them.
pub(super) struct Cited<S> {
    /// The page's line it is of, as `ClosureRead::line_of` counts them.
    pub(super) line: usize,
    /// The equation as the page writes it.
    pub(super) said: Node,
    /// The equation with its identity elements dropped, as it is decided.
    pub(super) bare: Node,
    pub(super) sides: S,
}

/// Each equation the lines of `read` say that `sides` reads, in order.
pub(super) fn equations_cited<S>(
    read: &ClosureRead,
    known: &Known,
    sides: impl Fn(&Node) -> Option<S>,
) -> Vec<Cited<S>> {
    let mut cited = Vec::new();
    for (said, &line) in read.lines.iter().zip(&read.line_of) {
        for fact in known.conjuncts(said) {
            let links = page::chain_links(known.env.g, &fact)
                .unwrap_or_else(|| vec![fact.clone()]);
            for link in links {
                let bare = matching::bare(&link, known.ctx);
                if let Some(sides) = sides(&bare) {
                    cited.push(Cited {
                        line,
                        said: link,
                        bare,
                        sides,
                    });
                }
            }
        }
    }
    cited
}

/// A `group algebra` claim read and decided.
struct Decided {
    /// The claim and its lines with their identity elements dropped, as
    /// they are decided: p(1 + 0) is p(1).
    bare: ClosureRead,
    group: Symbol,
    identity: String,
    cited: Vec<Cited<Sides>>,
    verdict: Verdict,
}

/// A `group algebra` claim that is no equation the method decides, or its
/// decision.
enum Asked {
    /// It is not an equation between two elements of one group.
    NoEquation,
    Decided(Box<Decided>),
}

/// The decision of one claim; None where the claim does not read, which
/// `check_formulas` reports.
fn asked(at: &ClosureClaim, known: &Known, targets: &Targets) -> Option<Asked> {
    let read = at.read(known, targets, false)?;
    let bare = read.bare(known);
    let (EQUALITY, [left, right]) = (bare.claimed.notation(), bare.claimed.children())
    else {
        return Some(Asked::NoEquation);
    };
    let of = group_of(left).filter(|g| group_of(right) == Some(*g));
    let line = of.and_then(|g| {
        known
            .groups_in_reach(at.step)
            .into_iter()
            .find(|l| l.group == g.as_str())
    });
    let (Some(group), Some(line)) = (of, line) else {
        return Some(Asked::NoEquation);
    };
    let reader = Reader {
        targets,
        identity: &line.identity,
    };
    let sides = |equation: &Node| match (equation.notation(), equation.children()) {
        (EQUALITY, [a, b]) if group_of(a) == of && group_of(b) == of => Some(Sides {
            left: reader.word(a),
            right: reader.word(b),
        }),
        _ => None,
    };
    let claim = sides(&bare.claimed)?;
    let cited = equations_cited(&read, known, sides);
    let equations: Vec<Sides> = cited.iter().map(|c| c.sides.clone()).collect();
    let verdict = group_algebra::decide(&claim, &equations);
    Some(Asked::Decided(Box::new(Decided {
        bare,
        group,
        identity: line.identity,
        cited,
        verdict,
    })))
}

/// What an equation is that `group algebra` or `ring algebra` decides, and
/// which of them does, as a refusal of another method says it after the
/// step's claim; None of a claim that is neither's.
pub(super) fn decided_elsewhere(step: &Step, known: &Known) -> Option<String> {
    let said = known.whole_as_written(&step.claim)?;
    decided_by_elements(&said)
}

/// `decided_elsewhere`, of a claim read.
pub(super) fn decided_by_elements(said: &Node) -> Option<String> {
    let (EQUALITY, sides) = (said.notation(), said.children()) else {
        return None;
    };
    if let Some(group) = sides.iter().find_map(ring_of) {
        return Some(format!(
            "is an equation between elements of 𝔽₂[{group}], which ring algebra decides"
        ));
    }
    sides.iter().any(|side| group_of(side).is_some()).then(|| {
        "is an equation between elements of a group, which group algebra decides"
            .to_string()
    })
}

/// A word as the page writes it: the powers left to right, a first power
/// the element alone and a power of −1 its inverse. None for the empty word,
/// and where an exponent holds what the step does not write.
fn word_node(
    word: &[Power],
    exponents: &IndexMap<Rpn, Node>,
    g: &Grammar,
) -> Option<Node> {
    word.iter()
        .map(|p| power_node(p, exponents, g))
        .collect::<Option<Vec<Node>>>()?
        .into_iter()
        .reduce(|a, b| page::made_by_name(g, GROUP_OPERATION, vec![a, b]))
}

/// A power as the page writes it, as `word_node`.
pub(super) fn power_node(
    p: &Power,
    exponents: &IndexMap<Rpn, Node>,
    g: &Grammar,
) -> Option<Node> {
    if p.exponent == field::one() {
        return Some(p.base.clone());
    }
    if p.exponent == field::constant(field::q(-1)) {
        return Some(page::made_by_name(g, GROUP_INVERSE, vec![p.base.clone()]));
    }
    let exponent = polynomial_node(&p.exponent, exponents, g)?;
    let power = vec![p.base.clone(), exponent];
    Some(page::made_by_name(g, GROUP_POWER, power))
}

/// How a `group algebra` claim is made (`CheckedTheorem::combinations`);
/// None where it does not hold by the method.
pub(super) fn group_made(
    thm: &Theorem,
    at: &ClosureClaim,
    known: &Known,
    library: &Library,
) -> Option<GroupMade> {
    match asked(at, known, &library.targets)? {
        Asked::Decided(decided) => made_as_decided(thm, at, &decided, known, library),
        Asked::NoEquation => None,
    }
}

/// `group_made` of a claim decided. None of one that holds is a step the
/// checker cannot say the proof of, which `check_group_algebra_holds`
/// reports.
fn made_as_decided(
    thm: &Theorem,
    at: &ClosureClaim,
    decided: &Decided,
    known: &Known,
    library: &Library,
) -> Option<GroupMade> {
    let used = match &decided.verdict {
        Verdict::Fails => return None,
        Verdict::Identity => None,
        Verdict::By(used) => {
            Some(equation_used(thm, at, decided, used, known, library)?)
        }
    };
    Some(GroupMade {
        group: decided.group,
        identity: decided.identity.clone(),
        used,
    })
}

/// The cited equation a claim is made by, as the record says it.
fn equation_used(
    thm: &Theorem,
    at: &ClosureClaim,
    decided: &Decided,
    used: &Used,
    known: &Known,
    library: &Library,
) -> Option<EquationUsed> {
    let labels = FloatLabels::new(IndexMap::new());
    let equation = &decided.cited[used.cited];
    let mut exponents: IndexMap<Rpn, Node> = IndexMap::new();
    for part in walk(&[decided.bare.claimed.clone(), equation.bare.clone()]) {
        let atom = term_of_node(&part, &library.targets).rpn(&labels);
        exponents.entry(atom).or_insert(part);
    }
    let g = known.env.g;
    let written = |word: &[Power]| match word.is_empty() {
        true => Some(None),
        false => word_node(word, &exponents, g).map(Some),
    };
    let [left, right] = equation.said.children() else {
        return None;
    };
    Some(EquationUsed {
        fact: order_fact(thm, at, equation.line, &equation.said, known, library)?,
        left: left.clone(),
        right: right.clone(),
        turned: used.turned,
        before: written(&used.before)?,
        after: written(&used.after)?,
    })
}

/// Each `group algebra` step holds: its two sides are one product, or are
/// made one by an equation it cites; and each element it does not take
/// apart is said to be in the group.
pub fn check_group_algebra_holds(
    report: &mut Report,
    thm: &Theorem,
    known: &Known,
    library: &Library,
) {
    for step in &thm.steps {
        if !step.just.head.is(Method::GroupAlgebra) {
            continue;
        }
        let at = ClosureClaim::step(step);
        match asked(&at, known, &library.targets) {
            None => report.undecided(&thm.path, Method::GroupAlgebra, step),
            Some(Asked::NoEquation) => {
                let said = decided_elsewhere(step, known).unwrap_or_else(|| {
                    "is no equation between two elements of a group, which is what group algebra decides".to_string()
                });
                report.say(&thm.path, at.line, format!("{} {said}", at.claim));
            }
            Some(Asked::Decided(decided)) => {
                let said = refused(&at, &decided, known).or_else(|| {
                    let made = made_as_decided(thm, &at, &decided, known, library);
                    made.is_none()
                        .then(|| unrecorded(&at, Method::GroupAlgebra))
                });
                if let Some(said) = said {
                    report.say(&thm.path, at.line, at.said(said));
                }
            }
        }
    }
}

/// What a step is told whose claim holds by `method` in a way the record has
/// no words for, so that neither backend could write its proof.
pub(super) fn unrecorded(at: &ClosureClaim, method: Method) -> String {
    format!(
        "{} holds by {}, and the checker cannot write how: what {} multiplies its lines by has no form on the page; it wants smaller steps",
        at.claim,
        method.as_str(),
        at.step.called()
    )
}

/// Why a claim read and decided is refused; None where it holds as cited.
fn refused(at: &ClosureClaim, decided: &Decided, known: &Known) -> Option<String> {
    let step = at.step.called();
    let used = match &decided.verdict {
        Verdict::Fails => {
            return Some(match decided.cited.is_empty() {
                true => format!(
                    "the two sides of {} do not come to one product, and {step} cites no equation that makes them one",
                    at.claim
                ),
                false => format!(
                    "the two sides of {} do not come to one product, nor are they made one by an equation {step} cites, multiplied on the left and the right and used once",
                    at.claim
                ),
            })
        }
        Verdict::Identity => None,
        Verdict::By(used) => Some(&decided.cited[used.cited]),
    };
    if let Some(one) = used {
        let [a, b] = one.bare.children() else {
            return None;
        };
        let claimed = &decided.bare.claimed;
        let turned = claimed.with_children(vec![b.clone(), a.clone()]);
        if [&one.bare, &turned]
            .iter()
            .any(|n| n.by_shape() == claimed.by_shape())
        {
            if let Some(line) = at.refs.get(one.line) {
                return Some(format!(
                    "{step} says an equation {line} says, which is `restate {line}`, not group algebra"
                ));
            }
        }
    }
    let elements = elements(decided, used);
    let in_group = |set: &Node| set.is_name() && set.text() == decided.group;
    let said = memberships(at, &decided.bare, in_group, known);
    if let Some(element) = elements.iter().find(|e| {
        !said
            .iter()
            .any(|m| m.children()[0].by_shape() == e.by_shape())
    }) {
        return Some(format!(
            "nothing says {} ∈ {}, which {step} needs",
            known.print(element),
            decided.group
        ));
    }
    None
}

/// The elements the claim and the equation it uses write that the reading
/// does not take apart, once each.
fn elements(decided: &Decided, used: Option<&Cited<Sides>>) -> Vec<Node> {
    let mut out: Vec<Node> = Vec::new();
    let sides = iter::once(&decided.bare.claimed).chain(used.map(|c| &c.bare));
    for side in sides.flat_map(|equation| equation.children()) {
        written_elements(side, &decided.identity, &mut out);
    }
    out
}

pub(super) fn written_elements(node: &Node, identity: &str, out: &mut Vec<Node>) {
    match (node.notation(), node.children()) {
        (GROUP_OPERATION, [a, b]) => {
            written_elements(a, identity, out);
            written_elements(b, identity, out);
        }
        (GROUP_INVERSE, [a]) | (GROUP_POWER, [a, _]) => {
            written_elements(a, identity, out)
        }
        _ if node.is_name() && node.text() == identity => {}
        _ if out.iter().any(|o| o.by_shape() == node.by_shape()) => {}
        _ => out.push(node.clone()),
    }
}

/// Each membership in a set `of` holds of that the step may take: of a `let`
/// line in scope or a member the claim's own block lets, of a requires line,
/// or of a line it cites.
pub(super) fn memberships(
    at: &ClosureClaim,
    bare: &ClosureRead,
    of: impl Fn(&Node) -> bool,
    known: &Known,
) -> Vec<Node> {
    let mut out: Vec<Node> = Vec::new();
    for (key, stated) in known.scope(at.step).iter() {
        if matches!(stated, Stated::Introduced(_)) && known.in_reach(key, at.step) {
            out.extend(known.writes(stated));
        }
    }
    // What a `let` says of an x is not said of the x a claim says "for all"
    // of (`Known::member_letter`).
    if let Some(member) = known.member_letter(at.step) {
        out.retain(|said| !known.speaks_of(said, member));
    }
    for requires in &at.step.requires {
        let said = known.whole_as_written(&requires.fact);
        out.extend(said.map(|n| matching::bare(&n, known.ctx)));
    }
    for said in &bare.lines {
        out.extend(known.conjuncts(said));
    }
    out.retain(
        |n| matches!((n.notation(), n.children()), (MEMBERSHIP, [_, set]) if of(set)),
    );
    out
}
