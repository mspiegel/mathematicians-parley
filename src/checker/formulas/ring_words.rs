//! What a `ring algebra` step holds by, and what it asks
//! (`METHODS.md`, ring algebra).

use std::{iter, slice};

use indexmap::IndexMap;

use super::closures::{ClosureClaim, ClosureRead};
use super::group_words::{
    decided_elsewhere, equations_cited, memberships, power_node, unrecorded,
    written_elements, Cited,
};
use super::relations::order_fact;
use crate::checker::library::Known;
use crate::checker::record::{ElementMoved, EquationInRing, EquationUsed, RingMade};
use crate::checker::Report;
use crate::citing::{GroupLine, Library};
use crate::corpus::proof::{Method, Theorem};
use crate::formula::node::walk;
use crate::formula::page;
use crate::formula::symbol::Symbol;
use crate::formula::{Grammar, Node, Sort, Whole};
use crate::methods::group_algebra::{group_of, Power, Reader, Used};
use crate::methods::ring_algebra::{
    self, of_the_ring, ring_of, Move, Sides, SumReader, Verdict,
};
use crate::methods::terms::{term_of_node, Targets};
use crate::notations::{
    ELEMENT_IN_RING, EQUALITY, GROUP_INVERSE, GROUP_OPERATION, GROUP_POWER, GROUP_RING,
    RING_ONE, RING_PRODUCT, RING_SUM, RING_ZERO,
};
use crate::term::{FloatLabels, Rpn};

/// A `ring algebra` claim read and decided.
struct Decided {
    /// The claim and its lines with their identity elements dropped, as
    /// they are decided.
    bare: ClosureRead,
    group: Symbol,
    identity: String,
    cited: Vec<Cited<Sides>>,
    verdict: Verdict,
}

/// A `ring algebra` claim that is no equation the method decides, or its
/// decision.
enum Asked {
    /// It is not an equation between two elements of the ring of one group.
    NoEquation,
    /// Its products come to more terms than are multiplied out.
    TooLong,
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
    let Some(group) = ring_of(left).or_else(|| ring_of(right)) else {
        return Some(Asked::NoEquation);
    };
    let of_one_ring = |side: &Node| {
        ring_of(side)
            .or_else(|| group_of(side))
            .is_some_and(|g| g == group)
            || matches!(side.notation(), RING_ONE | RING_ZERO)
    };
    let line = known
        .groups_in_reach(at.step)
        .into_iter()
        .find(|l| l.group == group.as_str());
    let Some(line) = line.filter(|_| of_one_ring(left) && of_one_ring(right)) else {
        return Some(Asked::NoEquation);
    };
    let reader = SumReader {
        words: Reader {
            targets,
            identity: &line.identity,
        },
    };
    let sides = |equation: &Node| match (equation.notation(), equation.children()) {
        (EQUALITY, [a, b]) if of_one_ring(a) && of_one_ring(b) => Some(Sides {
            in_group: Place::of(equation) == Place::Group,
            left: reader.sum(a)?,
            right: reader.sum(b)?,
        }),
        _ => None,
    };
    let Some(claim) = sides(&bare.claimed) else {
        return Some(Asked::TooLong);
    };
    let cited = equations_cited(&read, known, sides);
    let equations: Vec<Sides> = cited.iter().map(|c| c.sides.clone()).collect();
    let verdict = ring_algebra::decide(&claim, &equations);
    Some(Asked::Decided(Box::new(Decided {
        bare,
        group,
        identity: line.identity,
        cited,
        verdict,
    })))
}

/// Where an equation stands: between elements of the group, or of its ring.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    Group,
    Ring,
}

impl Place {
    fn of(equation: &Node) -> Place {
        match equation
            .children()
            .iter()
            .any(|side| ring_of(side).is_some())
        {
            true => Place::Ring,
            false => Place::Group,
        }
    }
}

/// `node`, a term of the ring, with its sort saying that the ring is
/// `group`'s, as the page's own terms have it.
fn in_ring_of(group: Symbol, node: Node) -> Node {
    let sort = Sort::whole(Whole::RingElement(Some(group)))
        .expect("an element of a ring has a category");
    Node::of(node.spelling(), sort, node.children().to_vec())
}

/// A word as the page writes it in `place`: neighbouring elements of the
/// group by the group's product, and, in the ring, those and its own
/// elements by the ring's, left to right. None for the empty word, and
/// where an exponent holds what the step does not write.
fn word_node(
    word: &[Power],
    place: Place,
    group: Symbol,
    exponents: &IndexMap<Rpn, Node>,
    g: &Grammar,
) -> Option<Node> {
    let mut parts: Vec<Node> = Vec::new();
    for run in word.chunk_by(|a, b| !of_the_ring(a) && !of_the_ring(b)) {
        match run {
            [one] if of_the_ring(one) => {
                let many = one.exponent.constant_value()?.to_integer();
                let many = usize::try_from(many).ok()?;
                parts.extend(iter::repeat_n(one.base.clone(), many));
            }
            _ => {
                let powers = run.iter().map(|p| power_node(p, exponents, g));
                let powers = powers.collect::<Option<Vec<Node>>>()?;
                let product = powers.into_iter().reduce(|a, b| {
                    page::made_by_name(g, GROUP_OPERATION, vec![a, b])
                })?;
                parts.push(match place {
                    Place::Group => product,
                    Place::Ring => in_ring_of(
                        group,
                        page::made_by_name(g, ELEMENT_IN_RING, vec![product]),
                    ),
                });
            }
        }
    }
    parts.into_iter().reduce(|a, b| {
        in_ring_of(group, page::made_by_name(g, RING_PRODUCT, vec![a, b]))
    })
}

/// How a `ring algebra` claim is made (`CheckedTheorem::combinations`);
/// None where it does not hold by the method.
pub(super) fn ring_made(
    thm: &Theorem,
    at: &ClosureClaim,
    known: &Known,
    library: &Library,
) -> Option<RingMade> {
    match asked(at, known, &library.targets)? {
        Asked::Decided(decided) => made_as_decided(thm, at, &decided, known, library),
        Asked::NoEquation | Asked::TooLong => None,
    }
}

/// `ring_made` of a claim decided. None of one that holds is a step the
/// checker cannot say the proof of, which `check_ring_algebra_holds` reports.
fn made_as_decided(
    thm: &Theorem,
    at: &ClosureClaim,
    decided: &Decided,
    known: &Known,
    library: &Library,
) -> Option<RingMade> {
    let Verdict::Holds { moves, used } = &decided.verdict else {
        return None;
    };
    let labels = FloatLabels::new(IndexMap::new());
    let mut exponents: IndexMap<Rpn, Node> = IndexMap::new();
    let taken = moves.iter().map(|m| &m.used).chain(used);
    let equations = taken.map(|u| decided.cited[u.cited].bare.clone());
    let read: Vec<Node> = iter::once(decided.bare.claimed.clone())
        .chain(equations)
        .collect();
    for part in walk(&read) {
        let atom = term_of_node(&part, &library.targets).rpn(&labels);
        exponents.entry(atom).or_insert(part);
    }
    let g = known.env.g;
    let written = |word: &[Power], place: Place| match word.is_empty() {
        true => Some(None),
        false => word_node(word, place, decided.group, &exponents, g).map(Some),
    };
    let equation = |used: &Used, place: Place| {
        let cited = &decided.cited[used.cited];
        let [left, right] = cited.said.children() else {
            return None;
        };
        Some(EquationUsed {
            fact: order_fact(thm, at, cited.line, &cited.said, known, library)?,
            left: left.clone(),
            right: right.clone(),
            turned: used.turned,
            before: written(&used.before, place)?,
            after: written(&used.after, place)?,
        })
    };
    let moved = |m: &Move| {
        let word = |word: &[Power]| {
            word_node(word, Place::Group, decided.group, &exponents, g)
        };
        Some(ElementMoved {
            used: equation(&m.used, Place::Group)?,
            mover: word(slice::from_ref(&m.mover))?,
            past: word(slice::from_ref(&m.past))?,
            becomes: word(&m.becomes)?,
        })
    };
    Some(RingMade {
        group: decided.group,
        identity: decided.identity.clone(),
        moves: moves.iter().map(moved).collect::<Option<Vec<_>>>()?,
        used: match used {
            Some(used) => Some(EquationInRing {
                equation: equation(used, Place::Ring)?,
                lifted: Place::of(&decided.cited[used.cited].said) == Place::Group,
            }),
            None => None,
        },
    })
}

/// Each `ring algebra` step holds: its two sides are one sum, or are made
/// one by the equations it cites; and each element it does not take apart is
/// said to be in the group, or in its ring.
pub fn check_ring_algebra_holds(
    report: &mut Report,
    thm: &Theorem,
    known: &Known,
    library: &Library,
) {
    for step in &thm.steps {
        if !step.just.head.is(Method::RingAlgebra) {
            continue;
        }
        let at = ClosureClaim::step(step);
        match asked(&at, known, &library.targets) {
            None => report.undecided(&thm.path, Method::RingAlgebra, step),
            Some(Asked::NoEquation) => {
                let said = decided_elsewhere(step, known).unwrap_or_else(|| {
                    "is no equation between two elements of the ring of a group, which is what ring algebra decides".to_string()
                });
                report.say(&thm.path, at.line, format!("{} {said}", at.claim));
            }
            Some(Asked::TooLong) => {
                report.say(&thm.path, at.line, at.said(too_long(&at)));
            }
            Some(Asked::Decided(decided)) => {
                let said = refused(&at, &decided, known).or_else(|| {
                    let made = made_as_decided(thm, &at, &decided, known, library);
                    made.is_none().then(|| unrecorded(&at, Method::RingAlgebra))
                });
                if let Some(said) = said {
                    report.say(&thm.path, at.line, at.said(said));
                }
            }
        }
    }
}

fn too_long(at: &ClosureClaim) -> String {
    format!(
        "{} multiplies out to more than ring algebra writes out; it wants smaller steps",
        at.claim
    )
}

/// Why a claim read and decided is refused; None where it holds as cited.
fn refused(at: &ClosureClaim, decided: &Decided, known: &Known) -> Option<String> {
    let step = at.step.called();
    let (moves, used) = match &decided.verdict {
        Verdict::Fails => {
            return Some(match decided.cited.is_empty() {
                true => format!(
                    "the two sides of {} do not come to one sum, and {step} cites no equation that makes them one",
                    at.claim
                ),
                false => format!(
                    "the two sides of {} do not come to one sum, nor are they made one by the equations {step} cites: those that move one element past another, and one other used once",
                    at.claim
                ),
            })
        }
        Verdict::TooLong => return Some(too_long(at)),
        Verdict::Circle(moves) => {
            let each: Vec<String> = moves
                .iter()
                .map(|m| {
                    let line = at.refs.get(decided.cited[m.used.cited].line);
                    format!(
                        "{} moves {} past {}",
                        line.map_or("a line", |l| l.as_str()),
                        known.print(&m.mover.base),
                        known.print(&m.past.base)
                    )
                })
                .collect();
            return Some(format!(
                "{}, so that {step} could move them for ever",
                each.join(" and ")
            ));
        }
        Verdict::Holds { moves, used } => (moves, used),
    };
    let taken: Vec<&Cited<Sides>> = moves
        .iter()
        .map(|m| &m.used)
        .chain(used)
        .map(|u| &decided.cited[u.cited])
        .collect();
    if let [one] = taken.as_slice() {
        let [a, b] = one.bare.children() else {
            return None;
        };
        let claimed = &decided.bare.claimed;
        let turned = claimed.with_children(vec![b.clone(), a.clone()]);
        let says = |n: &Node| n.by_shape() == claimed.by_shape();
        if says(&one.bare) || says(&turned) {
            if let Some(line) = at.refs.get(one.line) {
                return Some(format!(
                    "{step} says an equation {line} says, which is `restate {line}`, not ring algebra"
                ));
            }
        }
    }
    let mut elements: Vec<Node> = Vec::new();
    let equations =
        iter::once(&decided.bare.claimed).chain(taken.iter().map(|c| &c.bare));
    for side in equations.flat_map(|equation| equation.children()) {
        ring_elements(side, &decided.identity, &mut elements);
    }
    let said = Said::of(at, &decided.bare, decided.group.as_str(), known);
    elements
        .iter()
        .find(|e| !said.holds(e))
        .map(|e| said.unsaid(e, at, known))
}

/// The elements of the group and of its ring that `node` writes and the
/// reading does not take apart, once each.
fn ring_elements(node: &Node, identity: &str, out: &mut Vec<Node>) {
    match (node.notation(), node.children()) {
        (RING_SUM | RING_PRODUCT, [a, b]) => {
            ring_elements(a, identity, out);
            ring_elements(b, identity, out);
        }
        (RING_ONE | RING_ZERO, _) => {}
        (ELEMENT_IN_RING, [g]) => written_elements(g, identity, out),
        _ => written_elements(node, identity, out),
    }
}

/// What the lines a step may take say is in a group, and in its ring
/// (`memberships`).
struct Said<'a> {
    group: &'a str,
    of_group: Vec<Node>,
    of_ring: Vec<Node>,
}

impl<'a> Said<'a> {
    fn of(
        at: &ClosureClaim,
        bare: &ClosureRead,
        group: &'a str,
        known: &Known,
    ) -> Said<'a> {
        let in_group = |set: &Node| set.is_name() && set.text() == group;
        let in_ring = |set: &Node| matches!((set.notation(), set.children()), (GROUP_RING, [of]) if in_group(of));
        let elements = |said: Vec<Node>| -> Vec<Node> {
            said.iter().map(|m| m.children()[0].clone()).collect()
        };
        Said {
            group,
            of_group: elements(memberships(at, bare, in_group, known)),
            of_ring: elements(memberships(at, bare, in_ring, known)),
        }
    }

    /// Whether a line says `element` is in the group, or in the ring where
    /// it is an element of that.
    fn holds(&self, element: &Node) -> bool {
        let said = match ring_of(element) {
            Some(_) => &self.of_ring,
            None => &self.of_group,
        };
        said.iter().any(|e| e.by_shape() == element.by_shape())
    }

    /// What a step is told of an element no line puts in the group.
    fn unsaid(&self, element: &Node, at: &ClosureClaim, known: &Known) -> String {
        let group = self.group;
        let set = match ring_of(element) {
            Some(_) => format!("𝔽₂[{group}]"),
            None => group.to_string(),
        };
        format!(
            "nothing says {} ∈ {set}, which {} needs",
            known.print(element),
            at.step.called()
        )
    }

    /// The first part of `term` that no line says is in the group or its
    /// ring, and that is not built from parts that are: a product, an
    /// inverse and a power of the group's elements are its elements, and a
    /// sum and a product of the ring's are the ring's. None where `term` is
    /// so built.
    fn unbuilt<'n>(&self, term: &'n Node, identity: &str) -> Option<&'n Node> {
        if self.holds(term) {
            return None;
        }
        match (term.notation(), term.children()) {
            (GROUP_OPERATION | RING_SUM | RING_PRODUCT, [a, b]) => self
                .unbuilt(a, identity)
                .or_else(|| self.unbuilt(b, identity)),
            (GROUP_INVERSE | ELEMENT_IN_RING, [a]) | (GROUP_POWER, [a, _]) => {
                self.unbuilt(a, identity)
            }
            (RING_ONE | RING_ZERO, _) => None,
            _ if term.is_name() && term.text() == identity => None,
            _ => Some(term),
        }
    }
}

/// The group in scope that `set` is, or is the ring of; None for any other
/// set, a subgroup among them, whose elements' product no line puts in it.
pub(super) fn group_of_set<'g>(
    set: &Node,
    groups: &'g [GroupLine],
) -> Option<&'g GroupLine> {
    let named = match (set.notation(), set.children()) {
        (GROUP_RING, [of]) => of,
        _ => set,
    };
    groups
        .iter()
        .find(|line| named.is_name() && named.text() == line.group.as_str())
}

/// The member a claim said of every one of a set names: x and G of "for all
/// x ∈ G".
pub(super) struct MemberNamed<'n> {
    pub(super) letter: &'n Node,
    pub(super) over: &'n Node,
}

/// Why `term` is not in the group of `line` or in its ring by the
/// `membership` method (`METHODS.md`, membership); None where it is.
pub(super) fn unsaid_element(
    at: &ClosureClaim,
    bare: &ClosureRead,
    term: &Node,
    bound: Option<MemberNamed>,
    line: &GroupLine,
    known: &Known,
) -> Option<String> {
    let mut said = Said::of(at, bare, line.group.as_str(), known);
    if let Some(MemberNamed { letter, over }) = bound {
        match (over.notation(), over.children()) {
            (GROUP_RING, [of]) if of.text() == said.group => {
                said.of_ring.push(letter.clone())
            }
            _ if over.is_name() && over.text() == said.group => {
                said.of_group.push(letter.clone())
            }
            _ => {}
        }
    }
    let part = said.unbuilt(term, &line.identity)?;
    Some(format!(
        "{} is not built from what {} cites: {}",
        at.claim,
        at.step.called(),
        said.unsaid(part, at, known)
    ))
}
