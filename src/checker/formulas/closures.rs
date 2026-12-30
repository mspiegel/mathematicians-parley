//! Closure claims, real arithmetic, links and recursions.

use std::slice;
use std::sync::Arc;

use super::ring_words::group_of_set;
use super::*;
use crate::checker::citations::lines_read_as_steps;
use crate::checker::library;
use crate::checker::record::{
    requires_label, CallBelow, DefineSide, Facing, PassedCondition, TakenCase,
};
use crate::citing::{GroupLine, ReadAtMember};
use crate::corpus::proof;
use crate::corpus::{ArgumentRole, HeadArgument, RecursionArgument, RecursionRule};
use crate::matching;
use crate::matching::{Defined, Definitions, Reading, Tree, Unfolds};
use crate::methods::pairs::Coordinate;
use crate::methods::surds::Verdict as Surd;
use crate::methods::{field, matrix_membership, pairs};

/// A claim a closure method is asked of: a step's own, or a requires line's
/// read as the step it would be, with the requires lines above it among what
/// it cites (`ELABORATION.md`, R2).
pub(super) struct ClosureClaim<'s> {
    /// The step the claim is made at.
    pub(super) step: &'s Step,
    pub(super) claim: &'s Written,
    pub(super) refs: &'s [String],
    /// The requires lines whose facts the claim rests on besides what it
    /// names: the step's, for a row's reason; for a requires line, those
    /// `Step::requires_under` gives, the let's for a let's reason.
    pub(super) above: Vec<&'s Requires>,
    /// Where a refusal is said.
    pub(super) line: usize,
    /// The requires line, where the claim is one.
    pub(super) requires: Option<&'s Requires>,
}

/// A closure claim and what it cites, read.
pub(super) struct ClosureRead {
    pub(super) claimed: Node,
    /// The claim's sentences, read, whose conjunction is `claimed`; the
    /// body of a claim read at a member.
    pub(super) sentences: Vec<Node>,
    pub(super) lines: Vec<Node>,
    /// The page's line each of `lines` is of: the cited line by its place
    /// among the references, and a requires line above after them, by its
    /// place among those.
    pub(super) line_of: Vec<usize>,
    /// Where the claim is read at a member (`read_at_member`), the membership
    /// its "for all" gives the member.
    pub(super) member: Option<Node>,
}

impl ClosureRead {
    /// A claim and the lines it is read from, as it stands, not at a member.
    pub(super) fn new(
        claimed: Node,
        lines: Vec<Node>,
        line_of: Vec<usize>,
    ) -> ClosureRead {
        ClosureRead {
            sentences: vec![claimed.clone()],
            claimed,
            lines,
            line_of,
            member: None,
        }
    }

    /// A claim said of every member, read at a member (`SYNTAX.md`, a step
    /// said of every member), as a citation's is (`claimed_member`): the
    /// body in the claim's place, and the membership its "for all" gives
    /// the member, kept as `member`. The claim as it stands where it says
    /// no "for all".
    pub(super) fn read_at_member(&mut self, known: &Known) {
        if let Some(ReadAtMember { member, body }) =
            claimed_member(&self.claimed, known.env.g)
        {
            self.member = Some(member);
            self.sentences = vec![body.clone()];
            self.claimed = body;
        }
    }

    /// The claim, its sentences, the lines and the member with their
    /// identity elements dropped (`matching::bare`): what a method decides
    /// on, the claim and everything it is compared against alike
    /// (`SYNTAX.md`, "An identity element goes without saying"). What each
    /// element dropped leaves is asked to be a number once, by
    /// `check_identities_numbered`. A record keeps the read as the page
    /// writes it.
    pub(super) fn bare(&self, known: &Known) -> ClosureRead {
        let bare = |n: &Node| matching::bare(n, known.ctx);
        ClosureRead {
            claimed: bare(&self.claimed),
            sentences: self.sentences.iter().map(bare).collect(),
            lines: self.lines.iter().map(bare).collect(),
            line_of: self.line_of.clone(),
            member: self.member.as_ref().map(bare),
        }
    }

    /// What the member's membership implies, `i ≥ 1` of i ∈ ℕ, where the
    /// claim is read at a member.
    pub(super) fn member_implies(&self, known: &Known) -> Vec<Node> {
        self.member
            .iter()
            .flat_map(|m| implied_facts(m, known.env, &known.sorts))
            .collect()
    }
}

impl<'s> ClosureClaim<'s> {
    pub(super) fn step(step: &'s Step) -> ClosureClaim<'s> {
        ClosureClaim {
            step,
            claim: &step.claim,
            refs: &step.just.refs,
            above: Vec::new(),
            line: step.just.line,
            requires: None,
        }
    }

    /// A calculation row's reason, read as the requires line it is
    /// (`ChainLine::reason`), with every requires line of its step: the
    /// step's requires lines stand under its rows, and a row's reason is
    /// read with them.
    pub(super) fn row(step: &'s Step, req: &'s Requires) -> ClosureClaim<'s> {
        ClosureClaim {
            above: step.requires.iter().collect(),
            ..ClosureClaim::requires(step, req)
        }
    }

    pub(super) fn requires(step: &'s Step, req: &'s Requires) -> ClosureClaim<'s> {
        ClosureClaim {
            step,
            claim: &req.fact,
            refs: req.lines(),
            above: step.requires_under(req.line).collect(),
            line: req.line,
            requires: Some(req),
        }
    }

    /// The claim and what it cites, read with the defines it cites written
    /// out; None for a claim of more than one sentence, or one that does
    /// not read, which `check_formulas` reports. Of the requires lines
    /// above, a disequality is left out where `differing` does not keep it:
    /// two terms differing is taken only from a line the claim cites
    /// (`METHODS.md`), as the build reads it (`as_a_step`), and `membership`
    /// reads a divisor's `≠ 0` above it.
    pub(super) fn read(
        &self,
        known: &Known,
        targets: &Targets,
        differing: bool,
    ) -> Option<ClosureRead> {
        let defined = self.defined(known);
        // A claim of several sentences is their conjunction (`SYNTAX.md`),
        // as `0 ≤ e. e ≤ 9.` is `0 ≤ e and e ≤ 9`.
        let sentences: Vec<Node> = self
            .claim
            .sentences()
            .iter()
            .map(|s| known.read_valued(s, &defined))
            .collect::<Option<_>>()?;
        let claimed = conjoined(known.env.g, sentences.clone())?;
        Some(ClosureRead {
            sentences,
            ..self.read_as(claimed, known, targets, differing)
        })
    }

    /// `claimed` read with what the claim cites and the requires lines
    /// above it, as `read` reads them: for a claim made as a tree, which no
    /// text says.
    pub(super) fn read_as(
        &self,
        claimed: Node,
        known: &Known,
        targets: &Targets,
        differing: bool,
    ) -> ClosureRead {
        let defined = self.defined(known);
        let scope = known.scope(self.step);
        let mut lines: Vec<Node> = Vec::new();
        let mut line_of: Vec<usize> = Vec::new();
        for (i, r) in self.refs.iter().enumerate() {
            let Some(written) = scope.get(r) else {
                continue;
            };
            for said in known.supplied_valued(written, &defined) {
                lines.push(said);
                line_of.push(i);
            }
        }
        let labels = FloatLabels::new(IndexMap::new());
        for (k, o) in self.above.iter().enumerate() {
            for s in o.fact.sentences() {
                let Some(said) = known.read_valued(&s, &defined) else {
                    continue;
                };
                let apart = linear::fact(&term_of_node(&said, targets), &labels)
                    .is_some_and(|f| f.how == linear::How::Ne);
                if differing || !apart {
                    lines.push(said);
                    line_of.push(self.refs.len() + k);
                }
            }
        }
        ClosureRead::new(claimed, lines, line_of)
    }

    /// The claim's sentences and the lines `read` reads with it, the
    /// step's own requires lines among them where the claim is the step's
    /// (`MembershipIn::of`), as the page spells them: the defines `read`
    /// writes out written out, and nothing put in the standard spelling.
    pub(super) fn spelt(&self, known: &Known) -> Vec<Node> {
        let defined = self.defined(known);
        let scope = known.scope(self.step);
        let own: &[Requires] = match self.requires {
            Some(_) => &[],
            None => &self.step.requires,
        };
        let sentences = self
            .claim
            .sentences()
            .into_iter()
            .chain(self.above.iter().flat_map(|r| r.fact.sentences()))
            .chain(own.iter().flat_map(|r| r.fact.sentences()));
        let mut out: Vec<Node> = sentences
            .filter_map(|s| known.read_as_written(&s))
            .collect();
        for r in self.refs {
            let Some(written) = scope.get(r) else {
                continue;
            };
            out.extend(known.supplied(written));
        }
        out.iter().map(|n| known.written_out(n, &defined)).collect()
    }

    /// What the claim is read with written out (`read`): the defines it
    /// cites, `refs`, the step's own or fewer where a check asks what a
    /// line does, and those a theorem of this file it cites is stated over.
    pub(super) fn defined(&self, known: &Known) -> Arc<Definitions> {
        let item = match self.requires {
            Some(_) => None,
            None => self.step.just.cited_item().map(|c| self.step.just.item(&c)),
        };
        // A `membership` citing a let that says its kind of number takes the
        // kind, u(x) ∈ ℝ of `let u(x) = …, a real number`, and leaves the
        // name standing (`SYNTAX.md`: a step that needs a value's
        // membership cites the label); any other method reads its rule.
        let kinded: Vec<String> = match self.membership() {
            true => {
                library::kinded_above(known.thm, known.shape(), self.step, known.env)
                    .into_iter()
                    .map(|k| k.label)
                    .collect()
            }
            false => Vec::new(),
        };
        let written_out: Vec<String> = self
            .refs
            .iter()
            .filter(|r| !kinded.contains(r))
            .cloned()
            .collect();
        known.citing_item(&written_out, item.as_deref())
    }

    /// The defined names the claim is read with written out (`read`): each
    /// of `defined` that the claim, a line it cites or a requires line above
    /// names as written, and each such name's value names in turn, in the
    /// order the defines are written. A define is written in terms of those
    /// above it, so writing each out in turn from the last leaves none: v
    /// before ω₁ where v's value names ω₁.
    pub(super) fn defines_read(&self, known: &Known) -> Vec<String> {
        let defined = self.defined(known);
        if defined.is_empty() {
            return Vec::new();
        }
        let scope = known.scope(self.step);
        let mut written: Vec<Node> = self
            .claim
            .sentences()
            .iter()
            .filter_map(|s| known.read_as_written(s))
            .collect();
        for r in self.refs {
            if let Some(stated) = scope.get(r) {
                written.extend(known.supplied(stated));
            }
        }
        for above in &self.above {
            written.extend(
                above
                    .fact
                    .sentences()
                    .iter()
                    .filter_map(|s| known.read_as_written(s)),
            );
        }
        let mut named: BTreeSet<String> = BTreeSet::new();
        let mut rest: Vec<Node> = written;
        while let Some(node) = rest.pop() {
            for part in node.walk() {
                if !part.is_name() || named.contains(part.text().as_str()) {
                    continue;
                }
                let Some(value) = defined.get(part.text().as_str()) else {
                    continue;
                };
                named.insert(part.text().to_string());
                rest.push(match value {
                    Defined::Term(t) => t.clone(),
                    Defined::Rule(rule) => rule.body.clone(),
                });
            }
        }
        defined
            .keys()
            .filter(|name| named.contains(*name))
            .cloned()
            .collect()
    }

    /// Whether the claim's reason is the `membership` method: the requires
    /// line's own, or the step's.
    fn membership(&self) -> bool {
        let just = match self.requires {
            Some(req) => req.by.as_ref().ok(),
            None => Some(&self.step.just),
        };
        just.is_some_and(|j| j.head.is(Method::Membership))
    }

    /// A refusal as it is said here: of the requires line, where the claim
    /// is one.
    pub(super) fn said(&self, refusal: String) -> String {
        match self.requires {
            Some(req) => format!(
                "the requires line {} of {}, read as a step citing what it cites: {refusal}",
                req.fact,
                self.step.called()
            ),
            None => refusal,
        }
    }
}

/// The rows of a step giving a reason of their own, each read as a
/// requires line is, its row as its fact: a calculation's links reasoned
/// `algebra` or by an item, and a substitution's rows. Every requires line
/// of the step is in hand for each (`MembershipIn::of`).
pub fn row_reasons(step: &Step, path: &str, met: &RowsMet) -> Vec<Requires> {
    let substituted: Vec<Requires> = match proof::substitute_rows(&step.just, path, met)
    {
        Some(Ok(rows)) => rows.into_iter().filter_map(|r| r.reason).collect(),
        _ => Vec::new(),
    };
    chain_links(&step.just, path)
        .into_iter()
        .filter_map(|link| link.line.reason)
        .chain(substituted)
        .collect()
}

/// The defined names each reason is read with written out
/// (`CheckedTheorem::defines_read`), by the line the reason is on: a
/// step's, a requires line's, a calculation's or a substitution's row's,
/// and the reason under a define that says a kind. A reason that names no
/// define it cites has no entry.
pub fn defines_read(thm: &Theorem, known: &Known) -> IndexMap<usize, Vec<String>> {
    let mut out = IndexMap::new();
    let mut put = |line: usize, at: &ClosureClaim| {
        let names = at.defines_read(known);
        if !names.is_empty() {
            out.insert(line, names);
        }
    };
    for step in &thm.steps {
        put(step.just.line, &ClosureClaim::step(step));
        for req in &step.requires {
            if let Ok(by) = &req.by {
                put(by.line, &ClosureClaim::requires(step, req));
            }
        }
        for req in &row_reasons(step, &thm.path, known.rows_met()) {
            if let Ok(by) = &req.by {
                put(by.line, &ClosureClaim::row(step, req));
            }
        }
    }
    // A let's requires lines, and the reason under a let that says a kind,
    // each read as a requires line of the step the let is read as.
    for under in lines_read_as_steps(thm, known) {
        for req in &under.requires {
            if let Ok(by) = &req.by {
                put(by.line, &ClosureClaim::requires(&under, req));
            }
        }
    }
    out
}

/// A term a decider names, in the page's words: the part of what it read
/// that makes that term (`term_of_node`), printed.
pub(super) fn printed(
    term: &Term,
    read: &[&Node],
    known: &Known,
    targets: &Targets,
    labels: &FloatLabels,
) -> String {
    let want = term.rpn(labels);
    read.iter()
        .flat_map(|n| n.walk())
        .find(|part| term_of_node(part, targets).rpn(labels) == want)
        .map(|part| known.print(&part))
        .unwrap_or_else(|| want.to_string())
}

/// The coordinate each claim that two pairs differ is shown at, by the line
/// its reason is on (`CheckedTheorem::pairs_apart`): a step's, each
/// requires line's, and each calculation or substitute row's whose reason
/// is `arithmetic`, `real arithmetic`, `algebra` or `inspection`, as that
/// method found it (`methods::pairs`). (1, 1) ≠ (2, 3) by arithmetic is
/// apart at the first; (a, b) ≠ (c, d) by algebra from b ≠ d at the second.
pub fn pairs_apart(
    thm: &Theorem,
    known: &Known,
    targets: &Targets,
) -> IndexMap<usize, Coordinate> {
    let mut out = IndexMap::new();
    for step in &thm.steps {
        let at = ClosureClaim::step(step);
        if let Some(c) = pair_apart_at(&at, step.just.head.method(), known, targets) {
            out.insert(step.just.line, c);
        }
        for req in &step.requires {
            let Ok(by) = &req.by else {
                continue;
            };
            let at = ClosureClaim::requires(step, req);
            if let Some(c) = pair_apart_at(&at, by.head.method(), known, targets) {
                out.insert(by.line, c);
            }
        }
        for req in &proof::chain_reasons(&step.just, &thm.path, known.rows_met()) {
            let Ok(by) = &req.by else {
                continue;
            };
            let at = ClosureClaim::row(step, req);
            if let Some(c) = pair_apart_at(&at, by.head.method(), known, targets) {
                out.insert(by.line, c);
            }
        }
    }
    out
}

/// `pairs_apart` of one claim, by its reason's method; None where the
/// claim says no two pairs differ, or its method finds no coordinate.
fn pair_apart_at(
    at: &ClosureClaim,
    method: Option<Method>,
    known: &Known,
    targets: &Targets,
) -> Option<Coordinate> {
    // The claim's one fact, as the method reads it.
    let one = || {
        let facts: Vec<Node> = at
            .claim
            .sentences()
            .iter()
            .filter_map(|s| known.read_as_written(s))
            .flat_map(|n| known.conjuncts(&n))
            .collect();
        match facts.as_slice() {
            [one] => Some(one.clone()),
            _ => None,
        }
    };
    let apart = |term: &Term| pairs::relation(term).filter(|p| p.apart);
    match method? {
        Method::Arithmetic => {
            let term = term_of_node(&written_out(&one()?, known), targets);
            field::pairs_apart_at(&apart(&term)?)
        }
        Method::RealArithmetic => {
            let term = real_term(&one()?, known, targets);
            reals::pairs_apart_at(&apart(&term)?)
        }
        Method::Algebra => algebra_decided(at, known, targets)?.pair_apart,
        Method::Inspection => super::rows::inspection_pairs_apart(at, known, targets),
        _ => None,
    }
}

/// What working out a fact `arithmetic` claims finds.
pub(in crate::checker) enum Worked {
    Holds,
    /// It is false, or cannot be worked out, and why.
    Fails(String),
    /// A sentence of it is no fact the decider works out, which the build
    /// is left to.
    Undecided,
}

/// A fact `arithmetic` claims, each sentence worked out
/// (`methods::field::decide_closed`). A sentence that does not read is
/// `check_formulas`'s to report.
pub(in crate::checker) fn arithmetic_worked(
    written: &Written,
    known: &Known,
    targets: &Targets,
) -> Worked {
    let mut out = Worked::Holds;
    // "A. B." and "A and B" are one claim (SYNTAX.md), so each sentence is
    // taken apart at its "and"s and every fact worked out alone.
    let facts = written
        .sentences()
        .iter()
        .filter_map(|s| known.read_as_written(s))
        .flat_map(|n| known.conjuncts(&n))
        .collect::<Vec<_>>();
    for node in facts {
        let node = written_out(&node, known);
        match decide_closed(&term_of_node(&node, targets)) {
            Built(Verdict::Holds(false)) => {
                return Worked::Fails("is false".to_string())
            }
            Built(Verdict::Unworked(why)) => return Worked::Fails(why.to_string()),
            Built(Verdict::Holds(true)) => {}
            Declined(_) => out = Worked::Undecided,
        }
    }
    out
}

/// What working out a fact `real arithmetic` claims finds.
pub(in crate::checker) enum RealWorked {
    Holds,
    /// It is false, or a part of it has no value, and why.
    Fails(String),
    /// Its sides have values, and the relation between them is not one
    /// real arithmetic decides, and why. It is not reported as false.
    Undecided(String),
    /// A sentence of it is not built from numerals, square roots, π, e and
    /// logarithms.
    Unread,
    /// It holds and takes nothing beyond what `arithmetic` works out, so it
    /// is `arithmetic`'s.
    NumeralsAlone,
}

/// A fact `real arithmetic` claims, each sentence worked out
/// (`methods::reals::decide_closed`). A sentence that does not read is
/// `check_formulas`'s to report.
pub(in crate::checker) fn real_worked(
    written: &Written,
    known: &Known,
    targets: &Targets,
) -> RealWorked {
    // Each sentence taken apart at its "and"s, as `arithmetic_worked` does.
    let nodes: Vec<Node> = written
        .sentences()
        .iter()
        .filter_map(|s| known.read_as_written(s))
        .flat_map(|n| known.conjuncts(&n))
        .collect();
    real_worked_of(&nodes, known, targets)
}

/// A sentence as `real arithmetic` reads it: as `term_of_node` does, with
/// each library function the theorem imports, and gives no meaning of its
/// own, built out of what it builds, as the build reads it.
pub(super) fn real_term(node: &Node, known: &Known, targets: &Targets) -> Term {
    let library = |name: &str| library_named(name, known);
    term_of_node_reading(&written_out(node, known), targets, &library)
}

/// Whether `name` is a library function in the theorem: imported, and not a
/// name its `let` lines or `obtain` steps introduce (`introduced`). The
/// settled sorts hold a library function's name with the library's sort, so
/// they do not tell the two apart; a define's name is one letter, which no
/// library function's is.
pub(super) fn library_named(name: &str, known: &Known) -> bool {
    known.sorts.imported.contains(name) && !introduced(known.thm, known).contains(name)
}

/// The pieces two terms of a link differ in, into `out`, each closed as
/// `real arithmetic` reads one: no name in it but a library function's, ln
/// in ln(2). False where a piece they differ in has a letter of the proof's
/// in it, as `cos(x)` against `cos(y)`.
pub(super) fn real_pieces(
    one: &Node,
    other: &Node,
    known: &Known,
    out: &mut Vec<Piece>,
) -> bool {
    if known.alike(one, other) {
        return true;
    }
    let closed = |n: &Node| n.names().iter().all(|name| library_named(name, known));
    if closed(one) && closed(other) {
        out.push(Piece {
            was: one.clone(),
            now: other.clone(),
        });
        return true;
    }
    one.notation() == other.notation()
        && one.text() == other.text()
        && one.children().len() == other.children().len()
        && one
            .children()
            .iter()
            .zip(other.children())
            .all(|(a, b)| real_pieces(a, b, known, out))
}

/// Each sentence of a fact as `real arithmetic` reads it (`real_term`),
/// taken apart at its "and"s as `arithmetic_worked` does; None where one
/// does not read.
pub(super) fn real_terms(
    written: &Written,
    known: &Known,
    targets: &Targets,
) -> Option<Vec<Term>> {
    let read: Option<Vec<Node>> = written
        .sentences()
        .iter()
        .map(|s| known.read_as_written(s))
        .collect();
    Some(
        read?
            .iter()
            .flat_map(|n| known.conjuncts(n))
            .map(|n| real_term(&n, known, targets))
            .collect(),
    )
}

/// Whether a fact holds a square root, π, e, a logarithm or an
/// exponential, which `real arithmetic` works out and `arithmetic` does not
/// (`reals::beyond_arithmetic`).
pub(super) fn beyond_arithmetic(
    written: &Written,
    known: &Known,
    targets: &Targets,
) -> bool {
    real_terms(written, known, targets)
        .is_some_and(|terms| terms.iter().any(reals::beyond_arithmetic))
}

/// `real_worked` of sentences already read.
pub(super) fn real_worked_of(
    nodes: &[Node],
    known: &Known,
    targets: &Targets,
) -> RealWorked {
    let mut out = RealWorked::Holds;
    let mut beyond = false;
    for node in nodes {
        let term = real_term(node, known, targets);
        beyond |= reals::beyond_arithmetic(&term);
        match reals::decide_closed(&term) {
            Built(Surd::Holds(false)) => {
                return RealWorked::Fails("is false".to_string())
            }
            Built(Surd::Unworked(why)) => return RealWorked::Fails(why.to_string()),
            Built(Surd::Undecided(why)) => {
                return RealWorked::Undecided(why.to_string())
            }
            Built(Surd::Holds(true)) => {}
            Declined(_) => out = RealWorked::Unread,
        }
    }
    match out {
        RealWorked::Holds if !beyond => RealWorked::NumeralsAlone,
        out => out,
    }
}

/// Why `real arithmetic` does not show a fact, or None where it holds:
/// what is said after "which".
pub(super) fn real_unshown(worked: RealWorked) -> Option<String> {
    match worked {
        RealWorked::Holds => None,
        RealWorked::Fails(why) => Some(why),
        RealWorked::Undecided(why) => Some(format!("{why}{}", reals::NOT_DECIDED_HERE)),
        RealWorked::Unread => Some(reals::UNREAD.to_string()),
        RealWorked::NumeralsAlone => Some(
            "takes no square root, π, e, logarithm or exponential; a claim of numerals alone cites arithmetic"
                .to_string(),
        ),
    }
}

/// What `real arithmetic` claims holds when it is worked out (`METHODS.md`,
/// real arithmetic): a step's claim and a requires line's fact are decided
/// (`methods::surds::decide_closed`), and one that is false, has a part with
/// no value, states a relation the method does not decide, or takes no
/// square root, is reported.
pub fn check_real_arithmetic_holds(
    report: &mut Report,
    thm: &Theorem,
    known: &Known,
    targets: &Targets,
) {
    let shown = |fact: &Written| match real_worked(fact, known, targets) {
        RealWorked::Unread => Shown::Unread,
        worked => real_unshown(worked).map_or(Shown::Holds, Shown::Unshown),
    };
    for step in &thm.steps {
        check_shown_by(report, thm, step, Method::RealArithmetic, known, &shown);
        let just = &step.just;
        if let (Some(Source::RealArithmetic), Some(equation)) =
            (&just.source, &just.equation)
        {
            if let Some(why) = real_unshown(real_worked(equation, known, targets)) {
                report.say(
                    &thm.path,
                    just.line,
                    format!(
                        "{} takes {equation} from real arithmetic, which {why}",
                        step.called()
                    ),
                );
            }
        }
        // A link naming `real arithmetic` is closed, and worked out whole.
        for link in chain_links(just, &thm.path) {
            if link.line.cite != "real arithmetic" {
                continue;
            }
            // A link that does not read is the elaborator's to report.
            let Some(claim) = link.claim(known) else {
                continue;
            };
            // A library function's name, ln in ln(2), is no letter.
            let closed = claim.names().iter().all(|name| library_named(name, known));
            let why = if closed {
                real_unshown(real_worked_of(&[claim], known, targets))
            } else {
                // A link whose terms have letters changes closed pieces
                // alone, each worked out, as one naming arithmetic does.
                let mut pieces = Vec::new();
                let split = match (claim.notation(), claim.children()) {
                    (EQUALITY, [one, other]) => {
                        real_pieces(one, other, known, &mut pieces)
                    }
                    _ => false,
                };
                if split {
                    pieces.into_iter().find_map(|Piece { was, now }| {
                        let piece = made(known.env.g, EQUALS, vec![was, now]);
                        real_unshown(real_worked_of(&[piece], known, targets))
                    })
                } else {
                    Some(
                        "changes something with a letter in it; a link may name real arithmetic where only closed pieces change, and any other cites the numbered step that states it"
                            .to_string(),
                    )
                }
            };
            if let Some(why) = why {
                report.say(
                    &thm.path,
                    link.line.line,
                    format!(
                        "a link of {} names real arithmetic for {}, which {why}",
                        step.called(),
                        link.line.quoted(&link.from)
                    ),
                );
            }
        }
    }
}

/// A closed claim `real arithmetic` decides cites it, as one `arithmetic`
/// works out cites arithmetic (`check_closed_by_arithmetic`): asked of a
/// step and each requires line giving `algebra` or `inequalities` for a
/// claim that holds a square root, π, e or a logarithm and that real
/// arithmetic finds true or false. One it does not decide, π = e, stays
/// theirs, and so does an order, which `inequalities` may prove from what
/// it cites of a root or an atom whether or not real arithmetic decides it.
pub fn check_closed_by_real_arithmetic(
    report: &mut Report,
    thm: &Theorem,
    known: &Known,
    targets: &Targets,
) {
    let decided = |written: &Written| {
        let terms = real_terms(written, known, targets)?;
        if !terms.iter().any(reals::beyond_arithmetic)
            || terms.iter().any(reals::is_order)
        {
            return None;
        }
        let mut holds = true;
        for t in &terms {
            let Built(Surd::Holds(this)) = reals::decide_closed(t) else {
                return None;
            };
            holds &= this;
        }
        Some(holds)
    };
    check_closed_by(report, thm, Method::RealArithmetic, &decided);
}

/// The most terms a sum or product over a range of numerals is written out
/// to; one over more is left as it is, and `arithmetic` does not decide it.
pub(super) const WRITTEN_OUT: u64 = 1000;

/// `node` with each product and sum over a range of numerals written out as
/// its terms, `∏(k ∈ {0, …, 2}) (5 − k)` as `(5 − 0)·(5 − 1)·(5 − 2)`,
/// which `arithmetic` works out as it works any product (`METHODS.md`,
/// arithmetic).
pub(super) fn written_out(node: &Node, known: &Known) -> Node {
    let children: Vec<Node> = node
        .children()
        .iter()
        .map(|c| written_out(c, known))
        .collect();
    let here = node.with_children(children);
    let (index, start, end, body, joined) = match (here.notation(), here.children()) {
        (PRODUCT_OVER, [index, range, body]) => match range.children() {
            [start, end] if range.notation() == INTEGER_RANGE => {
                (index, start, end, body, TIMES)
            }
            _ => return here,
        },
        (SUM, [index, start, end, body]) => (index, start, end, body, PLUS),
        (PRODUCT, [index, start, end, body]) => (index, start, end, body, TIMES),
        _ => return here,
    };
    let bound = |n: &Node| {
        (n.notation() == NUMERAL)
            .then(|| n.text().parse::<u64>().ok())
            .flatten()
    };
    let (Some(from), Some(to)) = (bound(start), bound(end)) else {
        return here;
    };
    if !index.is_name() || from > to || to - from >= WRITTEN_OUT {
        return here;
    }
    let g = known.env.g;
    let at = |k: u64| {
        let put = Binding::from([(index.text(), numeral(&k.to_string()))]);
        matching::substitute_apart(body, &put, known.ctx)
    };
    (from + 1..=to).fold(at(from), |acc, k| made(g, joined, vec![acc, at(k)]))
}

/// `arithmetic` stands in for a line only where the fact is numerals alone.
///
/// A `substitute` may take its equation from `arithmetic`, and a chain link
/// may give `arithmetic` as its reason, because a claim with no letter in it
/// gives a reader nothing to check but working it out. One with a letter has
/// something to check, and is a numbered step of its own. A link whose terms
/// have letters but change only where they have none uses a fact of numerals
/// alone (`changed_closed`). `SYNTAX.md` has the rule.
pub fn check_closed_arithmetic(report: &mut Report, thm: &Theorem, known: &Known) {
    // A sentence that does not read is `check_formulas`'s to report.
    let closed = |written: &Written| -> bool {
        written.sentences().iter().all(|s| {
            known
                .read_as_written(s)
                .is_none_or(|n| n.names().is_empty())
        })
    };
    for step in &thm.steps {
        let just = &step.just;
        if let (Some(Source::Arithmetic), Some(equation)) =
            (&just.source, &just.equation)
        {
            if !closed(equation) {
                report.say(
                    &thm.path,
                    just.line,
                    format!(
                        "{} takes {equation} from arithmetic, and it has a letter in it; a fact with a letter is a numbered step of its own",
                        step.called()
                    ),
                );
            }
        }
        for link in chain_links(just, &thm.path) {
            if link.line.cite != "arithmetic" {
                continue;
            }
            // A link that does not read is the elaborator's to report.
            let Some(claim) = link.claim(known) else {
                continue;
            };
            // An order is worked out of numerals alone: one relating terms
            // with letters in them is inequalities', which a step of its own
            // shows and the link cites.
            if !claim.names().is_empty() && claim.notation() == ORDER {
                report.say(
                    &thm.path,
                    link.line.line,
                    format!(
                        "a link of {} names arithmetic for {}, an order of terms with letters in them, which arithmetic does not work out; a step showing it by inequalities is cited instead",
                        step.called(),
                        link.line.quoted(&link.from)
                    ),
                );
                continue;
            }
            if !claim.names().is_empty() && !changed_closed(&link, known) {
                report.say(
                    &thm.path,
                    link.line.line,
                    format!(
                        "a link of {} names arithmetic for {}, which changes something with a letter in it; a link may name arithmetic where only pieces of numerals alone change, and any other cites the numbered step that states it",
                        step.called(),
                        link.line.quoted(&link.from)
                    ),
                );
            }
        }
    }
}

/// Whether `written` holds, where `arithmetic` works out each of its
/// sentences (`methods::field::decide_closed`): built from numerals by the
/// operations it reads, and a relation it decides. √2·√2 = 2 has no letter
/// and is not one, nor is 1 + i·0 = 1, nor |{1, …, 23}| = 23. A sentence
/// that does not read is `check_formulas`'s to report, and is none.
pub(super) fn arithmetic_works_out(
    written: &Written,
    known: &Known,
    targets: &Targets,
) -> Option<bool> {
    let mut holds = true;
    for s in written.sentences().iter() {
        let n = known.read_as_written(s)?;
        let term = term_of_node(&written_out(&n, known), targets);
        let Built(Verdict::Holds(this)) = decide_closed(&term) else {
            return None;
        };
        holds &= this;
    }
    Some(holds)
}

/// A claim `arithmetic` can work out cites it, whatever relation it states:
/// `algebra` and `inequalities` combine what a step says of its letters and
/// constants, and a claim arithmetic works out gives a reader nothing to
/// check but working it out (`METHODS.md`, arithmetic). A claim with no
/// letter that it cannot work out, √2·√2 = 2, is theirs. Asked of a step
/// and of each requires line.
pub fn check_closed_by_arithmetic(
    report: &mut Report,
    thm: &Theorem,
    known: &Known,
    targets: &Targets,
) {
    let worked = |written: &Written| arithmetic_works_out(written, known, targets);
    check_closed_by(report, thm, Method::Arithmetic, &worked);
}

/// `membership` claims that a term is in a number system, a set of matrices,
/// a group or the ring of one, and nothing else (`METHODS.md`), or that every member of a set
/// has a term in one.
pub fn check_membership_claims(report: &mut Report, thm: &Theorem, known: &Known) {
    for step in &thm.steps {
        if !step.just.head.is(Method::Membership) {
            continue;
        }
        if let Some(why) = membership_claim_refused(step, known) {
            report.say(&thm.path, step.just.line, why);
        }
    }
}

/// Why a `membership` step's claim is none the method makes, or None where
/// it is one, or does not read (`check_formulas` says so). One line, one
/// step: a membership step says one term is in a number system or a set of
/// square matrices, and two, as sentences or joined by "and", are two steps.
pub(super) fn membership_claim_refused(step: &Step, known: &Known) -> Option<String> {
    fn says_membership(node: &Node, groups: &[GroupLine]) -> bool {
        if node.notation() == FOR_ALL && node.children().len() == 3 {
            return says_membership(&node.children()[2], groups);
        }
        node.notation() == MEMBERSHIP
            && node.children().len() == 2
            && (node.children()[1].notation() == NUMBER_SYSTEMS
                || matrix_membership::decides(&node.children()[1])
                || group_of_set(&node.children()[1], groups).is_some())
    }
    let many = |count: usize| {
        format!(
            "{} claims {count} sentences by membership, which says one term is in a number system, a set of matrices, a group or its ring; each is a step of its own",
            step.called()
        )
    };
    let groups = known.groups_in_reach(step);
    let sentences = step.claim.sentences();
    if sentences.len() > 1 {
        return Some(many(sentences.len()));
    }
    for sentence in sentences {
        let Ok(node) = known.parse(&sentence) else {
            continue;
        };
        let joined = known.conjuncts(&node).len();
        if joined > 1 {
            return Some(many(joined));
        }
        if !says_membership(&node, &groups) {
            return Some(format!(
                "{} names membership for {sentence}, which says no term is in a number system, a set of matrices, a group or its ring",
                step.called()
            ));
        }
    }
    None
}

/// The labels of the defines a theorem's links may cite: its own, its
/// file's and those its file imports.
pub(in crate::checker) fn define_labels(
    thm: &Theorem,
    scopes: &[FileScope],
) -> BTreeSet<String> {
    proof::in_scope(thm, scopes)
        .into_iter()
        .filter_map(|d| d.label)
        .collect()
}

/// How the two sides of a link citing a define meet, the define read out
/// where they differ (`Known::alike_through`): Some(None) where they do
/// not; None where the link does not read or is no equation.
pub(super) fn define_link_meeting(
    link: &Link,
    known: &Known,
) -> Option<Option<Meeting>> {
    define_equation_meeting(&link.claim(known)?, &link.line.cite, known)
}

/// How the two sides of `claim`, an equation citing the define `cite`, meet
/// with it read out where they differ (`Known::alike_through`), the left
/// side the first tree: Some(None) where they do not; None where `claim` is
/// no equation.
pub(in crate::checker) fn define_equation_meeting(
    claim: &Node,
    cite: &str,
    known: &Known,
) -> Option<Option<Meeting>> {
    let unfolds = known.unfolds_citing(&[cite.to_string()]);
    let EquationSides { left, right } = equation_sides(claim)?;
    Some(known.alike_through(left, right, Some(&unfolds)))
}

/// The two sides of an equation, as it writes them: `A` and `B` of `A = B`.
pub(super) struct EquationSides<'n> {
    pub(super) left: &'n Node,
    pub(super) right: &'n Node,
}

/// The two sides of an equation, read under each "for all" it stands in:
/// `A` and `B` of `for all x ∈ S, A = B`. None for a statement of another
/// shape.
pub(super) fn equation_sides(statement: &Node) -> Option<EquationSides<'_>> {
    match (statement.notation(), statement.children()) {
        (EQUALITY, [left, right]) => Some(EquationSides { left, right }),
        (FOR_ALL, [_, _, body]) => equation_sides(body),
        _ => None,
    }
}

/// How each link citing a define, and each step whose reason is defines it
/// names, meets with the defines it cites read out where its sides differ:
/// the two sides of the equation it claims, a "for all"'s at its body, the
/// meeting saying where each was read out (`Meeting::unfolded`), or None
/// where they do not meet; by the
/// link's line or the line of the step's reason
/// (`CheckedTheorem::define_links`).
pub fn define_link_meetings(
    thm: &Theorem,
    known: &Known,
) -> IndexMap<usize, Option<Meeting>> {
    let defines = define_labels(thm, known.env.scopes);
    let mut out: IndexMap<usize, Option<Meeting>> = thm
        .steps
        .iter()
        .flat_map(|step| chain_links(&step.just, &thm.path))
        .filter(|link| defines.contains(link.line.cite.as_str()))
        .filter_map(|link| Some((link.line.line, define_link_meeting(&link, known)?)))
        .collect();
    for step in thm.steps.iter().filter(|s| s.just.head == Head::Define) {
        let Some(claim) = known.whole_as_written(&step.claim) else {
            continue;
        };
        let cited: Vec<String> = step
            .just
            .refs
            .iter()
            .filter(|r| defines.contains(r.as_str()))
            .cloned()
            .collect();
        let unfolds = known.unfolds_citing(&cited);
        if let Some(EquationSides { left, right }) = equation_sides(&claim) {
            out.insert(
                step.just.line,
                known.alike_through(left, right, Some(&unfolds)),
            );
        }
    }
    out
}

/// Where in the line each calculation link cites the link stands, by the
/// link's line (`CheckedTheorem::link_places`): the sentence or part of one
/// that says it, as `check_chain_links` finds it, placed as a citation's
/// facts are (`FirstAt`), and which way the link faces it
/// (`CheckedTheorem::link_facings`). None for a link citing a define,
/// arithmetic, or a line it finds nothing in to place.
pub fn link_places(thm: &Theorem, library: &Library, known: &Known) -> LinkPlaces {
    let defines = define_labels(thm, known.env.scopes);
    let mut out = LinkPlaces::default();
    for step in &thm.steps {
        let scope = known.scope(step);
        for link in chain_links(&step.just, &thm.path) {
            let cite = &link.line.cite;
            if defines.contains(cite.as_str()) || cite == "arithmetic" {
                continue;
            }
            let Some(stated) = scope.get(cite) else {
                continue;
            };
            let Some(reading) = link_reading(&link, step, known, library) else {
                continue;
            };
            let own = known.sentence_count(stated);
            // A link read off a chain, a = c of a = b = c, stands in the
            // sentence the chain is, as the pair it reads (`placed`).
            let placed = reading.at.and_then(|k| {
                super::super::citations::placed(
                    cite,
                    &reading.says[k],
                    &reading.says,
                    own,
                )
            });
            if let Some(at) = placed {
                // How the line as written met the link as written, where not
                // as written: a define the step cites read out where the two
                // differ (`Meeting::unfolded`).
                let unfolds = known.unfolds_step(step);
                if let Some(met) = link
                    .claim(known)
                    .and_then(|claim| {
                        known.alike_through(&claim, &at.written, Some(&unfolds))
                    })
                    .filter(|m| !m.carries_nothing())
                {
                    out.meetings.insert(link.line.line, met);
                }
                out.places.insert(link.line.line, at);
            }
            if let Some(k) = reading.at {
                out.facings.insert(
                    link.line.line,
                    super::super::citations::facing_of(
                        &reading.says[k].written,
                        &reading.said,
                        Some(&known.unfolds_step(step)),
                        known,
                    ),
                );
            }
        }
    }
    out
}

/// Where each calculation link citing a line stands in it, and which way it
/// faces it, by the link's line (`link_places`).
#[derive(Default)]
pub struct LinkPlaces {
    pub places: IndexMap<usize, FirstAt>,
    pub facings: IndexMap<usize, Option<Facing>>,
    /// How the line met the link, where not as written.
    pub meetings: IndexMap<usize, Meeting>,
}

/// A calculation link read against the line it cites: what the line says
/// (`Known::says`), the link as written in the standard order, and which
/// of the line's facts it is, the first alike, the step's cited defines
/// read out where the two differ (`alike_top`); None where the line is not
/// in scope or the link does not read.
pub(super) struct LinkReading {
    pub(super) says: Arc<[super::super::library::Said]>,
    pub(super) said: Node,
    pub(super) at: Option<usize>,
}

/// `LinkReading` of one link of `step`: what `check_chain_links` asks of
/// it, and where `link_places` finds it.
pub(super) fn link_reading(
    link: &Link,
    step: &Step,
    known: &Known,
    library: &Library,
) -> Option<LinkReading> {
    let scope = known.scope(step);
    let stated = scope.get(&link.line.cite)?;
    let claim = link.claim(known)?;
    let unfolds = known.unfolds_step(step);
    let said = claim.clone();
    let says = known.says(stated);
    let reading = Reading::with(&library.ctx, &unfolds);
    let at = says
        .iter()
        .position(|s| alike_top(&said, &s.written, reading));
    Some(LinkReading { says, said, at })
}

/// Each link of a calculation cites a line that says it.
///
/// `SYNTAX.md`: a link `rel t  L` cites one line whose claim is exactly the
/// previous term rel t, read either way round where it is an equation. A
/// line saying `a(0) = M` does not say `gcd(a(0), b(0)) = gcd(M, b(0))`:
/// that is a substitution, a step of its own. A line of several sentences,
/// or a conjunction, says each of them. A link naming `arithmetic` is
/// `check_closed_arithmetic`'s, and one citing a define is the define's
/// reading of the name.
pub fn check_chain_links(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
    scopes: &[FileScope],
) {
    let defines = define_labels(thm, scopes);
    for step in &thm.steps {
        for link in chain_links(&step.just, &thm.path) {
            let cite = &link.line.cite;
            // A link citing a define is what the define makes its name: with
            // the define written out, an equation's two sides are one.
            if defines.contains(cite.as_str()) {
                if let Some(None) = define_link_meeting(&link, known) {
                    report.say(
                        &thm.path,
                        link.line.line,
                        format!(
                            "{} is not what {cite} makes it",
                            link.line.quoted(&link.from)
                        ),
                    );
                }
                continue;
            }
            if cite == "arithmetic" || !known.scope(step).contains_key(cite) {
                continue;
            }
            // A link that does not read is the elaborator's to report.
            let Some(reading) = link_reading(&link, step, known, library) else {
                continue;
            };
            let said = reading.said;
            let lines: Vec<Node> =
                reading.says.iter().map(|s| s.written.clone()).collect();
            if reading.at.is_none() {
                report.say(
                    &thm.path,
                    link.line.line,
                    format!(
                        "a link of {} cites {cite}, which does not say {}; a link cites the line that states it, and a substitution is a step of its own",
                        step.called(),
                        link.line.quoted(&link.from)
                    ),
                );
                continue;
            }
            // What the link drops an identity element from is a number by
            // what the step names or the page says once, the link's own
            // letters among them.
            let step_parts = known.parts(step, library);
            let mut parts = Parts {
                facts: step_parts.facts.clone(),
                claims: vec![said.clone()],
                seed: Binding::new(),
                said_once: Vec::new(),
                unfolds: step_parts.unfolds.clone(),
            };
            let introduced = super::super::library::introduced(known, step);
            let typed = super::super::library::typed_in_scope(known, step);
            let points = super::super::library::points_introduced(known, step);
            said_once(
                &mut parts,
                &introduced,
                &points,
                &typed,
                known.shapes(),
                library,
                &known.sorts,
            );
            for walked in &parts.said_once {
                known.used_bare(step, &walked.used);
            }
            if let Some(left) =
                link_unsaid(&said, &lines, &parts.facts, &parts.cite(library)).first()
            {
                report.say(
                    &thm.path,
                    link.line.line,
                    format!(
                        "a link of {} drops an identity element from {}, which nothing the step names says is a number; a requires line of the step says it",
                        step.called(),
                        known.print(left)
                    ),
                );
            }
        }
    }
}

/// The name the define carrying `label` gives, or None: one this theorem
/// writes, one its file writes, or one its file imports under an alias.
pub(super) fn define_named(
    thm: &Theorem,
    label: &str,
    scopes: &[FileScope],
) -> Option<String> {
    // A recursion gives no one name.
    proof::in_scope(thm, scopes)
        .into_iter()
        .find(|d| d.label.as_deref() == Some(label))
        .and_then(|d| d.parts.name().map(|_| d.name))
}

/// The define by recursion this theorem writes under `label`, with the line
/// it is written on, or None where the label is another kind of define or
/// none.
pub(super) fn recursion_cited(
    thm: &Theorem,
    label: &str,
) -> Option<(Recursion, usize)> {
    let d = thm.defines.iter().find(|d| d.label == label)?;
    match define_parts(&d.text) {
        Built(DefineParts::Recursion(r)) => Some((r, d.line)),
        _ => None,
    }
}

/// A rule of a define by recursion whose head the arguments a claim writes
/// fit, and what it says the value there is (`rules_fitting`).
pub(super) struct RuleFitted {
    /// The rule's place among the define's rules, in the order written.
    pub(super) rule: usize,
    /// The rule's term as written.
    pub(super) written: Node,
    /// The rule's term with each letter its head binds put at the value
    /// the claim gives it.
    pub(super) term: Node,
    /// Each index the head binds a letter at, and each parameter over ℕ or
    /// ℕ₀ (`RecursionArgument::asks_member`), at the value the claim gives it, in bracket
    /// order.
    pub(super) indices: Vec<IndexValue>,
}

/// An index, or a parameter over ℕ or ℕ₀, a rule's head binds a letter
/// at, at a claim's value.
pub(super) struct IndexValue {
    /// The value, n of F(n + 1).
    pub(super) value: Node,
    /// The set the index runs over, ℕ₀.
    pub(super) domain: String,
}

/// The value a head argument binds its letter to, where `at` fits it: `0`
/// fits only `0`; `n + 2` fits `k + 2` at n, and `2` fits it at 0 where 0
/// is in the domain, 2 being 0 + 2 with its 0 dropped (`SYNTAX.md`, "An
/// identity element goes without saying"); anything fits a bare letter.
/// `Fit::No` where `at` does not fit: 3 is not 2 + 1 by any element
/// dropped.
enum Fit {
    Bound(Node),
    Fixed,
    No,
}

fn fit(head: &HeadArgument, at: &Node, argument: &RecursionArgument) -> Fit {
    let numeral = (at.notation() == NUMERAL)
        .then(|| at.text().parse::<u32>().ok())
        .flatten();
    match head {
        HeadArgument::Numeral(c) => match numeral == Some(*c) {
            true => Fit::Fixed,
            false => Fit::No,
        },
        HeadArgument::Step { by, .. } => {
            let plus = at.spelling() == PLUS
                && at.children().len() == 2
                && at.children()[1].notation() == NUMERAL
                && at.children()[1].text().parse::<u32>().ok() == Some(*by);
            if plus {
                Fit::Bound(at.children()[0].clone())
            } else if numeral == Some(*by) && argument.least() == 0 {
                Fit::Bound(Node::numeral("0"))
            } else {
                Fit::No
            }
        }
        HeadArgument::Letter(_) => Fit::Bound(at.clone()),
    }
}

/// The rules of the define by recursion giving `name` whose heads the
/// arguments `at` fit, in the order written, each with its term at them.
pub(super) fn rules_fitting(
    said: &Recursion,
    name: &str,
    at: &[Node],
    written: impl Fn(&RuleText) -> Written,
    env: Env,
    sorts: &Sorts,
) -> Checked<Vec<RuleFitted>> {
    let mut out = Vec::new();
    let local = recursion_sorts(said, sorts);
    for (place, rule) in said.rules.iter().enumerate() {
        if rule.name != name || rule.head.len() != at.len() {
            continue;
        }
        let mut put = Binding::new();
        let mut indices = Vec::new();
        let mut fits = true;
        for ((head, value), argument) in rule.head.iter().zip(at).zip(&said.arguments) {
            match fit(head, value, argument) {
                Fit::No => fits = false,
                Fit::Fixed => {}
                Fit::Bound(bound) => {
                    if argument.asks_member() {
                        indices.push(IndexValue {
                            value: bound.clone(),
                            domain: argument.domain.clone(),
                        });
                    }
                    put.insert(Symbol::of(&argument.letter), bound);
                }
            }
        }
        if !fits {
            continue;
        }
        let tree = written(&rule.rule).formula()?.read(env.g, &local)?;
        // Apart from a letter the rule binds, a sum's index among them.
        let term = substitute_apart_by(&tree, &put, &env.g.binders());
        out.push(RuleFitted {
            rule: place,
            written: tree,
            term,
            indices,
        });
    }
    Ok(out)
}

/// The sorts a recursion's rules are read with: each index a number.
pub(super) fn recursion_sorts(said: &Recursion, sorts: &Sorts) -> Sorts {
    let mut local = sorts.clone();
    for a in said
        .arguments
        .iter()
        .filter(|a| a.role == ArgumentRole::Index)
    {
        local.insert(Symbol::of(&a.letter), Sort::of("number"));
    }
    local
}

/// The value a term by cases takes where the facts say which case, with the
/// conditions passed to reach it, or why no case is said. A term not by
/// cases is its own value, passing none.
pub(super) enum Case {
    Value { value: Node, passed: Vec<Passed> },
    Unsaid(&'static str),
}

/// A condition passed on the way to a case: whether it holds or fails, and
/// the fact that says so.
pub(super) struct Passed {
    pub(super) holds: bool,
    pub(super) fact: Node,
    /// The condition as the define writes it, at the step's values.
    pub(super) condition: Node,
}

/// A condition is said where a fact is it, or denies it, as one formula
/// (`Known::alike`): `0 = b(k)` says the condition `b(k) = 0` holds.
pub(super) fn case_taken(
    node: &Node,
    parts: &Parts,
    wrappers: &FxIndexSet<NotationId>,
    known: &Known,
) -> Case {
    let facts = &parts.facts;
    let mut node = node.clone();
    let mut passed = Vec::new();
    while node.notation() == BY_CASES && node.children().len() == 3 {
        let (value, condition, rest) = (
            node.children()[0].clone(),
            node.children()[1].clone(),
            node.children()[2].clone(),
        );
        if let Some(f) = facts.iter().find(|f| known.alike_in(f, &condition, parts)) {
            passed.push(Passed {
                holds: true,
                fact: f.clone(),
                condition,
            });
            return Case::Value { value, passed };
        }
        if let Some(f) = facts.iter().find(|f| {
            wrappers.contains(&f.notation())
                && !f.children().is_empty()
                && known.alike_in(&f.children()[0], &condition, parts)
        }) {
            passed.push(Passed {
                holds: false,
                fact: f.clone(),
                condition,
            });
            node = rest;
            continue;
        }
        return Case::Unsaid(
            "no line it cites says whether a case's condition holds or fails",
        );
    }
    Case::Value {
        value: node,
        passed,
    }
}

/// How a step's equation is a define's value: its two sides one term as
/// written, whatever case holds; one side's case, taken by the conditions
/// passed, alike the other side; or neither, with why where a condition is
/// unsaid. The check (`check_define_citation`) and the record
/// (`define_cases`) both read a step by this.
pub(super) enum Given {
    AsWritten,
    Taken {
        passed: Vec<Passed>,
        /// Whether the side whose case is taken is the right one.
        turned: bool,
        /// How the case's value meets the other side (`Known::alike_how`).
        meeting: Option<Meeting>,
    },
    Not(Option<&'static str>),
}

pub(super) fn value_given(
    left: &Node,
    right: &Node,
    parts: &Parts,
    wrappers: &FxIndexSet<NotationId>,
    known: &Known,
) -> Given {
    // The two sides one term, each define the step cites read out where
    // they differ: the claim is the define's value as the define writes
    // it, whatever case holds, as `e(n) = s(D(f(n), n))` is where s is by
    // cases.
    if known.alike_in(left, right, parts) {
        return Given::AsWritten;
    }
    let reading = parts
        .unfolds
        .as_deref()
        .map(|u| matching::Reading::with(known.ctx, u));
    let mut why: Option<&'static str> = None;
    for (one, other, turned) in [(left, right, false), (right, left, true)] {
        // The define at the side's head read out once, its cases among it.
        let read = reading.and_then(|r| matching::head_read_out(one, r));
        match case_taken(read.as_ref().unwrap_or(one), parts, wrappers, known) {
            Case::Unsaid(reason) => why = why.or(Some(reason)),
            Case::Value { value, passed } => {
                let meeting =
                    known.alike_through(&value, other, parts.unfolds.as_deref());
                if meeting.is_some() {
                    return Given::Taken {
                        passed,
                        turned,
                        meeting,
                    };
                }
            }
        }
    }
    Given::Not(why)
}

/// What is wrong with a step's claim, read as one equation a define by
/// recursion gives; None where nothing is.
///
/// One side is a sequence at 0 or at X + 1, and the other is what the define
/// says it is there: the value at 0, or the rule at k + 1 with X for k, in
/// the case the cited lines say it is in. At X + 1 a cited line says X ∈ ℕ₀,
/// since the rule holds only at a step the index takes.
pub(super) fn recursion_equation(
    claims: &[Node],
    parts: &Parts,
    said: &Recursion,
    line: usize,
    known: &Known,
    wrappers: &FxIndexSet<NotationId>,
    equals: &FxIndexSet<NotationId>,
) -> Option<String> {
    recursion_taken(claims, parts, said, line, known, wrappers, equals).err()
}

/// The case of a define by recursion a step's claim takes, as
/// `recursion_equation` reads it: the conditions passed to reach it, which
/// side of the equation is the sequence's value, and how the value the
/// define gives meets the other side; or what is wrong with the claim.
pub(in crate::checker) struct RecursionTaken {
    pub(super) passed: Vec<Passed>,
    pub(super) turned: bool,
    pub(super) meeting: Option<Meeting>,
    /// The value the rule gives at the claim's point, the first tree of
    /// `meeting`: B(0, 0) + B(0, 0 + 1) of B(n + 1, k + 1) at B(1, 1).
    pub(super) value: Node,
    /// The claim's other side, the second tree of `meeting`.
    pub(super) other: Node,
    /// The function whose value the define gives, F of F(n + 1).
    pub(in crate::checker) name: String,
    /// Its arguments as the claim writes them, n + 1.
    pub(in crate::checker) args: Vec<Node>,
    /// The rule that gives the value, by its place among the define's
    /// rules in the order written.
    pub(in crate::checker) rule: usize,
    /// Each index the rule's head binds a letter at, n of F(n + 1), and
    /// each parameter over ℕ or ℕ₀ it binds, in bracket order: none at
    /// F(0).
    pub(in crate::checker) indices: Vec<IndexFact>,
    /// Each call the rule makes of the functions the define gives, and
    /// where it is below the rule's head.
    pub(in crate::checker) calls: Vec<CallBelow>,
}

/// An index a recursion's rule is taken at, with the fact among the step's
/// that says it is in the domain.
pub(in crate::checker) struct IndexFact {
    /// n.
    pub(in crate::checker) index: Node,
    /// n ∈ ℕ₀.
    pub(in crate::checker) fact: Node,
}

/// `recursion_equation`, with the case the claim takes where it is right.
pub(super) fn recursion_taken(
    claims: &[Node],
    parts: &Parts,
    said: &Recursion,
    line: usize,
    known: &Known,
    wrappers: &FxIndexSet<NotationId>,
    equals: &FxIndexSet<NotationId>,
) -> Result<RecursionTaken, String> {
    let sorts = &known.sorts;
    if claims.len() != 1 || !equals.contains(&claims[0].notation()) {
        return Err(
            "claims no one equation; a define says what its names are equal to"
                .to_string(),
        );
    }
    let mut why: Option<String> = Some(format!(
        "its claim has none of {} applied on either side",
        said.names.join(", ")
    ));
    let kids = &claims[0].children();
    let orders = [(&kids[0], &kids[1], false), (&kids[1], &kids[0], true)];
    for (one, other, turned) in orders {
        let Some(applied) = applied_call(one, &said.names) else {
            continue;
        };
        why = None;
        let name = applied.name;
        let rule = |text: &RuleText| text.written(&known.thm.path, line);
        let Ok(fitting) =
            rules_fitting(said, &name, applied.args, rule, known.env, sorts)
        else {
            continue; // `check_formulas` says it does not read
        };
        if fitting.is_empty() {
            let heads: Vec<String> =
                said.rules_of(&name).map(|r| r.head_written()).collect();
            why = Some(format!(
                "{} is given at {}, and nowhere else",
                name,
                heads.join(", ")
            ));
            continue;
        }
        'rules: for fitted in fitting {
            let mut indices = Vec::new();
            for index in &fitted.indices {
                let said_in = parts.facts.iter().find(|f| {
                    f.notation() == MEMBERSHIP
                        && f.children().len() == 2
                        && known.alike_in(&f.children()[0], &index.value, parts)
                        && f.children()[1].text() == index.domain
                });
                let Some(fact) = said_in else {
                    why = Some(format!(
                        "no line it cites says the index is in {}",
                        index.domain
                    ));
                    continue 'rules;
                };
                indices.push(IndexFact {
                    index: index.value.clone(),
                    fact: fact.clone(),
                });
            }
            // `check_recursions` says where a call is not below.
            let Some(calls) =
                calls_below(said, &said.rules[fitted.rule], &fitted.written)
            else {
                continue 'rules;
            };
            match case_taken(&fitted.term, parts, wrappers, known) {
                Case::Unsaid(reason) => {
                    why = Some(reason.to_string());
                    continue;
                }
                Case::Value { value: got, passed } => {
                    let meeting =
                        known.alike_through(&got, other, parts.unfolds.as_deref());
                    if meeting.is_some() {
                        return Ok(RecursionTaken {
                            passed,
                            turned,
                            meeting,
                            value: got,
                            other: other.clone(),
                            name: name.to_string(),
                            args: applied.args.to_vec(),
                            rule: fitted.rule,
                            indices,
                            calls,
                        });
                    }
                }
            }
        }
    }
    Err(match why {
        Some(why) if !why.is_empty() => {
            format!("claims a value it does not give: {why}")
        }
        _ => "claims a value it does not give".to_string(),
    })
}

/// A define by recursion says each value from the values below it.
///
/// Each call a rule makes of the functions the define gives is below the
/// rule's head: comparing the indices in bracket order, the call's are the
/// head's up to one that is smaller, and after it any term. `a(k + 1) :=
/// a(k + 1) + 1` says nothing, `a(0) := b(0)` goes round, and `a(k + 1) :=
/// a(k − 1)` reaches a value no rule has given. A parameter takes any term.
/// Each rule reads, since a rule that does not is a value nobody can cite.
///
/// A rule at k + 1 may name k itself, as `c(k + 1) := c(k) + k` does; a
/// value at 0 has no k to name.
pub fn check_recursions(report: &mut Report, thm: &Theorem, known: &Known) {
    for d in &thm.defines {
        let Built(DefineParts::Recursion(said)) = define_parts(&d.text) else {
            continue;
        };
        let local = recursion_sorts(&said, &known.sorts);
        let label = &d.label;
        for rule in &said.rules {
            let place = rule.head_written();
            let tree = match d
                .rule(&rule.rule)
                .formula()
                .and_then(|s| known.keep_read(&s, &local))
            {
                Ok(tree) => tree,
                Err(p) => {
                    report.say(
                        &thm.path,
                        d.line,
                        format!(
                            "define {label}: the rule for {place} does not read: {}",
                            p.message
                        ),
                    );
                    continue;
                }
            };
            for (head, argument) in rule.head.iter().zip(&said.arguments) {
                let HeadArgument::Numeral(c) = head else {
                    continue;
                };
                if names_letter_bare(&tree, &argument.letter, &said.names) {
                    report.say(
                        &thm.path,
                        d.line,
                        format!(
                            "define {label}: the value of {place} names {}, which has no value at {c}",
                            argument.letter
                        ),
                    );
                }
            }
            let not_below =
                calls_ordered(&said, rule, &tree)
                    .into_iter()
                    .find_map(|order| match order {
                        CallOrder::NotBelow(call) => Some(call),
                        CallOrder::Below(_) => None,
                    });
            if let Some(call) = not_below {
                report.say(
                    &thm.path,
                    d.line,
                    format!(
                        "define {label}: the rule for {place} names {}, which is not below {place}: a call's indices are the head's up to one that is smaller",
                        known.print(&call)
                    ),
                );
            }
        }
    }
}

/// Of each define by recursion, by its label, each rule's calls of the
/// functions the define gives, rule by rule in the order written, and where
/// each call is below its rule's head (`CheckedTheorem::recursion_calls`).
/// A define with a rule that does not read, or a call not below, is
/// `check_recursions`'s to report, and has none here.
pub fn recursion_calls(
    thm: &Theorem,
    known: &Known,
) -> IndexMap<String, Vec<Vec<CallBelow>>> {
    let mut out = IndexMap::new();
    'defines: for d in &thm.defines {
        let Built(DefineParts::Recursion(said)) = define_parts(&d.text) else {
            continue;
        };
        let local = recursion_sorts(&said, &known.sorts);
        let mut rules = Vec::new();
        for rule in &said.rules {
            let Ok(tree) = d
                .rule(&rule.rule)
                .formula()
                .and_then(|s| known.keep_read(&s, &local))
            else {
                continue 'defines;
            };
            let Some(calls) = calls_below(&said, rule, &tree) else {
                continue 'defines;
            };
            rules.push(calls);
        }
        out.insert(d.label.clone(), rules);
    }
    out
}

/// Each call `rule`, read as `tree`, makes of the functions the define
/// gives, in the order written, with where it is below the rule's head;
/// None where a call is not below, which `check_recursions` reports.
fn calls_below(
    said: &Recursion,
    rule: &RecursionRule,
    tree: &Node,
) -> Option<Vec<CallBelow>> {
    calls_ordered(said, rule, tree)
        .into_iter()
        .map(|order| match order {
            CallOrder::Below(below) => Some(below),
            CallOrder::NotBelow(_) => None,
        })
        .collect()
}

/// A call of one of the functions a recursion defines: `a(k)` or `C(n, k
/// + 1)` where the define names a or C.
pub(super) struct AppliedCall<'n> {
    pub(super) name: String,
    pub(super) args: &'n [Node],
}

/// `node` as a call of one of `names`; None where it is not one.
pub(super) fn applied_call<'n>(
    node: &'n Node,
    names: &[String],
) -> Option<AppliedCall<'n>> {
    let applied = matches!(node.notation(), APPLICATION | APPLICATION_TO_SEVERAL);
    let (head, args) = node.children().split_first()?;
    let named = head.is_name() && names.iter().any(|n| *n == head.text());
    (applied && named).then(|| AppliedCall {
        name: head.text().to_string(),
        args,
    })
}

/// Whether `node` writes the letter `letter` anywhere but as the very
/// argument of a call of one of `names`: in `a(k) + k` the second k stands
/// bare, and in `a(k)` none does, a call standing wherever it stands being
/// `calls_ordered`'s to judge. Asked by where each letter stands, since two
/// occurrences of one letter are one leaf.
fn names_letter_bare(node: &Node, letter: &str, names: &[String]) -> bool {
    if node.is_name() && node.text() == letter {
        return true;
    }
    let called = applied_call(node, names).is_some();
    node.children()
        .iter()
        .enumerate()
        .filter(|(at, child)| !(called && *at >= 1 && child.is_name()))
        .any(|(_, child)| names_letter_bare(child, letter, names))
}

/// Whether a call of a recursion's functions is below the head of the rule
/// it stands in (`calls_ordered`).
pub(super) enum CallOrder {
    Below(CallBelow),
    /// The call as the rule writes it.
    NotBelow(Node),
}

/// How one argument of a call stands to the head's argument at its place.
enum Compared {
    Below,
    Same,
    Not,
}

/// Each call `tree`, the term of `rule`, makes of the functions `said`
/// gives, in the order written, and whether it is below the rule's head.
pub(super) fn calls_ordered(
    said: &Recursion,
    rule: &RecursionRule,
    tree: &Node,
) -> Vec<CallOrder> {
    let mut out = Vec::new();
    for node in walk(slice::from_ref(tree)) {
        let Some(call) = applied_call(&node, &said.names) else {
            continue;
        };
        let mut below = None;
        if call.args.len() == rule.head.len() {
            for (at, argument) in said.arguments.iter().enumerate() {
                if argument.role != ArgumentRole::Index {
                    continue;
                }
                match compared(&call.args[at], &rule.head[at], argument) {
                    Compared::Same => continue,
                    Compared::Not => break,
                    Compared::Below => {
                        below = Some(CallBelow {
                            call: node.clone(),
                            at,
                            head: rule.head[at].clone(),
                            argument: call.args[at].clone(),
                        });
                        break;
                    }
                }
            }
        }
        out.push(match below {
            Some(below) => CallOrder::Below(below),
            None => CallOrder::NotBelow(node.clone()),
        });
    }
    out
}

/// How a call's argument `at` stands to the head's argument `head` at the
/// place of the index `argument`: below where it is less at every value the
/// head's letter takes, the same where it is the head's argument written
/// alike.
fn compared(at: &Node, head: &HeadArgument, argument: &RecursionArgument) -> Compared {
    let least = argument.least();
    let numeral = (at.notation() == NUMERAL)
        .then(|| at.text().parse::<u32>().ok())
        .flatten();
    let letter_alone = at.is_name() && at.text() == argument.letter;
    // `k + i`: the index's letter plus a numeral.
    let plus = (at.spelling() == PLUS
        && at.children().len() == 2
        && at.children()[0].is_name()
        && at.children()[0].text() == argument.letter
        && at.children()[1].notation() == NUMERAL)
        .then(|| at.children()[1].text().parse::<u32>().ok())
        .flatten();
    match head {
        HeadArgument::Numeral(c) => match numeral {
            Some(n) if n == *c => Compared::Same,
            Some(n) if n >= least && n < *c => Compared::Below,
            _ => Compared::Not,
        },
        HeadArgument::Step { by, .. } => {
            if letter_alone {
                return Compared::Below;
            }
            match (plus, numeral) {
                (Some(i), _) if i == *by => Compared::Same,
                (Some(i), _) if i < *by => Compared::Below,
                (_, Some(n)) if n >= least && n < least + by => Compared::Below,
                _ => Compared::Not,
            }
        }
        HeadArgument::Letter(_) => match letter_alone {
            true => Compared::Same,
            false => Compared::Not,
        },
    }
}

/// A step citing a define claims what the define says the name is.
///
/// The claim is an equation with the name on one side, applied or not, and
/// its value on the other, in either order. Written out, the two sides are
/// one term. Where the define is by cases, the lines the step cites say
/// which case it is in, by its condition or that condition's negation, and
/// the value is the one that case gives: `h(t) = g⁻¹(t)` cites D2 from a
/// line saying t ∉ C.
pub fn check_define_citation(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
    scopes: &[FileScope],
) {
    let env = library.env;
    let wrappers = wrappers(env);
    for step in &thm.steps {
        let just = &step.just;
        if just.head != Head::Define {
            continue;
        }
        let label = just.defined.clone().unwrap_or_default();
        let say = format!("{} cites {label}", step.called());
        if let Some((recursion, line)) = recursion_cited(thm, &label) {
            let parts = known.parts(step, library);
            if let Some(why) = recursion_equation(
                &parts.claims,
                &parts,
                &recursion,
                line,
                known,
                &wrappers,
                &library.ctx.equations,
            ) {
                report.say(&thm.path, just.line, format!("{say} and {why}"));
            }
            continue;
        }
        let Some(name) = define_named(thm, &label, scopes) else {
            report.say(
                &thm.path,
                just.line,
                format!("{say}, which no define in scope carries"),
            );
            continue;
        };
        let parts = known.parts(step, library);
        let written: Result<Vec<Node>, _> = step
            .claim
            .sentences()
            .iter()
            .map(|s| known.parse(s))
            .collect();
        let Ok(written) = written else {
            continue;
        };
        // A define with a parameter says what its function is on, as well as
        // what its name is equal to (`METAMATH.md`).
        if parts.claims.len() == 1
            && written.len() == 1
            && library
                .ctx
                .functions_on
                .contains(&parts.claims[0].notation())
        {
            // The subject as written: the claim's parts have the defined
            // name written out, and h is then the function it names.
            let subject = written[0].children().first();
            if !subject.is_some_and(|s| s.is_name() && s.text() == name) {
                report.say(
                    &thm.path,
                    just.line,
                    format!("{say} and claims that something other than {name} is a function on a set"),
                );
            }
            continue;
        }
        if parts.claims.len() != 1
            || written.len() != 1
            || !library.ctx.equations.contains(&parts.claims[0].notation())
        {
            report.say(
                &thm.path,
                just.line,
                format!("{say} and claims no one equation; a define says what its name is equal to, and a define with a parameter what its function is on"),
            );
            continue;
        }
        let named: BTreeSet<String> = written[0]
            .walk()
            .iter()
            .filter(|n| n.is_name())
            .map(|n| n.text().to_string())
            .collect();
        if !named.contains(&name) {
            report.say(
                &thm.path,
                just.line,
                format!("{say} and its claim never names {name}"),
            );
            continue;
        }
        let (left, right) = (
            &parts.claims[0].children()[0],
            &parts.claims[0].children()[1],
        );
        if let Given::Not(why) = value_given(left, right, &parts, &wrappers, known) {
            let tail = why.map(|w| format!(": {w}")).unwrap_or_default();
            report.say(
                &thm.path,
                just.line,
                format!("{say} and claims a value it does not give{tail}"),
            );
        }
    }
}

/// Of each step citing a define whose claim is one equation, how the
/// define's value at the side it names meets the other side, the step's
/// defines read out where the two differ (`CheckedTheorem::value_meetings`),
/// as `value_given` and `recursion_taken` read the step; by the step's line.
pub fn value_meetings(
    thm: &Theorem,
    library: &Library,
    known: &Known,
    recursions: &IndexMap<usize, RecursionTaken>,
) -> IndexMap<usize, Meeting> {
    let wrappers = wrappers(library.env);
    let mut out = IndexMap::new();
    for step in thm.steps.iter().filter(|s| s.just.head == Head::Define) {
        let label = step.just.defined.as_deref().unwrap_or_default();
        let met = match recursion_cited(thm, label) {
            Some(_) => recursions
                .get(&step.just.line)
                .and_then(|taken| taken.meeting.clone()),
            None => {
                let parts = known.parts(step, library);
                match parts.claims.as_slice() {
                    [claim] => value_met(claim, &parts, &wrappers, library, known),
                    _ => None,
                }
            }
        };
        if let Some(met) = met {
            out.insert(step.just.line, met);
        }
    }
    out
}

/// How the define's value at the side of `claim`, one equation, that has a
/// define the step cites at its head meets the other side: the define read
/// out there once, its case taken as `value_given` takes it, and the two
/// met with the step's defines read out where they differ. The left side
/// is tried first, as `value_given` tries it. None where the claim is no
/// equation, or neither side's value meets the other.
pub(in crate::checker) fn value_met(
    claim: &Node,
    parts: &Parts,
    wrappers: &FxIndexSet<NotationId>,
    library: &Library,
    known: &Known,
) -> Option<Meeting> {
    if !library.ctx.equations.contains(&claim.notation()) {
        return None;
    }
    let unfolds = parts.unfolds.as_deref()?;
    let reading = matching::Reading::with(known.ctx, unfolds);
    let [left, right] = claim.children() else {
        return None;
    };
    for (one, other) in [(left, right), (right, left)] {
        let Some(read) = matching::head_read_out(one, reading) else {
            continue;
        };
        let Case::Value { value, .. } = case_taken(&read, parts, wrappers, known)
        else {
            continue;
        };
        if let Some(met) = known.alike_through(&value, other, Some(unfolds)) {
            return Some(met);
        }
    }
    None
}

/// Of each step citing a define by cases whose value it claims in one case,
/// the conditions it passes to reach it, each placed in the line the step
/// cites that says it holds or fails, and how the case's value meets the
/// other side (`CheckedTheorem::define_cases`), as `check_define_citation`
/// reads the step; by the step's line.
pub fn define_cases(
    thm: &Theorem,
    library: &Library,
    known: &Known,
    recursions: &IndexMap<usize, RecursionTaken>,
) -> IndexMap<usize, TakenCase> {
    let wrappers = wrappers(library.env);
    let defines = define_labels(thm, known.env.scopes);
    let mut out = IndexMap::new();
    for step in thm.steps.iter().filter(|s| s.just.head == Head::Define) {
        let label = step.just.defined.as_deref().unwrap_or_default();
        let parts = known.parts(step, library);
        if recursion_cited(thm, label).is_some() {
            // A recursion's rule by cases, in the case the lines say.
            let Some(taken) = recursions.get(&step.just.line) else {
                continue;
            };
            if !taken.passed.is_empty() {
                out.insert(
                    step.just.line,
                    TakenCase {
                        passed: placed_conditions(step, &taken.passed, known),
                        turned: taken.turned,
                        meeting: taken.meeting.clone(),
                    },
                );
            }
            continue;
        }
        let [claim] = parts.claims.as_slice() else {
            continue;
        };
        if let Some(taken) = case_of(step, claim, &parts, &wrappers, library, known) {
            out.insert(step.just.line, taken);
        }
    }
    // A calculation link citing a define by cases is read as such a step is:
    // its equation's two sides, the conditions in the step's facts.
    for step in &thm.steps {
        for link in chain_links(&step.just, &thm.path) {
            let cite = link.line.cite.as_str();
            if !defines.contains(cite) || recursion_cited(thm, cite).is_some() {
                continue;
            }
            let Some(claim) = link.claim(known) else {
                continue;
            };
            let parts = known.parts(step, library);
            if let Some(taken) =
                case_of(step, &claim, &parts, &wrappers, library, known)
            {
                out.insert(link.line.line, taken);
            }
        }
    }
    out
}

/// Of each step citing a define by recursion that `check_define_citation`
/// accepts, the value it takes and the index the rule is taken at
/// (`recursion_taken`), by the step's line.
pub(in crate::checker) fn recursions_taken(
    thm: &Theorem,
    library: &Library,
    known: &Known,
) -> IndexMap<usize, RecursionTaken> {
    let wrappers = wrappers(library.env);
    let mut out = IndexMap::new();
    for step in thm.steps.iter().filter(|s| s.just.head == Head::Define) {
        let label = step.just.defined.as_deref().unwrap_or_default();
        let Some((recursion, line)) = recursion_cited(thm, label) else {
            continue;
        };
        let parts = known.parts(step, library);
        if let Ok(taken) = recursion_taken(
            &parts.claims,
            &parts,
            &recursion,
            line,
            known,
            &wrappers,
            &library.ctx.equations,
        ) {
            out.insert(step.just.line, taken);
        }
    }
    out
}

/// Which side of the equation each step citing a define of a name or a
/// function has the define at (`CheckedTheorem::define_sides`), by the
/// step's line; `check_define_citation` reads the same claim. The name is a
/// side's head where the side is the name or the name applied; where both
/// sides are, `G(0) = F(0 + 1)` of a recursion, the side whose value the
/// define gives as the other side (`recursion_taken`, `value_given`).
pub fn define_sides(
    thm: &Theorem,
    library: &Library,
    known: &Known,
    recursions: &IndexMap<usize, RecursionTaken>,
) -> IndexMap<usize, DefineSide> {
    let wrappers = wrappers(library.env);
    let mut out = IndexMap::new();
    for step in thm.steps.iter().filter(|s| s.just.head == Head::Define) {
        let label = step.just.defined.as_deref().unwrap_or_default();
        let parts = known.parts(step, library);
        // A recursion names each sequence it defines.
        let (names, by_value) = match recursion_cited(thm, label) {
            Some((recursion, _)) => {
                let turned = recursions.get(&step.just.line).map(|taken| taken.turned);
                (recursion.names, turned)
            }
            None => match define_named(thm, label, known.env.scopes) {
                Some(name) => {
                    let turned = match parts.claims.as_slice() {
                        [claim]
                            if library.ctx.equations.contains(&claim.notation()) =>
                        {
                            match value_given(
                                &claim.children()[0],
                                &claim.children()[1],
                                &parts,
                                &wrappers,
                                known,
                            ) {
                                Given::Taken { turned, .. } => Some(turned),
                                _ => None,
                            }
                        }
                        _ => None,
                    };
                    (vec![name], turned)
                }
                None => continue,
            },
        };
        let sentences = step.claim.sentences();
        let [sentence] = sentences.as_slice() else {
            continue;
        };
        let Ok(written) = known.parse(sentence) else {
            continue;
        };
        // The equation a "for all" says of each member is the one.
        let Some(EquationSides { left, right }) = equation_sides(&written) else {
            continue;
        };
        // E(r, s) of a matrix a define writes entry by entry applies it as
        // f(x) does (`matching::applies`).
        let heads = |side: &Node| match side.notation() {
            _ if matching::applies(side) => side
                .children()
                .first()
                .is_some_and(|f| f.is_name() && names.contains(&f.text().to_string())),
            _ => side.is_name() && names.contains(&side.text().to_string()),
        };
        let side = match (heads(left), heads(right), by_value) {
            (true, true, Some(true)) => DefineSide::Right,
            (true, _, _) => DefineSide::Left,
            (false, true, _) => DefineSide::Right,
            (false, false, _) => DefineSide::Inside,
        };
        out.insert(step.just.line, side);
    }
    out
}

/// Which way `claim` faces the equation a define of a name says
/// (`define_equation`), as `facing_of` meets the two. None for a define of
/// a function or a recursion, which says no one equation, and where no side
/// meets.
pub(in crate::checker) fn define_named_facing(
    thm: &Theorem,
    step: &Step,
    label: &str,
    claim: &Node,
    known: &Known,
) -> Option<Facing> {
    let named = define_equation(thm, step, label, known)?;
    super::super::citations::facing_of(&named, claim, None, known)
}

/// Which way a chain's link `said`, citing the define `label`, faces the
/// define's equation (`ChainLink::define_facing`). A define of a name says
/// one equation, which the link is met with (`define_named_facing`). A
/// define of a function says its equation at each argument, its
/// application on the left: the link faces it as its sides met with the
/// define read out (`met`, `define_equation_meeting`), straight where the
/// meeting read out the link's left side whole, `h(x) = 2·x`, and turned
/// where it read out its right, `2·x = h(x)`. None where it read out
/// neither side whole, or both, or the sides did not meet.
pub(in crate::checker) fn define_link_facing(
    thm: &Theorem,
    step: &Step,
    label: &str,
    said: &Node,
    met: Option<&Meeting>,
    known: &Known,
) -> Option<Facing> {
    if let Some(named) = define_equation(thm, step, label, known) {
        return super::super::citations::facing_of(&named, said, None, known);
    }
    let read_whole = |tree: Tree| {
        met.is_some_and(|m| {
            m.changes(tree).iter().any(|c| {
                c.at.is_empty() && matches!(c.rewrite, matching::Rewrite::ReadOut(_))
            })
        })
    };
    match (read_whole(Tree::First), read_whole(Tree::Second)) {
        (true, false) => Some(Facing::Straight),
        (false, true) => Some(Facing::Turned),
        _ => None,
    }
}

/// Which way each calculation link citing a define of a name, and each step
/// citing one, faces the define's equation (`CheckedTheorem::define_facings`),
/// by the link's line or the line of the step's justification.
pub fn define_facings(thm: &Theorem, known: &Known) -> IndexMap<usize, Facing> {
    let defines = define_labels(thm, known.env.scopes);
    let mut out = IndexMap::new();
    for step in &thm.steps {
        for link in chain_links(&step.just, &thm.path) {
            let cite = link.line.cite.as_str();
            if !defines.contains(cite) {
                continue;
            }
            let Some(claim) = link.claim(known) else {
                continue;
            };
            if let Some(facing) = define_named_facing(thm, step, cite, &claim, known) {
                out.insert(link.line.line, facing);
            }
        }
        if step.just.head != Head::Define {
            continue;
        }
        let label = step.just.defined.as_deref().unwrap_or_default();
        let Some(claim) = known.whole_as_written(&step.claim) else {
            continue;
        };
        if let Some(facing) = define_named_facing(thm, step, label, &claim, known) {
            out.insert(step.just.line, facing);
        }
    }
    out
}

/// The case of a define by cases that `claim`, one equation, takes as
/// `value_given` reads it, with each condition it passes placed among the
/// lines `step` cites (`fact_placed`); None where the claim is no equation,
/// takes no case, or passes no condition.
pub(in crate::checker) fn case_of(
    step: &Step,
    claim: &Node,
    parts: &Parts,
    wrappers: &FxIndexSet<NotationId>,
    library: &Library,
    known: &Known,
) -> Option<TakenCase> {
    if !library.ctx.equations.contains(&claim.notation()) {
        return None;
    }
    let Given::Taken {
        passed,
        turned,
        meeting,
    } = value_given(
        &claim.children()[0],
        &claim.children()[1],
        parts,
        wrappers,
        known,
    )
    else {
        return None;
    };
    if passed.is_empty() {
        return None;
    }
    Some(TakenCase {
        passed: placed_conditions(step, &passed, known),
        turned,
        meeting,
    })
}

/// Each condition passed, placed in the line the step cites that says it
/// holds or fails (`fact_placed`).
fn placed_conditions(
    step: &Step,
    passed: &[Passed],
    known: &Known,
) -> Vec<PassedCondition> {
    passed
        .iter()
        .map(|p| {
            let met = fact_met(step, &p.fact, known);
            let unfolds = known.unfolds_step(step);
            PassedCondition {
                holds: p.holds,
                said_by: met.as_ref().map(|m| m.at.clone()),
                meeting: met
                    .and_then(|m| condition_met(p, &m.written, &unfolds, known)),
            }
        })
        .collect()
}

/// How a line's part as the page writes it, `written`, meets the condition
/// `passed` passes, `written` the first tree: the condition itself where it
/// holds, and what a denial denies where it fails, `0 = b(k)` of
/// `¬(0 = b(k))` for the condition `b(k) = 0`; the step's defines, `unfolds`,
/// read out where the two differ. None where the two do not meet.
fn condition_met(
    passed: &Passed,
    written: &Node,
    unfolds: &Unfolds,
    known: &Known,
) -> Option<Meeting> {
    if passed.holds {
        return known.alike_through(written, &passed.condition, Some(unfolds));
    }
    let denied = written.children().first()?;
    known
        .alike_through(denied, &passed.condition, Some(unfolds))
        .map(|m| m.within(Tree::First, 0))
}

/// Where in a line the step cites the fact stands, the first line that says
/// it, placed as a citation's facts are (`FirstAt`); None where no line the
/// step cites says it, a requires line's fact among them.
pub(in crate::checker) fn fact_placed(
    step: &Step,
    fact: &Node,
    known: &Known,
) -> Option<FirstAt> {
    fact_met(step, fact, known).map(|m| m.at)
}

/// Where a fact stands in a line the step cites, and the line's part there
/// as the page writes it (`fact_met`).
struct FactMet {
    at: FirstAt,
    written: Node,
}

/// `fact_placed`, with the line's part as the page writes it.
fn fact_met(step: &Step, fact: &Node, known: &Known) -> Option<FactMet> {
    let scope = known.scope(step);
    let unfolds = known.unfolds_step(step);
    let met_on = |line: &str, stated: &library::Stated| {
        let says = known.says(stated);
        let s = says.iter().find(|s| {
            known
                .alike_through(&s.written, fact, Some(&unfolds))
                .is_some()
        })?;
        let at = super::super::citations::placed(
            line,
            s,
            &says,
            known.sentence_count(stated),
        )?;
        Some(FactMet {
            at,
            written: s.written.clone(),
        })
    };
    // The lines the step names, then its requires lines, under the
    // record's names for them (`requires_label`).
    step.just
        .refs
        .iter()
        .find_map(|r| met_on(r, scope.get(r)?))
        .or_else(|| {
            step.requires.iter().find_map(|r| {
                let stated = library::Stated::Written(r.fact.clone());
                met_on(&requires_label(r.line), &stated)
            })
        })
}
