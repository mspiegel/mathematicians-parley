//! Every partial operation a line writes shows its condition (`DATABASE.md`,
//! condition; `SYNTAX.md`): a quotient its divisor not zero, a square root
//! its radicand at least 0, a logarithm its argument positive. A step's
//! claim, a requires line's fact and a row's are each asked, as written;
//! a condition is shown by the short list or by a line the claim rests
//! on, a line it cites, a requires line, or what the line itself says, in
//! another sentence or by a binder or an "if" it opens.

use super::super::conditions::{Ask, Condition, Conditions, PartAsked};
use super::super::record::{
    Absolute, ConditionBy, ConditionPart, PartialCondition, Sign, StatedIn,
};
use super::*;
use crate::checker::library::{membership_places, part_pair, part_places};
use crate::checker::shapes::WrittenAt;
use crate::citing::{self, Introduced, NonzeroHow};
use crate::corpus::DefineLine;
use crate::formula::page;
use crate::matching::Defined;
use crate::methods::membership::{self as members, Facts, Range, Summed};
use crate::notations::{
    ABSOLUTE_VALUE, APPLICATION, AT_MOST, CLOSED_INTERVAL, CONDITIONAL, EMPTY_SET,
    EQUALITY, IMPLICATION, INTEGERS, INTEGER_RANGE, LESS, LOGICAL_NOT, MAP,
    MATRIX_SIGMA, MEMBERSHIP, MINUS, NATURALS, NATURALS0, OPEN_INTERVAL, PERMUTATIONS,
    REAL_POWER, SET_BUILDER, SINGLETON, SUM_OVER, SUM_OVER_CONDITION, THERE_IS,
    THERE_IS_SOME, UNARY_MINUS, UNION, WITHOUT,
};
use crate::sorts;
use crate::targets::{shape_part, ShapeWord};
use std::ptr;
use std::slice;

/// One partial operation a claim writes, and what its condition asks there.
struct Asked {
    /// The line the claim's reason is on, where a problem is said.
    line: usize,
    /// The claim as a problem names it: "step 5", "a requires line of step 5".
    what: String,
    applied: Node,
    asks: Node,
    /// How it is shown; None where nothing shows it.
    parts: Option<Vec<ConditionPart>>,
}

/// Each partial operation a step's claim, a requires line or a row writes
/// shows its condition (`DATABASE.md`, condition).
pub fn check_conditions(
    report: &mut Report,
    thm: &Theorem,
    known: &Known,
    targets: &Targets,
    table: &Conditions,
) {
    for a in asked(thm, known, targets, table) {
        if a.parts.is_some() {
            continue;
        }
        report.say(
            &thm.path,
            a.line,
            format!(
                "{} writes {}, which asks {}, and nothing it cites or requires says so",
                a.what,
                known.print(&a.applied),
                known.print(&a.asks)
            ),
        );
    }
}

/// Each partial operation the rule of `d`, a define its file writes outside
/// its theorems, writes shows its condition at every member of the define's
/// domain. Nothing stands above such a define, so the domain is all that
/// can show it. `thm` is the theorem `d` is read in as the one let of
/// (`Checking::check_file_define_conditions`), and `defined` the rule with
/// the defines above it written out (`sorts::file_define`).
pub fn check_file_define(
    report: &mut Report,
    d: &DefineLine,
    defined: &Defined,
    known: &Known,
    targets: &Targets,
    table: &Conditions,
) {
    let thm = known.thm;
    let step = thm
        .step_after(d.line)
        .and_then(|after| d.as_step(after, &thm.names));
    let (Some(step), Some(rule)) = (step, said_of_rule(defined, known)) else {
        return;
    };
    let whole = format!("define {}", d.label);
    let at = ClosureClaim::step(&step);
    let read = at.read_as(rule.clone(), known, targets, true);
    let mut out = Vec::new();
    nodes_asked(
        &at,
        &read,
        &[rule],
        &whole,
        None,
        known,
        targets,
        table,
        &mut out,
    );
    for a in out.iter().filter(|a| a.parts.is_none()) {
        report.say(
            &d.path,
            d.line,
            format!(
                "{} writes {}, which asks {}, and its domain does not say so",
                a.what,
                known.print(&a.applied),
                known.print(&a.asks)
            ),
        );
    }
}

/// Each partial operation the claims write, by the line the claim's reason
/// is on, with how its condition is shown (`CheckedTheorem::conditions`).
pub fn conditions(
    thm: &Theorem,
    known: &Known,
    targets: &Targets,
    table: &Conditions,
) -> IndexMap<usize, Vec<PartialCondition>> {
    let mut out: IndexMap<usize, Vec<PartialCondition>> = IndexMap::new();
    for a in asked(thm, known, targets, table) {
        if let Some(parts) = a.parts {
            out.entry(a.line).or_default().push(PartialCondition {
                applied: a.applied,
                asks: a.asks,
                parts,
            });
        }
    }
    out
}

/// What the claim and the reading of it share while the claim is walked.
struct Reading<'r> {
    at: &'r ClosureClaim<'r>,
    held: &'r MembershipIn,
    known: &'r Known<'r>,
    targets: &'r Targets,
    table: &'r Conditions,
    what: &'r str,
    /// The place in the claim its block's lines speak of, where a `proof`
    /// step's requires lines name them (`Within`).
    within: Option<&'r WithinAt<'r>>,
}

/// A `proof` step's requires lines that name lines its own block proves
/// (`Step::requires_within`): what they say holds at the block's `let`,
/// an arbitrary member, so of every member the claim's "for all" ranges
/// over. Where the block also opens with `assume`, its lines may rest on
/// the assumption, so they are read only in the claim's "then" part, where
/// the "if" part holds.
struct Within {
    facts: Vec<WithinFact>,
    under_assume: bool,
}

/// A fact a `proof` step's requires line naming its block says, with the
/// page line the requires line is on.
#[derive(Clone)]
struct WithinFact {
    fact: Node,
    line: usize,
}

/// `Within`'s facts, and the node of the claim they are said at: the body
/// under the claim's "for all"s, or its "then" part.
struct WithinAt<'w> {
    facts: &'w [WithinFact],
    at: &'w Node,
}

impl Within {
    /// The requires lines of `step` naming lines of its own block, read;
    /// None for a step with none, or one that is no `proof` step, whose
    /// such lines `check_requires_within` refuses.
    fn of(step: &Step, known: &Known) -> Option<Within> {
        if step.requires_within.is_empty() || !step.just.head.is(Method::Proof) {
            return None;
        }
        let mut facts = Vec::new();
        for r in &step.requires_within {
            let Some(said) = known.whole_as_written(&r.fact) else {
                continue;
            };
            for fact in known.conjuncts(&said) {
                facts.push(WithinFact { fact, line: r.line });
            }
        }
        let under_assume = step.openers.iter().any(|o| o.kind == Intro::Assume);
        Some(Within {
            facts,
            under_assume,
        })
    }

    /// The node of `claim` the facts are said at: below its "for all"s, and
    /// below its "if" where the block assumes; None where the claim has no
    /// such shape, which the `proof` method's own check reports.
    fn at<'c>(&self, claim: &'c Node) -> Option<&'c Node> {
        let mut node = claim;
        let mut bound = false;
        while let (FOR_ALL, [_, _, body]) = (node.notation(), node.children()) {
            node = body;
            bound = true;
        }
        if !bound {
            return None;
        }
        if self.under_assume {
            let (IMPLICATION | CONDITIONAL, [_, then]) =
                (node.notation(), node.children())
            else {
                return None;
            };
            node = then;
        }
        Some(node)
    }
}

/// What stands at a place in the claim: the letters the binders above it
/// introduce, and the facts the line says there, its other sentences and
/// what a binder or an "if" above says.
#[derive(Clone)]
struct Place {
    letters: Introduced,
    ranged: IndexMap<String, Range>,
    opened: Vec<Node>,
    /// What a `proof` step's requires lines naming its block say here
    /// (`Within`).
    within: Vec<WithinFact>,
    /// Terms a line the claim rests on says have a value here, whose
    /// operations nothing asks again: (−1)^j/(2j + 1) inside "for all
    /// j ∈ ℕ₀, …" where a cited line says it is in ℝ at every j.
    valued: Vec<Node>,
}

fn asked(
    thm: &Theorem,
    known: &Known,
    targets: &Targets,
    table: &Conditions,
) -> Vec<Asked> {
    let mut out = Vec::new();
    for step in &thm.steps {
        step_asked(step, &thm.path, known, targets, table, &mut out);
    }
    statement_asked(thm, known, targets, table, &mut out);
    for d in &thm.defines {
        define_asked(d, thm, known, targets, table, &mut out);
    }
    out
}

/// The operations the statement's `assume` lines write, and their requires
/// lines, each read as the step it would be (`Theorem::assumed_steps`).
fn statement_asked(
    thm: &Theorem,
    known: &Known,
    targets: &Targets,
    table: &Conditions,
    out: &mut Vec<Asked>,
) {
    for step in thm.assumed_steps() {
        step_asked(&step, &thm.path, known, targets, table, out);
    }
}

/// The operations a naming let's rule writes, and its requires lines, read
/// as the step the let would be (`DefineLine::as_step`): a function's rule
/// at a member of its domain, shown by the let's requires lines or by
/// what its reason cites, into `out`. The rule is the tree the let is read
/// as where a step cites it, its arguments with the sorts their domains
/// give them, and not the step's text, whose parts read alone do not know
/// them. A let below every step names nothing a step uses, and a rule that
/// does not read is `check_formulas`'s to report.
fn define_asked(
    d: &DefineLine,
    thm: &Theorem,
    known: &Known,
    targets: &Targets,
    table: &Conditions,
    out: &mut Vec<Asked>,
) {
    let Some(mut step) = thm
        .step_after(d.line)
        .and_then(|after| d.as_step(after, &thm.names))
    else {
        return;
    };
    // A let in the statement rests on the statement's lines above it, as
    // an `assume` there does (`Theorem::assumed_steps`).
    step.just.refs.extend(thm.statement_above(d.line));
    let Some(rule) = rule_read(d, thm, known) else {
        return;
    };
    let whole = format!("let {}", d.label);
    let at = ClosureClaim::step(&step);
    let read = at.read_as(rule.clone(), known, targets, true);
    nodes_asked(
        &at,
        &read,
        &[rule],
        &whole,
        None,
        known,
        targets,
        table,
        out,
    );
    let required = format!("a requires line of let {}", d.label);
    for req in &step.requires {
        let at = ClosureClaim::requires(&step, req);
        claim_asked(&at, &required, None, known, targets, table, out);
    }
}

/// The let's rule as a step citing it reads it (`sorts::cited_defines`), at
/// every member of a function's domain, `for all x ∈ D, rule`; None for a
/// recursion or a phrase, and for a rule that does not read.
fn rule_read(d: &DefineLine, thm: &Theorem, known: &Known) -> Option<Node> {
    let Built(DefineParts::One(one)) = define_parts(&d.text) else {
        return None;
    };
    let cited =
        sorts::cited_defines(thm, known.env, &known.sorts, slice::from_ref(&d.label));
    said_of_rule(cited.get(&one.name)?, known)
}

/// What a define's rule says, at every member of a function's domain, `for
/// all x ∈ D, rule`.
fn said_of_rule(defined: &Defined, known: &Known) -> Option<Node> {
    match defined {
        Defined::Term(body) => Some(body.clone()),
        Defined::Rule(r) => {
            let mut body = r.body.clone();
            for p in r.read.iter().rev() {
                body = page::made_as(
                    known.env.g,
                    "for all _ ∈ _, _",
                    vec![p.name.clone(), p.domain.clone(), body],
                )?;
            }
            Some(body)
        }
    }
}

/// Whether the step's claim says again what lines already written say,
/// whose operations were asked where those lines were written: a restate
/// or a join, of the lines it names; `cases`, of what each case ends on;
/// and `obtain ξ from line N`, of line N's body at ξ. An obtain from an
/// item claims the item's conclusion, which no line of the proof wrote.
pub(in crate::checker) fn says_again(step: &Step) -> bool {
    let head = &step.just.head;
    head.is(Method::Restate)
        || head.is(Method::Join)
        || head.is(Method::Cases)
        || (head.is(Method::Obtain) && step.just.obtained_from.is_none())
}

/// The operations one step writes, in its claim, its requires lines and
/// its rows, into `out`.
fn step_asked(
    step: &Step,
    path: &str,
    known: &Known,
    targets: &Targets,
    table: &Conditions,
    out: &mut Vec<Asked>,
) {
    if !says_again(step) {
        let whole = step.called();
        let within = Within::of(step, known);
        let at = ClosureClaim::step(step);
        claim_asked(&at, &whole, within.as_ref(), known, targets, table, out);
    }
    let required = format!("a requires line of {}", step.called());
    for req in &step.requires {
        let at = ClosureClaim::requires(step, req);
        claim_asked(&at, &required, None, known, targets, table, out);
    }
    let row = format!("a row of {}", step.called());
    for req in &row_reasons(step, path, known.rows_met()) {
        let at = ClosureClaim::row(step, req);
        claim_asked(&at, &row, None, known, targets, table, out);
    }
}

/// The operations one claim writes, each with what it asks and how that
/// is shown, into `out`; `within`, what a `proof` step's block says at its
/// `let`.
fn claim_asked(
    at: &ClosureClaim,
    what: &str,
    within: Option<&Within>,
    known: &Known,
    targets: &Targets,
    table: &Conditions,
    out: &mut Vec<Asked>,
) {
    let written: Vec<Node> = at
        .claim
        .sentences()
        .iter()
        .filter_map(|s| known.read_as_written(s))
        .collect();
    let writes_one = written
        .iter()
        .any(|w| w.walk().iter().any(|n| applied(n, table, known).is_some()));
    if !writes_one {
        return;
    }
    // A claim that does not read is `check_formulas`'s to report.
    let Some(read) = at.read(known, targets, true) else {
        return;
    };
    nodes_asked(
        at, &read, &written, what, within, known, targets, table, out,
    );
}

/// The operations `written` writes, the claim `at` read as `read`, each
/// with what it asks and how that is shown, into `out` (`claim_asked`).
#[allow(clippy::too_many_arguments)]
fn nodes_asked(
    at: &ClosureClaim,
    read: &ClosureRead,
    written: &[Node],
    what: &str,
    within: Option<&Within>,
    known: &Known,
    targets: &Targets,
    table: &Conditions,
    out: &mut Vec<Asked>,
) {
    let held = MembershipIn::of(at, read, known);
    let mut opened = Vec::new();
    for w in written {
        for part in known.conjuncts(w) {
            opened.extend(implied_facts(&part, known.env, &known.sorts));
            opened.push(part);
        }
    }
    let place = Place {
        letters: held.letters.clone(),
        ranged: held.ranged.clone(),
        opened,
        within: Vec::new(),
        valued: Vec::new(),
    };
    // A `proof` step's claim is one sentence (`SYNTAX.md`), at whose body
    // its block's lines are said.
    let within_at = within.zip(written.first()).and_then(|(w, claim)| {
        Some(WithinAt {
            facts: &w.facts,
            at: w.at(claim)?,
        })
    });
    let reading = Reading {
        at,
        held: &held,
        known,
        targets,
        table,
        what,
        within: within_at.as_ref(),
    };
    for w in written {
        walk(w, &place, &reading, out);
    }
}

/// The condition `node` applies, with the terms in its holes, in order;
/// None for a node that applies no partial operation.
fn applied<'n, 't>(
    node: &'n Node,
    table: &'t Conditions,
    known: &Known,
) -> Option<(&'t Condition, Vec<&'n Node>)> {
    if let Some(c) = table.operations.get(&node.spelling()) {
        return Some((c, node.children().iter().collect()));
    }
    match (node.notation(), node.children()) {
        (APPLICATION, [f, x]) if f.is_name() && library_named(&f.text(), known) => {
            let c = table.functions.get(f.text().as_ref())?;
            Some((c, vec![x]))
        }
        _ => None,
    }
}

/// Each operation in `node` and below, asked where it stands.
fn walk(node: &Node, place: &Place, reading: &Reading, out: &mut Vec<Asked>) {
    // A map written in a claim, or the one a limit's formula is held as, is
    // asked at every member of its set, as a function a let names is asked
    // of its rule (`rule_read`).
    if let (MAP, [_, _, _]) = (node.notation(), node.children()) {
        let every = node.children().to_vec();
        if let Some(said) =
            page::made_as(reading.known.env.g, "for all _ ∈ _, _", every)
        {
            walk(&said, place, reading, out);
        }
        return;
    }
    // A sum over the members meeting a condition is the sum over the set the
    // condition gives, and is asked as that.
    if let (SUM_OVER_CONDITION, [bound, set, condition, body]) =
        (node.notation(), node.children())
    {
        let g = reading.known.env.g;
        let members = vec![bound.clone(), set.clone(), condition.clone()];
        let members = page::made_by_name(g, SET_BUILDER, members);
        let over = vec![bound.clone(), members, body.clone()];
        return walk(&page::made_by_name(g, SUM_OVER, over), place, reading, out);
    }
    if place.valued.iter().any(|t| reading.known.alike(t, node)) {
        return;
    }
    // The node a `proof` step's block speaks of: what its requires lines
    // name there is said from here down.
    if let Some(w) = reading.within.filter(|w| ptr::eq(w.at, node)) {
        let mut inner = place.clone();
        inner.within.extend(w.facts.iter().cloned());
        let unopened = Reading {
            within: None,
            ..*reading
        };
        return walk(node, &inner, &unopened, out);
    }
    if let Some((condition, holes)) = applied(node, reading.table, reading.known) {
        out.extend(ask(node, condition, &holes, place, reading));
    }
    let known = reading.known;
    let kids = node.children();
    // A line the claim rests on saying a sum's term at every index of its
    // range shows the term has a value there (`SYNTAX.md`), whatever its
    // operations ask: `for all j ∈ ℕ₀, (−1)^j/(2j + 1) ∈ ℝ` for
    // Σ(j = 0 to n) (−1)^j/(2j + 1). Only the range's ends are asked.
    if let Some(sum) = Summed::of(node) {
        let said = reading.held.facts.iter().any(|f| {
            [System::R, System::C]
                .iter()
                .any(|&s| sum.said_at_every_index(f, s, known.ctx))
        });
        if said {
            walk(sum.start, place, reading, out);
            walk(sum.end, place, reading, out);
            return;
        }
    }
    // A sum, a product or a "for all" over the empty set has no member to
    // take its body at, so nothing in the body is asked: Σ(τ ∈ ∅) sgn(τ)
    // asks no τ ∈ the permutations of X.
    if let (FOR_ALL | SUM_OVER | PRODUCT_OVER, [_, set, _]) = (node.notation(), kids) {
        if set.notation() == EMPTY_SET {
            return;
        }
    }
    let opened_at: Option<(usize, Place)> = match (node.notation(), kids) {
        (SUM | PRODUCT | MATRIX_SIGMA, [index, start, end, _]) if index.is_name() => {
            let mut inner = place.clone();
            if let Some(system) = citing::index_system(start) {
                inner.letters.insert(index.text().to_string(), system);
            }
            inner.ranged.insert(
                index.text().to_string(),
                Range {
                    start: start.clone(),
                    end: end.clone(),
                },
            );
            // The index ranges over {start, …, end}, and a line said of
            // every member of that set is said at it, as at a binder's
            // letter.
            if let Some(range) = page::made_as(
                known.env.g,
                "{_, …, _}",
                vec![start.clone(), end.clone()],
            ) {
                let within = inner.letters.get(index.text().as_str()).copied();
                for said in said_at_every_member(index, &range, within, reading) {
                    if let Some(term) = number_valued(&said) {
                        inner.valued.push(term.clone());
                    }
                    inner.opened.push(said);
                }
            }
            Some((3, inner))
        }
        (n, [bound, set, _])
            if bound.is_name()
                && [FOR_ALL, THERE_IS, THERE_IS_SOME, PRODUCT_OVER, SUM_OVER]
                    .contains(&n) =>
        {
            let mut inner = place.clone();
            opened_member(bound, set, &mut inner, known);
            let within = inner.letters.get(bound.text().as_str()).copied();
            for said in said_at_every_member(bound, set, within, reading) {
                if let Some(term) = number_valued(&said) {
                    inner.valued.push(term.clone());
                }
                inner.opened.push(said);
            }
            Some((2, inner))
        }
        (IMPLICATION | CONDITIONAL, [given, _]) => {
            let mut inner = place.clone();
            for part in known.conjuncts(given) {
                inner
                    .opened
                    .extend(implied_facts(&part, known.env, &known.sorts));
                inner.opened.push(part);
            }
            Some((1, inner))
        }
        // An "and" read in order: its first part is said where the second
        // is, x > 0 for √x in "there is x ∈ ℝ with x > 0 and x² < √x".
        (n, [first, _]) if known.ctx.conjunctions.contains(&n) => {
            let mut inner = place.clone();
            for part in known.conjuncts(first) {
                inner
                    .opened
                    .extend(implied_facts(&part, known.env, &known.sorts));
                inner.opened.push(part);
            }
            Some((1, inner))
        }
        _ => None,
    };
    for (i, kid) in kids.iter().enumerate() {
        match &opened_at {
            Some((body, inner)) if *body == i => walk(kid, inner, reading, out),
            _ => walk(kid, place, reading, out),
        }
    }
}

/// What `bound ∈ set` says at a binder's letter, put into `place`: the
/// membership, what it implies and the system it puts the letter in. A set
/// given by a condition, `{k ∈ S : P(k)}`, says `bound ∈ S` and P(bound)
/// besides: p ∈ ℕ and p ≤ n in `Σ(p ∈ ℕ : p ≤ n) 1/p`.
fn opened_member(bound: &Node, set: &Node, place: &mut Place, known: &Known) {
    member_of(bound, set, &mut place.letters, &mut place.ranged);
    let pair = vec![bound.clone(), set.clone()];
    if let Some(member) = page::made_as(known.env.g, "_ ∈ _", pair) {
        place
            .opened
            .extend(implied_facts(&member, known.env, &known.sorts));
        place.opened.push(member);
    }
    let (SET_BUILDER, [letter, from, condition]) = (set.notation(), set.children())
    else {
        return;
    };
    opened_member(bound, from, place, known);
    if !letter.is_name() {
        return;
    }
    let put = Binding::from([(Symbol::of(&letter.text()), bound.clone())]);
    let at = substitute_apart_by(condition, &put, &known.env.g.binders());
    for part in known.conjuncts(&at) {
        place
            .opened
            .extend(implied_facts(&part, known.env, &known.sorts));
        place.opened.push(part);
    }
}

/// What `condition` asks of the operation `node` applies, its holes
/// `holes`, and how that is shown at `place`; None where it asks of a
/// size the page gives no matrix (`names_put`).
fn ask(
    node: &Node,
    condition: &Condition,
    holes: &[&Node],
    place: &Place,
    reading: &Reading,
) -> Option<Asked> {
    let known = reading.known;
    let mut facts = reading.held.facts.clone();
    facts.extend(place.opened.iter().cloned());
    facts.extend(place.within.iter().map(|w| w.fact.clone()));
    // What a cited "for all" line says at a member here is said here, as
    // what one says at a binder's letter is (`said_at_every_member`).
    let said = said_at_members(&facts, reading);
    let wider;
    let place = if said.is_empty() {
        place
    } else {
        let mut opened = place.opened.clone();
        opened.extend(said.iter().cloned());
        wider = Place {
            opened,
            ..place.clone()
        };
        facts.extend(said);
        &wider
    };
    let put = names_put(&condition.formula, holes, &facts, reading)?;
    let given = Facts {
        facts: &facts,
        letters: place.letters.clone(),
        ranged: place.ranged.clone(),
        typed: &reading.held.typed,
        in_sums: &reading.held.in_sums,
        shapes: known.shapes(),
        targets: reading.targets,
        ctx: known.ctx,
    };
    let shown = Shower {
        given: &given,
        place,
        reading,
        holes,
        put: &put,
    };
    let once = condition.parts_once(|formula| filled(formula, &put, known));
    let parts = if complex_power(node, holes, &given) {
        Some(Vec::new())
    } else {
        shown_each(&shown, &once)
    };
    let asks =
        page::conjoined(known.env.g, once.iter().map(|p| p.fact.clone()).collect())?;
    Some(Asked {
        line: reading.at.line,
        what: reading.what.to_string(),
        applied: node.clone(),
        asks,
        parts,
    })
}

/// What each name a condition writes stands for where its operation is
/// applied: a hole, the term in it; a size of the matrix or vector in a
/// hole, `@rows1`, that size, by the term's shape (`Known::shapes`). None
/// where the term has no shape: a matrix whose parts do not fit, which
/// `check_shapes` reports. Every matrix the page names has one, by its
/// `let` line or its define.
fn names_put(
    formula: &Node,
    holes: &[&Node],
    facts: &[Node],
    reading: &Reading,
) -> Option<Binding> {
    let known = reading.known;
    let mut put = Binding::new();
    for (i, hole) in holes.iter().enumerate() {
        put.insert(Symbol::of(&format!("_{}", i + 1)), (*hole).clone());
    }
    for name in free_names(formula, &known.env.g.binders()) {
        let Some(part) = shape_part(&name) else {
            continue;
        };
        let term = holes.get(part.hole.checked_sub(1)?)?;
        // The set a map permutes is what a fact where it is written says,
        // σ ∈ the permutations of X. Where none says it, the name stays
        // unput, and the condition is one nothing shows.
        if part.word == ShapeWord::Set {
            let said = with_introduced(facts, known, reading.at.step);
            if let Some(set) = permuted_by(term, &said, known) {
                put.insert(Symbol::of(&name), set);
            }
            continue;
        }
        let at = WrittenAt {
            path: &known.thm.path,
            line: reading.at.line,
        };
        let Ok(Some(shape)) = known.shapes().of(term, known.shape_reading(), at) else {
            return None;
        };
        let size = match part.word {
            ShapeWord::Rows => shape.rows(),
            ShapeWord::Columns => shape.columns(),
            ShapeWord::Ring | ShapeWord::Set => return None,
        };
        put.insert(Symbol::of(&name), size.clone());
    }
    Some(put)
}

/// `facts`, then what the lines introducing a letter in scope at `step` say,
/// `let a ∈ S ∖ Y` and `let Y ⊆ S`: what a set's members are members of is
/// read from both.
fn with_introduced(facts: &[Node], known: &Known, step: &Step) -> Vec<Node> {
    let introduced = membership_places(known, step)
        .into_iter()
        .chain(part_places(known, step));
    facts
        .iter()
        .cloned()
        .chain(introduced.map(|at| at.written))
        .collect()
}

/// How many parts deep `within` and `permutations_holding` read: Y ∪ {a}
/// with a ∈ S ∖ Y and Y ⊆ S is three.
const PART_DEPTH: usize = 4;

/// The domain X of a map that is a permutation of X, where `step` holds
/// `facts` and what the lines introducing its letters say: σ ∈ the
/// permutations of X, or, of a value j(g), j : G → the permutations of X
/// among `typed` with g ∈ G, which `placed` says. None for any other map.
pub(in crate::checker) fn permuted_domain(
    map: &Node,
    typed: &[Node],
    held: HeldAt<'_>,
    placed: impl Fn(&Node, &Node) -> bool,
) -> Option<Node> {
    let HeldAt { facts, step, known } = held;
    let said = with_introduced(facts, known, step);
    let by_type = || {
        let (APPLICATION, [j, g]) = (map.notation(), map.children()) else {
            return None;
        };
        typed.iter().find_map(|t| {
            let [f, from, to] = t.children() else {
                return None;
            };
            let holding = f
                .spelt_alike(j)
                .then(|| permutations_holding(to, &said, known, PART_DEPTH))
                .flatten()?;
            let set = holding.children().first().cloned()?;
            placed(g, from).then_some(set)
        })
    };
    permuted_by(map, &said, known).or_else(by_type)
}

/// What `permuted_domain` reads: the facts a reason holds, at the step whose
/// introducing lines are in scope.
#[derive(Clone, Copy)]
pub(in crate::checker) struct HeldAt<'a> {
    pub facts: &'a [Node],
    pub step: &'a Step,
    pub known: &'a Known<'a>,
}

/// The set X a fact among `facts` says `term` is a permutation of: `term ∈
/// the permutations of X`, or `term` in a set within them
/// (`permutations_holding`). None where no fact says so.
fn permuted_by(term: &Node, facts: &[Node], known: &Known) -> Option<Node> {
    facts.iter().find_map(|fact| {
        let (MEMBERSHIP, [x, set]) = (fact.notation(), fact.children()) else {
            return None;
        };
        if !x.spelt_alike(term) {
            return None;
        }
        let permutations = permutations_holding(set, facts, known, PART_DEPTH)?;
        permutations.children().first().cloned()
    })
}

/// The permutations of a set that `set` is within, by what `within` reads:
/// `set` itself, the first set of a difference, the parts of a union, the
/// member of a singleton by a fact putting it in a set, or a set a fact says
/// `set` is part of. None where none of these reaches one.
fn permutations_holding(
    set: &Node,
    facts: &[Node],
    known: &Known,
    depth: usize,
) -> Option<Node> {
    if set.notation() == PERMUTATIONS {
        return Some(set.clone());
    }
    let depth = depth.checked_sub(1)?;
    if let ([from, _], true) = (set.children(), set.spelling() == WITHOUT) {
        return permutations_holding(from, facts, known, depth);
    }
    if let ([left, right], true) = (set.children(), set.spelling() == UNION) {
        let whole = permutations_holding(left, facts, known, depth)?;
        within(right, &whole, facts, known, depth)?;
        return Some(whole);
    }
    if let (SINGLETON, [x]) = (set.notation(), set.children()) {
        return facts.iter().find_map(|f| {
            let (MEMBERSHIP, [y, w]) = (f.notation(), f.children()) else {
                return None;
            };
            known
                .alike(x, y)
                .then(|| permutations_holding(w, facts, known, depth))
                .flatten()
        });
    }
    facts.iter().find_map(|f| {
        let p = part_pair(f, known.ctx)?;
        known
            .alike(&p.small, set)
            .then(|| permutations_holding(&p.big, facts, known, depth))
            .flatten()
    })
}

/// The facts that show every member of `set` is a member of `whole`: none
/// where the two are one set; for a difference, its first set's; for a
/// union, both parts'; for a singleton {a}, a fact a ∈ W and W's; and for
/// a set a fact says is part of W, Y ⊆ W, that fact and W's. None where
/// `facts` do not show it within `depth` steps.
fn within(
    set: &Node,
    whole: &Node,
    facts: &[Node],
    known: &Known,
    depth: usize,
) -> Option<Vec<Node>> {
    if known.alike(set, whole) {
        return Some(Vec::new());
    }
    let depth = depth.checked_sub(1)?;
    if let ([from, _], true) = (set.children(), set.spelling() == WITHOUT) {
        return within(from, whole, facts, known, depth);
    }
    if let ([left, right], true) = (set.children(), set.spelling() == UNION) {
        let mut shown = within(left, whole, facts, known, depth)?;
        shown.extend(within(right, whole, facts, known, depth)?);
        return Some(shown);
    }
    if let (SINGLETON, [x]) = (set.notation(), set.children()) {
        return facts.iter().find_map(|f| {
            let (MEMBERSHIP, [y, w]) = (f.notation(), f.children()) else {
                return None;
            };
            if !known.alike(x, y) {
                return None;
            }
            let mut shown = within(w, whole, facts, known, depth)?;
            shown.push(f.clone());
            Some(shown)
        });
    }
    facts.iter().find_map(|f| {
        let p = part_pair(f, known.ctx)?;
        if !known.alike(&p.small, set) {
            return None;
        }
        let mut shown = within(&p.big, whole, facts, known, depth)?;
        shown.push(f.clone());
        Some(shown)
    })
}

/// What a line the claim rests on says at every member of `set`, read at
/// `bound`: `v(x) ≠ 0` inside "for all x ∈ [0, 1], …" where a cited line
/// says "for all x ∈ [0, 1], v(x) ≠ 0". A line over a number system holding
/// `within`, the system the binder puts `bound` in, covers the set too:
/// "for all x ∈ ℝ, 1 + x² > 0" inside "for all x ∈ (0, 1), …".
fn said_at_every_member(
    bound: &Node,
    set: &Node,
    within: Option<System>,
    reading: &Reading,
) -> Vec<Node> {
    let known = reading.known;
    let mut out = Vec::new();
    for fact in &reading.held.facts {
        let (FOR_ALL, [letter, over, body]) = (fact.notation(), fact.children()) else {
            continue;
        };
        let holds = (over.notation() == NUMBER_SYSTEMS)
            .then(|| System::of_sign(&over.text()))
            .flatten()
            .zip(within)
            .is_some_and(|(system, inside)| inside.within(system));
        if !letter.is_name()
            || !(holds || covers(over, set, &reading.held.facts, known))
        {
            continue;
        }
        let mut put = Binding::new();
        put.insert(Symbol::of(&letter.text()), bound.clone());
        let at = substitute_apart_by(body, &put, &known.env.g.binders());
        out.extend(known.conjuncts(&at));
    }
    out
}

/// Whether `node` is the complex power: a power whose exponent is not whole,
/// of a base the page says is a complex number and does not show is real,
/// `x^(1/3)` under `let x ∈ ℂ`. The principal power has a value at every
/// complex base, and an order says nothing of one, so its condition asks
/// nothing; a base shown real keeps the record's condition.
fn complex_power(node: &Node, holes: &[&Node], given: &Facts) -> bool {
    let [base, ..] = holes else {
        return false;
    };
    node.notation() == REAL_POWER
        && members::shown(base, System::R, given).is_none()
        && members::shown(base, System::C, given).is_some()
}

/// What a line the claim rests on, "for all x ∈ S, P(x)", says at each
/// term `facts` put in S: g′(ξ) ≠ 0 where the line says ξ ∈ (a, b) ∖ {c}
/// and a cited line says "for all x ∈ (a, b) ∖ {c}, g′(x) ≠ 0". A set a
/// fact says is within S is covered too (`covers`).
fn said_at_members(facts: &[Node], reading: &Reading) -> Vec<Node> {
    let known = reading.known;
    let mut out = Vec::new();
    for fact in &reading.held.facts {
        let (FOR_ALL, [letter, over, body]) = (fact.notation(), fact.children()) else {
            continue;
        };
        if !letter.is_name() {
            continue;
        }
        for member in facts {
            let (MEMBERSHIP, [term, set]) = (member.notation(), member.children())
            else {
                continue;
            };
            if !covers(over, set, facts, known) {
                continue;
            }
            let mut put = Binding::new();
            put.insert(Symbol::of(&letter.text()), term.clone());
            let at = substitute_apart_by(body, &put, &known.env.g.binders());
            out.extend(known.conjuncts(&at));
        }
    }
    out
}

/// Whether a "for all" line over `over` speaks of every member of `set`:
/// the two are one set, or one of `facts` says `set ⊆ over` in either form
/// (`library::part_pair`), as `(v, u) ⊆ (a, b) ∖ {u}` does for a line over
/// `(a, b) ∖ {u}`.
fn covers(over: &Node, set: &Node, facts: &[Node], known: &Known) -> bool {
    known.alike(over, set)
        || facts.iter().any(|f| {
            part_pair(f, known.ctx).is_some_and(|p| {
                known.alike(&p.small, set) && known.alike(&p.big, over)
            })
        })
}

/// The term a fact says is in ℝ or ℂ, where it says that.
fn number_valued(fact: &Node) -> Option<&Node> {
    let (MEMBERSHIP, [term, system]) = (fact.notation(), fact.children()) else {
        return None;
    };
    let real = (system.notation() == NUMBER_SYSTEMS)
        .then(|| System::of_sign(&system.text()))
        .flatten()
        .is_some_and(|s| matches!(s, System::R | System::C));
    real.then_some(term)
}

/// The condition's formula at the operation's inputs (`names_put`).
/// How each part of a condition is shown, in order; None where any is not.
fn shown_each(
    shown: &Shower<'_>,
    parts: &[PartAsked<'_>],
) -> Option<Vec<ConditionPart>> {
    let mut out = Vec::new();
    for part in parts {
        out.extend(shown.ask(part.ask)?);
    }
    Some(out)
}

fn filled(formula: &Node, put: &Binding, known: &Known) -> Node {
    substitute_apart_by(formula, put, &known.env.g.binders())
}

/// What shows a condition at one place.
struct Shower<'s> {
    given: &'s Facts<'s>,
    place: &'s Place,
    reading: &'s Reading<'s>,
    holes: &'s [&'s Node],
    /// What the condition's names stand for here (`names_put`).
    put: &'s Binding,
}

impl Shower<'_> {
    fn ask(&self, ask: &Ask) -> Option<Vec<ConditionPart>> {
        match ask {
            Ask::Either(one, other) => self.ask(one).or_else(|| self.ask(other)),
            Ask::Both(one, other) => {
                let mut parts = self.ask(one)?;
                parts.extend(self.ask(other)?);
                Some(parts)
            }
            Ask::Closed(formula) => {
                let fact = filled(formula, self.put, self.reading.known);
                self.closed_holds(&fact).then(|| {
                    vec![ConditionPart {
                        term: fact,
                        sign: Sign::Closed,
                        by: ConditionBy::Numerals,
                    }]
                })
            }
            Ask::NotZero(k) => self.leaf(*k, Sign::NotZero),
            Ask::NotZeroOf(term) => {
                let term = filled(term, self.put, self.reading.known);
                self.term_shown(&term, Sign::NotZero)
            }
            Ask::Positive(k) => self.leaf(*k, Sign::Positive),
            Ask::AtLeastZero(k) => self.leaf(*k, Sign::AtLeastZero),
            Ask::AtLeastOf(formula) => self.at_least_of(formula),
            Ask::Whole(k) => self.leaf(*k, Sign::Whole),
            Ask::Integer(k) => self.leaf(*k, Sign::Integer),
            Ask::Natural(k) => self.leaf(*k, Sign::Natural),
            Ask::Member { hole, set } => self.member(*hole, set),
        }
    }

    /// `t ≥ k` asked whole, its names filled (`names_put`): numerals alone
    /// deciding it, `3 ≥ 2` of a 3 × 3 matrix's minor, or a line saying it,
    /// `n ≥ 2`, which a line the claim rests on, a requires line or an "if"
    /// the line opens says.
    fn at_least_of(&self, formula: &Node) -> Option<Vec<ConditionPart>> {
        let known = self.reading.known;
        let fact = filled(formula, self.put, known);
        let by = if self.closed_holds(&fact) {
            ConditionBy::Numerals
        } else {
            let line = self.given.facts.iter().find(|f| known.alike(f, &fact))?;
            self.stated(line)?
        };
        Some(vec![ConditionPart {
            term: fact,
            sign: Sign::AtLeast,
            by,
        }])
    }

    /// A membership asked of the term in hole `k`: numerals alone placing
    /// it, `2 ∈ {1, …, 3}`; a line saying it; a sum's index in the sum's
    /// range, j in Σ(j = 1 to n); or a letter in the range its introducing
    /// line puts it in, said once (`ConditionBy::Introduced`).
    fn member(&self, k: usize, set: &Node) -> Option<Vec<ConditionPart>> {
        let known = self.reading.known;
        let term = self.holes.get(k)?;
        let set = filled(set, self.put, known);
        let fact =
            page::made_as(known.env.g, "_ ∈ _", vec![(*term).clone(), set.clone()])?;
        let by = self.member_by(term, &set, &fact)?;
        Some(vec![ConditionPart {
            term: fact,
            sign: Sign::Member,
            by,
        }])
    }

    /// How `fact`, `term ∈ set`, is shown here (`Shower::member`).
    fn member_by(&self, term: &Node, set: &Node, fact: &Node) -> Option<ConditionBy> {
        let known = self.reading.known;
        if numerals_place(fact, known, self.reading.targets) {
            return Some(ConditionBy::Numerals);
        }
        if let Some(line) = self.given.facts.iter().find(|f| known.alike(f, fact)) {
            if let Some(by) = self.stated(line) {
                return Some(by);
            }
        }
        if let Some(by) = self.permuted_value(term, set) {
            return Some(by);
        }
        if let Some(by) = self.within_part(term, set) {
            return Some(by);
        }
        // A letter in a range, or a permutation of a set, as its
        // introducing line puts it, is said once there.
        if !term.is_name() || !matches!(set.notation(), INTEGER_RANGE | PERMUTATIONS) {
            return None;
        }
        if let [start, end] = set.children() {
            let summed = self
                .place
                .ranged
                .get(term.text().as_str())
                .is_some_and(|r| {
                    known.alike(&r.start, start) && known.alike(&r.end, end)
                });
            if summed {
                return Some(ConditionBy::Opened { line: fact.clone() });
            }
        }
        membership_places(known, self.reading.at.step)
            .into_iter()
            .find(|at| known.alike(&known.systems_read(at.written.clone()), fact))
            .map(|at| ConditionBy::Introduced { at })
    }

    /// `term ∈ set` where a fact here or a line introducing a letter puts
    /// `term` in a set within `set` (`within`): τ ∈ Y beside Y ⊆ S, τ ∈ Y ∪
    /// {a} beside those and a ∈ S ∖ Y. None where none does.
    fn within_part(&self, term: &Node, set: &Node) -> Option<ConditionBy> {
        let known = self.reading.known;
        let said = with_introduced(self.given.facts, known, self.reading.at.step);
        said.iter().find_map(|member| {
            let (MEMBERSHIP, [x, part]) = (member.notation(), member.children()) else {
                return None;
            };
            if !known.alike(x, term) || known.alike(part, set) {
                return None;
            }
            let parts = within(part, set, &said, known, PART_DEPTH)?;
            Some(ConditionBy::Within {
                member: member.clone(),
                parts,
            })
        })
    }

    /// `σ(x) ∈ set` where a fact here says σ ∈ the permutations of `set`,
    /// shown as that membership and x ∈ `set` are: a permutation maps the
    /// set it permutes to itself. None for any other term.
    fn permuted_value(&self, term: &Node, set: &Node) -> Option<ConditionBy> {
        let known = self.reading.known;
        let (APPLICATION, [map, argument]) = (term.notation(), term.children()) else {
            return None;
        };
        let said = with_introduced(self.given.facts, known, self.reading.at.step);
        let permuted = permuted_by(map, &said, known)?;
        if !known.alike(&permuted, set) {
            return None;
        }
        let g = known.env.g;
        let permutations =
            page::made_as(g, "the permutations of _", vec![set.clone()])?;
        let permutation =
            page::made_as(g, "_ ∈ _", vec![map.clone(), permutations.clone()])?;
        let map = self.member_by(map, &permutations, &permutation)?;
        let fact = page::made_as(g, "_ ∈ _", vec![argument.clone(), set.clone()])?;
        let argument = self.member_by(argument, set, &fact)?;
        Some(ConditionBy::Permuted {
            map: Box::new(map),
            argument: Box::new(argument),
        })
    }

    /// A sign asked of the term in hole `k`: numerals alone deciding the
    /// fact whole, `ln(2) ≠ 0`, and otherwise the short list or a line.
    fn leaf(&self, k: usize, sign: Sign) -> Option<Vec<ConditionPart>> {
        let term = self.holes.get(k)?;
        if let Some(fact) = self.closed_fact(term, sign) {
            return Some(vec![ConditionPart {
                term: fact,
                sign: Sign::Closed,
                by: ConditionBy::Numerals,
            }]);
        }
        // The lines a claim rests on are read with the defines its reason
        // cites read out (`ClosureClaim::read`), so a term the line writes
        // is looked for read the same way too: 2·d ≠ 0 is 2·(|C| + 1) ≠ 0
        // where the step cites d's let.
        let known = self.reading.known;
        let valued = known.valued(term, &self.reading.at.defined(known));
        self.term_shown(term, sign).or_else(|| {
            if known.alike(&valued, term) {
                return None;
            }
            self.term_shown(&valued, sign)
        })
    }

    /// A sign asked of a term, by the short list or a line.
    fn term_shown(&self, term: &Node, sign: Sign) -> Option<Vec<ConditionPart>> {
        match sign {
            Sign::NotZero => self.nonzero(term),
            Sign::Positive => self.signed(term, true),
            Sign::AtLeastZero => self.signed(term, false),
            Sign::Whole => self.in_system(term, sign, System::N0),
            Sign::Integer => self.in_system(term, sign, System::Z),
            Sign::Natural => self.in_system(term, sign, System::N),
            Sign::Closed | Sign::Member | Sign::AtLeast => None,
        }
    }

    /// `term ∈ system`, of ℕ₀, ℤ or ℕ, as the one membership rule shows it.
    fn in_system(
        &self,
        term: &Node,
        sign: Sign,
        system: System,
    ) -> Option<Vec<ConditionPart>> {
        let shown = members::shown(term, system, self.given)?;
        Some(vec![ConditionPart {
            term: term.clone(),
            sign,
            by: ConditionBy::Member { system, shown },
        }])
    }

    /// The fact `sign` asks of a term with no letter in it, where numerals
    /// alone decide it holds.
    fn closed_fact(&self, term: &Node, sign: Sign) -> Option<Node> {
        let known = self.reading.known;
        let binders = known.env.g.binders();
        if !free_names(term, &binders)
            .iter()
            .all(|name| library_named(name, known))
        {
            return None;
        }
        let zero = Node::numeral("0");
        let g = known.env.g;
        let fact = match sign {
            Sign::NotZero => page::made_as(g, "_ ≠ _", vec![term.clone(), zero])?,
            Sign::Positive => page::made(g, GREATER, vec![term.clone(), zero]),
            Sign::AtLeastZero => page::made(g, AT_LEAST, vec![term.clone(), zero]),
            Sign::Whole => page::made_as(
                g,
                "_ ∈ _",
                vec![term.clone(), page::made(g, NATURALS0, Vec::new())],
            )?,
            Sign::Integer => page::made_as(
                g,
                "_ ∈ _",
                vec![term.clone(), page::made(g, INTEGERS, Vec::new())],
            )?,
            Sign::Natural => page::made_as(
                g,
                "_ ∈ _",
                vec![term.clone(), page::made(g, NATURALS, Vec::new())],
            )?,
            Sign::Closed | Sign::Member | Sign::AtLeast => return None,
        };
        self.closed_holds(&fact).then_some(fact)
    }

    /// Whether numerals alone decide a fact holds, by `arithmetic` or by
    /// `real arithmetic`.
    fn closed_holds(&self, fact: &Node) -> bool {
        numerals_decide(fact, self.reading.known, self.reading.targets)
    }

    /// A term's `≠ 0`, part by part (`methods::membership::nonzero_how`).
    fn nonzero(&self, term: &Node) -> Option<Vec<ConditionPart>> {
        let Some(how) = members::nonzero_how(term, self.given) else {
            return self.differing(term);
        };
        how.into_iter()
            .map(|(part, how)| {
                let by = match how {
                    NonzeroHow::Stated(line) => self.stated(line)?,
                    NonzeroHow::Numerals => ConditionBy::Numerals,
                    NonzeroHow::Positive(shown) => ConditionBy::Member {
                        system: System::N,
                        shown,
                    },
                    NonzeroHow::Absolute { line, way } => ConditionBy::Absolute {
                        way,
                        by: Box::new(self.stated(line)?),
                    },
                };
                Some(ConditionPart {
                    term: part,
                    sign: Sign::NotZero,
                    by,
                })
            })
            .collect()
    }

    /// A difference `a − b` not 0 by a fact saying its two sides differ,
    /// `a ≠ b` either way round: `G(v) − G(u)` beside `G(u) ≠ G(v)`. The
    /// condition is that fact written another way, so the line saying it
    /// shows it.
    fn differing(&self, term: &Node) -> Option<Vec<ConditionPart>> {
        let (MINUS, [a, b]) = (term.spelling(), term.children()) else {
            return None;
        };
        let known = self.reading.known;
        let line = self.given.facts.iter().find(|f| {
            let (LOGICAL_NOT, [inner]) = (f.notation(), f.children()) else {
                return false;
            };
            let (EQUALITY, [x, y]) = (inner.notation(), inner.children()) else {
                return false;
            };
            (known.alike(x, a) && known.alike(y, b))
                || (known.alike(x, b) && known.alike(y, a))
        })?;
        Some(vec![ConditionPart {
            term: term.clone(),
            sign: Sign::NotZero,
            by: self.stated(line)?,
        }])
    }

    /// A term's `> 0`, or `≥ 0` where `strict` is false: numerals, a
    /// positive integer or one in ℕ₀ by the membership rule, a line saying
    /// it, or a product, quotient or power to a numeral of parts each so.
    fn signed(&self, term: &Node, strict: bool) -> Option<Vec<ConditionPart>> {
        let sign = if strict {
            Sign::Positive
        } else {
            Sign::AtLeastZero
        };
        let part = |by| {
            Some(vec![ConditionPart {
                term: term.clone(),
                sign,
                by,
            }])
        };
        if citing::closed_sign(term, strict) {
            return part(ConditionBy::Numerals);
        }
        let systems: &[System] = if strict {
            &[System::N]
        } else {
            &[System::N, System::N0]
        };
        for &system in systems {
            if let Some(shown) = members::shown(term, system, self.given) {
                return part(ConditionBy::Member { system, shown });
            }
        }
        if let Some(line) = self.stated_sign(term, strict) {
            return part(self.stated(line)?);
        }
        // |t| > 0 where a line says t ≠ 0 or t > 0.
        if strict && term.notation() == ABSOLUTE_VALUE {
            let known = self.reading.known;
            if let Some(NonzeroHow::Absolute {
                line,
                way: way @ Absolute::OfInside,
            }) = citing::stated_absolute(term, self.given.facts, known.ctx)
            {
                return part(ConditionBy::Absolute {
                    way,
                    by: Box::new(self.stated(line)?),
                });
            }
        }
        let parts = citing::divisor_parts(term);
        if parts.is_empty() || term.notation() == UNARY_MINUS {
            return None;
        }
        let mut out = Vec::new();
        for p in parts {
            out.extend(self.signed(p, strict)?);
        }
        Some(out)
    }

    /// The fact among those given that says `term > 0` either way round,
    /// or where `strict` is false `term ≥ 0` or that.
    fn stated_sign(&self, term: &Node, strict: bool) -> Option<&Node> {
        let known = self.reading.known;
        let zero = |n: &Node| n.notation() == NUMERAL && n.text() == "0";
        let is = |n: &Node| known.alike(n, term);
        self.given
            .facts
            .iter()
            .find(|f| match (f.spelling(), f.children()) {
                (GREATER, [a, b]) => is(a) && zero(b),
                (LESS, [a, b]) => zero(a) && is(b),
                (AT_LEAST, [a, b]) => !strict && is(a) && zero(b),
                (AT_MOST, [a, b]) => !strict && zero(a) && is(b),
                _ => false,
            })
    }

    /// Where the page writes a fact the condition was read from: a line the
    /// claim rests on, or the line itself.
    fn stated(&self, line: &Node) -> Option<ConditionBy> {
        let known = self.reading.known;
        let held = self.reading.held;
        let k = held
            .stated
            .iter()
            .position(|s| known.alike(s, line))
            .or_else(|| {
                held.stated.iter().position(|s| {
                    implied_facts(s, known.env, &known.sorts)
                        .iter()
                        .any(|i| known.alike(i, line))
                })
            });
        if let Some(k) = k {
            if let Some(at) = held.stated_in[k].clone() {
                return Some(ConditionBy::Stated {
                    line: line.clone(),
                    from: held.stated[k].clone(),
                    at,
                });
            }
        }
        if let Some(w) = self
            .place
            .within
            .iter()
            .find(|w| known.alike(&w.fact, line))
        {
            return Some(ConditionBy::Stated {
                line: line.clone(),
                from: w.fact.clone(),
                at: StatedIn::Requires { line: w.line },
            });
        }
        self.place
            .opened
            .iter()
            .any(|o| known.alike(o, line))
            .then(|| ConditionBy::Opened { line: line.clone() })
    }
}

/// Whether numerals alone decide a fact holds, by `arithmetic` or by `real
/// arithmetic`: a fact of plain arithmetic only (`citing::plain_arithmetic`),
/// so never one with a letter, a square root or a logarithm.
pub(in crate::checker) fn numerals_decide(
    fact: &Node,
    known: &Known,
    targets: &Targets,
) -> bool {
    if !citing::plain_arithmetic(fact) {
        return false;
    }
    let binders = known.env.g.binders();
    if !free_names(fact, &binders)
        .iter()
        .all(|name| library_named(name, known))
    {
        return false;
    }
    let worked = written_out(fact, known);
    if matches!(
        decide_closed(&term_of_node(&worked, targets)),
        Built(Verdict::Holds(true))
    ) {
        return true;
    }
    matches!(
        real_worked_of(slice::from_ref(fact), known, targets),
        RealWorked::Holds | RealWorked::NumeralsAlone
    )
}

/// Whether numerals alone decide a membership in an interval or a range,
/// `1/2 ∈ [0, 1]` or `1 ∈ {1, …, 1}`, by the orders it is: a ≤ c and c ≤ b
/// for c ∈ [a, b], with < for an open end, and c ∈ ℤ besides for a range.
pub(in crate::checker) fn numerals_place(
    fact: &Node,
    known: &Known,
    targets: &Targets,
) -> bool {
    let (MEMBERSHIP, [member, set]) = (fact.notation(), fact.children()) else {
        return false;
    };
    let [low, high] = set.children() else {
        return false;
    };
    let g = known.env.g;
    let order =
        |rel, a: &Node, b: &Node| page::made(g, rel, vec![a.clone(), b.clone()]);
    let mut facts = match set.notation() {
        CLOSED_INTERVAL | INTEGER_RANGE => {
            vec![order(AT_MOST, low, member), order(AT_MOST, member, high)]
        }
        OPEN_INTERVAL => vec![order(LESS, low, member), order(LESS, member, high)],
        _ => return false,
    };
    if set.notation() == INTEGER_RANGE {
        let integers = page::made(g, INTEGERS, Vec::new());
        facts.extend(page::made_as(g, "_ ∈ _", vec![member.clone(), integers]));
    }
    facts.iter().all(|f| numerals_decide(f, known, targets))
}
