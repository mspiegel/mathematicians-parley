//! The checker's record of a theorem, printed in the page's notation, one
//! decision to a line (`checker::record`): what each block owes, which item
//! a citation reads in which group and under what binding, which way each
//! conclusion is read and where each fact is taken from, which sums are said
//! once, and which relation each line a chain cites gives it. Everything is
//! placed by step number, never by the line of the file it is on, so a
//! rewrite that moves lines leaves the print as it was.

use std::fmt::Write as _;
use std::slice;

use parley::checker::record::{
    Added, AlgebraMade, Cited, DomainSaid, DroppedIn, EquationUsed, Facing, First,
    FirstAt, InDomain, MemberBound, NonzeroBy, OrderFact, OrderPart, Restated,
    RowAndColumn, Shown, ShownPart, StatedIn, SuppliedBy, Unfolded, Weighed,
    REQUIRES_PREFIX,
};
use parley::checker::CheckedCorpus;
use parley::citing::finite::{FiniteBy, Making};
use parley::corpus::{Step, Theorem};
use parley::formula::{page, Grammar, Node};
use parley::matching::{Meeting, Tree};
use parley::notations::{EQUALITY, UNARY_MINUS};

/// What a rewrite of requires lines changes in the record, by the place of
/// each requires line, `requires line 1 of step 2`.
pub struct RequiresRewrite<'a> {
    /// The requires lines whose own citation the record leaves out: the line
    /// may be read under another binding that fits it as well.
    pub omitted: &'a dyn Fn(&str) -> bool,
    /// The requires lines turned round, so that an order step restating the
    /// fact a line cites is recorded as reading it the other way round
    /// (`OrderRestated::turned`).
    pub flipped: &'a dyn Fn(&str) -> bool,
    /// Whether each equation an identity element was dropped from is printed
    /// one way whichever way round it was read, each drop on the side that
    /// holds it (`faces_back`): what the record of a page and that of the
    /// page with equations turned round are both printed with to be compared.
    pub either_way: bool,
}

/// The record of the theorem `name` in `read`, as `rewrite` leaves it: with
/// the citation of each requires line it `omitted` left out, and the facing
/// of each fact an order step restates read the other way round where the
/// requires line was `flipped`.
pub fn printed_but(
    read: &CheckedCorpus,
    name: &str,
    rewrite: &RequiresRewrite<'_>,
) -> String {
    let RequiresRewrite {
        omitted,
        flipped,
        either_way,
    } = *rewrite;
    let thm = read
        .corpus
        .theorems
        .iter()
        .find(|t| t.qualified() == name)
        .unwrap_or_else(|| panic!("no theorem {name}"));
    let record = read
        .theorems
        .get(name)
        .unwrap_or_else(|| panic!("the checker has no record of {name}"));
    let g: &Grammar = &read.grammar;
    let number = |i: usize| thm.steps[i].number.to_string();
    let called = |i: usize| thm.steps[i].called();
    let mut out = format!("theorem {name}\n");
    for p in &record.problems {
        writeln!(out, "problem {}", p.message).unwrap();
    }
    for block in &record.blocks {
        let children: Vec<String> = block.children.iter().map(|&c| number(c)).collect();
        writeln!(
            out,
            "block of {}: {}",
            number(block.owner),
            children.join(", ")
        )
        .unwrap();
        for owed in &block.owes {
            let claim: Vec<String> = owed.claim.iter().map(|c| g.print(c)).collect();
            let part = owed
                .part
                .map_or("the block".to_string(), |p| format!("part {p}"));
            writeln!(out, "  {part} owes {}", claim.join(". ")).unwrap();
        }
    }
    // Whether the line the record names `label` is a requires line the
    // rewrite changed.
    let rewritten = |label: &str| {
        label
            .strip_prefix(REQUIRES_PREFIX)
            .and_then(|line| line.parse().ok())
            .is_some_and(|line| omitted(&requires_at(thm, line)))
    };
    for (i, cited) in record.cited.iter().enumerate() {
        let Some(cited) = cited else { continue };
        writeln!(out, "{} {}", called(i), citation(cited, g, &rewritten)).unwrap();
    }
    for (line, cited) in &record.cited_requires {
        let at = requires_at(thm, *line);
        if !omitted(&at) {
            writeln!(out, "{at} {}", citation(cited, g, &rewritten)).unwrap();
        }
    }
    for (i, sums) in record.said_sums.iter().enumerate() {
        for sum in sums {
            writeln!(out, "{} says once {} is a number", called(i), g.print(sum))
                .unwrap();
        }
    }
    for (set, why) in &record.said_finite.sets {
        writeln!(out, "finite {}, by {}", g.print(&set.0), finite_why(why, g)).unwrap();
    }
    for (line, only) in &record.said_finite.only_by {
        let only: Vec<String> = only.iter().map(|s| g.print(&s.0)).collect();
        writeln!(
            out,
            "only {} makes finite {}",
            g.print(&line.0),
            only.join(", ")
        )
        .unwrap();
    }
    for (set, system) in &record.set_systems {
        writeln!(out, "set {set} holds numbers of {}", system.label()).unwrap();
    }
    for (line, chain) in &record.links {
        let at = thm
            .steps
            .iter()
            .find(|s| s.just.line == *line)
            .map_or_else(|| format!("line {line}"), Step::called);
        // Each link, where it stands, and whether the chain reads it turned.
        let links: Vec<String> = chain
            .links
            .iter()
            .map(|l| {
                let at =
                    l.at.as_ref()
                        .map_or_else(|| "no line".to_string(), order_fact);
                let turned = if l.turned { ", turned" } else { "" };
                format!("{} ({at}{turned})", g.print(&l.said))
            })
            .collect();
        let claim = if chain.claim_turned {
            ", the claim turned"
        } else {
            ""
        };
        writeln!(out, "{at} chains {}{claim}", links.join(" | ")).unwrap();
    }
    for (line, values) in &record.exhibited {
        let at = thm
            .steps
            .iter()
            .find(|s| s.just.line == *line)
            .map_or_else(|| format!("line {line}"), Step::called);
        for (i, value) in values.iter().enumerate() {
            let shown = match value {
                Some(at) => {
                    let values = at
                        .values
                        .iter()
                        .map(|(letter, v)| format!("{letter} := {}", g.print(v)))
                        .collect::<Vec<_>>()
                        .join(", ");
                    let by: Vec<String> =
                        at.shown.iter().map(|s| supplier(g, &s.by)).collect();
                    format!("{values}; facts by {}", by.join(", "))
                }
                None => "no value".to_string(),
            };
            writeln!(out, "{at} exhibits in sentence {i} {shown}").unwrap();
        }
    }
    // Where a justification stands: a step's own, or a row or requires line
    // inside one, by the step.
    let reason_at = |line: usize| {
        thm.steps
            .iter()
            .find(|s| s.just.line == line)
            .map(Step::called)
            .or_else(|| {
                thm.steps
                    .iter()
                    .find(|s| s.requires.iter().any(|r| r.line == line))
                    .map(|_| requires_at(thm, line))
            })
            .unwrap_or_else(|| {
                let owner = thm
                    .steps
                    .iter()
                    .rev()
                    .find(|s| s.just.line < line)
                    .map_or("the theorem".to_string(), Step::called);
                format!("a row of {owner}")
            })
    };
    for (line, inst) in &record.instantiated {
        let conditions: Vec<String> =
            inst.conditions.iter().map(|c| supplier(g, &c.by)).collect();
        let guards: Vec<String> = inst
            .guards
            .iter()
            .map(|guard| format!("{} by {}", guard.letter, supplier(g, &guard.by)))
            .collect();
        writeln!(
            out,
            "{} instantiates {}, conditions taken off [{}], guards [{}]",
            reason_at(*line),
            place(&inst.at),
            conditions.join(", "),
            guards.join(", ")
        )
        .unwrap();
    }
    for (line, member) in &record.at_member {
        writeln!(
            out,
            "{} is read at {}, over the members of {}",
            reason_at(*line),
            member.letter,
            g.print(&member.set)
        )
        .unwrap();
    }
    for (line, at) in &record.link_places {
        writeln!(out, "{} links from {}", reason_at(*line), place(at)).unwrap();
    }
    for (line, restated) in &record.restated {
        if let Restated::Stated { at, .. } | Restated::UnderClaim { at, .. } = restated
        {
            writeln!(out, "{} restates {}", reason_at(*line), place(at)).unwrap();
        }
    }
    for (line, order) in &record.orders {
        for (k, parts) in order.sentences.iter().enumerate() {
            for (j, part) in parts.iter().enumerate() {
                writeln!(
                    out,
                    "{} sentence {k} part {j} {}",
                    reason_at(*line),
                    order_part(part, flipped(&reason_at(*line)))
                )
                .unwrap();
            }
        }
    }
    for (line, sentences) in &record.joined {
        for (k, parts) in sentences.iter().enumerate() {
            let at: Vec<String> = parts
                .iter()
                .map(|p| match &p.meeting {
                    Some(m) if took_anything(m) => {
                        format!("{} met {}", place(&p.at), meeting_words(m))
                    }
                    _ => place(&p.at),
                })
                .collect();
            writeln!(
                out,
                "{} joins in sentence {k} [{}]",
                reason_at(*line),
                at.join(", ")
            )
            .unwrap();
        }
    }
    for (line, a) in &record.antisymmetric {
        writeln!(
            out,
            "{} antisymmetric from {} and {}",
            reason_at(*line),
            place(&a.below),
            place(&a.above)
        )
        .unwrap();
    }
    for (line, facing) in &record.link_facings {
        writeln!(
            out,
            "{} links facing {}",
            reason_at(*line),
            facing_word(*facing)
        )
        .unwrap();
    }
    for (line, s) in &record.substituted {
        if let Some(facing) = s.define_facing {
            writeln!(
                out,
                "{} takes {} from a define, facing {}",
                reason_at(*line),
                g.print(&s.equation),
                facing_word(Some(facing))
            )
            .unwrap();
        }
    }
    for (line, applied) in &record.domains_read {
        for one in applied {
            let by = domain_said(&one.said, g);
            let whose = match one.define() {
                Some(_) => "define's",
                None => "map's",
            };
            writeln!(
                out,
                "{} has its {whose} argument in the domain by {by}",
                reason_at(*line)
            )
            .unwrap();
        }
    }
    for (line, parts) in &record.obtained_parts {
        let pairs: Vec<String> = parts
            .iter()
            .map(|p| {
                format!("sentence {} part {} is part {}", p.sentence, p.part, p.owed)
            })
            .collect();
        writeln!(out, "{} obtains {}", reason_at(*line), pairs.join(", ")).unwrap();
    }
    for (line, at) in &record.obtained_from {
        writeln!(out, "{} obtains from {}", reason_at(*line), place(at)).unwrap();
    }
    // Where each letter is introduced, at each step whose letters' places
    // differ from the step's before it.
    let mut before: Option<Vec<String>> = None;
    for (i, places) in record.introduced_at.iter().enumerate() {
        let each: Vec<String> = places
            .iter()
            .map(|(letter, at)| format!("{letter} at {}", place(at)))
            .collect();
        if before.as_ref() == Some(&each) {
            continue;
        }
        writeln!(out, "{} has letters {}", called(i), each.join(", ")).unwrap();
        before = Some(each);
    }
    for (line, parts) in &record.cleared {
        let parts: Vec<String> = parts
            .iter()
            .map(|p| {
                let by = match &p.by {
                    NonzeroBy::Stated { at, .. } => match at {
                        StatedIn::Cited { line } => format!("by {line}"),
                        StatedIn::Requires { line } => {
                            format!("by {}", requires_at(thm, *line))
                        }
                        StatedIn::Member => "by its member".to_string(),
                    },
                    NonzeroBy::Numerals => "by its numerals".to_string(),
                    NonzeroBy::Positive { shown, .. } => {
                        format!("a positive integer {}", shown_words(shown, g))
                    }
                };
                format!("{} {by}", g.print(&p.term))
            })
            .collect();
        writeln!(out, "{} divides by {}", reason_at(*line), parts.join(", ")).unwrap();
    }
    for (line, made) in &record.combinations {
        let at = reason_at(*line);
        writeln!(out, "{at} is {}", algebra_made(made, flipped(&at), g)).unwrap();
    }
    for (line, read) in &record.one_by_one {
        let at = reason_at(*line);
        let held: Vec<String> = read.held.iter().map(|h| g.print(h)).collect();
        writeln!(out, "{at} holds as numbers {}", held.join(", ")).unwrap();
        for t in &read.turned {
            writeln!(
                out,
                "{at} meets {} turned, held as {}",
                g.print(&t.met),
                g.print(&t.held)
            )
            .unwrap();
        }
        for t in &read.taken_out {
            let pieces: Vec<String> = t.pieces.iter().map(|p| g.print(p)).collect();
            let rest = t
                .rest
                .as_ref()
                .map_or_else(|| "nothing".to_string(), |r| g.print(r));
            writeln!(
                out,
                "{at} takes {} out of {}, leaving {rest}",
                pieces.join(", "),
                g.print(&t.word)
            )
            .unwrap();
        }
    }
    for ends in &record.interval_ends {
        writeln!(
            out,
            "{} has ends {}, {}",
            g.print(&ends.interval),
            shown_words(&ends.low, g),
            shown_words(&ends.high, g)
        )
        .unwrap();
    }
    // What each line holds, in no order: an equation turned round holds the
    // same facts of its other side first.
    for (line, held) in &record.held_by_lines {
        let mut holds: Vec<String> = held
            .iter()
            .map(|h| {
                format!(
                    "{} holds {} in {} {}",
                    reason_at(*line),
                    g.print(&h.term),
                    h.system.label(),
                    shown_words(&h.shown, g)
                )
            })
            .collect();
        holds.sort();
        for h in holds {
            writeln!(out, "{h}").unwrap();
        }
    }
    for (line, reads) in &record.identities_dropped {
        // The facts a step's memberships read are read in the order the
        // values its citation gives are asked in, which says nothing.
        let mut facts: Vec<String> = Vec::new();
        for read in reads {
            let formula = match &read.read {
                DroppedIn::Claim => "its claim".to_string(),
                DroppedIn::Cited { line } => format!("line {line}"),
                DroppedIn::Requires { line } => reason_at(*line),
                DroppedIn::Row { line } => format!("its row at page line {line}"),
                DroppedIn::Link { line, from } => {
                    let end = if *from { "from" } else { "to" };
                    format!("the term its link at page line {line} goes {end}")
                }
                DroppedIn::Case { line } => format!("its case at page line {line}"),
                DroppedIn::Hypothesis { index } => format!("hypothesis {index}"),
                DroppedIn::Instance { line } => format!("line {line} at its values"),
                DroppedIn::Condition { index, line } => match line {
                    true => format!("the line supplying its condition {index}"),
                    false => format!("its condition {index} at its values"),
                },
                DroppedIn::Guard { index, line } => match line {
                    true => format!("the line putting its value {index} in its set"),
                    false => format!("the membership of its value {index}"),
                },
                DroppedIn::Concluded { index } => {
                    format!("its item's sentence {index} at its values")
                }
                DroppedIn::Asked { index, part } => {
                    format!("part {part} of what its item's reading {index} asks first")
                }
                DroppedIn::Put => "what its substitution makes".to_string(),
                DroppedIn::Ended { part, owed } => match owed {
                    true => format!("what part {part} of it owes where it ends"),
                    false => format!("part {part} of it where it ends"),
                },
                DroppedIn::ChainEnd { last, claim } => {
                    let end = if *last { "last" } else { "first" };
                    match claim {
                        true => format!("the claim's side at its chain's {end} end"),
                        false => format!("its chain's {end} end"),
                    }
                }
                DroppedIn::ChainJoint { link, before } => match before {
                    true => format!("the end its chain's link {link} meets"),
                    false => format!("the start of its chain's link {link}"),
                },
                DroppedIn::RuleValue { claim } => match claim {
                    true => "the claim's side its recursion's rule meets".to_string(),
                    false => "its recursion's rule at the claim's point".to_string(),
                },
                DroppedIn::Exhibited { index, line } => match line {
                    true => format!("the line showing its exhibit's fact {index}"),
                    false => format!("its exhibit's fact {index} at its values"),
                },
                DroppedIn::Obtained { index, owed } => match owed {
                    true => {
                        format!("the part of the \"there is\" its part {index} obtains")
                    }
                    false => format!("part {index} of what it obtains"),
                },
                DroppedIn::Unfolded { index, part } => {
                    format!("fact {part} of its item's sentence {index} read backwards")
                }
                DroppedIn::LinkLine { line, cited } => match cited {
                    true => format!("the line its link at page line {line} cites"),
                    false => format!("its link at page line {line}"),
                },
                DroppedIn::Fact => "a fact a membership read".to_string(),
                DroppedIn::DefineEquation { at, right } => {
                    let side = if *right { "right" } else { "left" };
                    let line = at.line;
                    match at.in_chain {
                        Some(link) => format!(
                            "the {side} side of its chain's link {link}, its define read out"
                        ),
                        None => format!(
                            "the {side} side at page line {line}, its define read out"
                        ),
                    }
                }
            };
            let turned = either_way && faces_back(&read.formula, g);
            let mut dropped: Vec<String> = Vec::new();
            for d in &read.drops {
                let said = format!(
                    "{} reads {formula}, {}, without the {} of {} at {:?}, leaving {} {}",
                    reason_at(*line),
                    g.print(&sides_turned(&read.formula, turned)),
                    d.dropped.element,
                    d.dropped.literal,
                    side_turned(&read.formula, &d.at, turned),
                    g.print(&d.left),
                    shown_words(&d.shown, g)
                );
                match read.read {
                    DroppedIn::Fact => facts.push(said),
                    _ => dropped.push(said),
                }
            }
            // An equation read the other way round drops first what the
            // other side holds.
            if either_way {
                dropped.sort();
            }
            for said in dropped {
                writeln!(out, "{said}").unwrap();
            }
        }
        facts.sort();
        for said in facts {
            writeln!(out, "{said}").unwrap();
        }
    }
    for (line, names) in &record.defines_read {
        writeln!(out, "{} writes out {}", reason_at(*line), names.join(", ")).unwrap();
    }
    let splits = record
        .cases_from
        .iter()
        .flat_map(|(line, splits)| splits.iter().map(move |s| (line, s)));
    for (line, split) in splits {
        let mut said = format!("{} splits {}", reason_at(*line), place(&split.at));
        if took_anything(&split.meeting) {
            write!(said, " met {}", meeting_words(&split.meeting)).unwrap();
        }
        writeln!(out, "{said}").unwrap();
    }
    requires_named(&out, thm)
}

/// `printed` with each requires line the record names by its page line,
/// `requires@409`, named by its step and its place among the step's
/// (`requires_at`), so that a rewrite moving lines leaves the print as it
/// was.
fn requires_named(printed: &str, thm: &Theorem) -> String {
    let mut named = String::new();
    let mut rest = printed;
    while let Some(k) = rest.find(REQUIRES_PREFIX) {
        named.push_str(&rest[..k]);
        let after = &rest[k + REQUIRES_PREFIX.len()..];
        let digits = after.chars().take_while(char::is_ascii_digit).count();
        match after[..digits].parse() {
            Ok(line) => named.push_str(&requires_at(thm, line)),
            Err(_) => named.push_str(REQUIRES_PREFIX),
        }
        rest = &after[digits..];
    }
    named.push_str(rest);
    named
}

/// The requires line on `line`, by its step and its place among the step's
/// requires lines.
pub fn requires_at(thm: &Theorem, line: usize) -> String {
    for step in &thm.steps {
        if let Some(k) = step.requires.iter().position(|r| r.line == line) {
            return format!("requires line {} of {}", k + 1, step.called());
        }
    }
    format!("requires line on line {line}")
}

/// A citation as the record holds it: the item and group, its binding,
/// each conclusion and the way it is read, and where each fact is taken.
/// Why a set is finite, each line and set printed as the page writes it.
fn finite_why(why: &FiniteBy, g: &Grammar) -> String {
    match why {
        FiniteBy::Said(line) => format!("Said({:?})", g.print(&line.0)),
        FiniteBy::Counted { line, at_least_one } => format!(
            "Counted {{ line: {:?}, at_least_one: {at_least_one} }}",
            g.print(&line.0)
        ),
        FiniteBy::Part { line, whole } => format!(
            "Part {{ line: {:?}, whole: {} }}",
            g.print(&line.0),
            finite_why(whole, g)
        ),
        FiniteBy::Covered { line, over } => format!(
            "Covered {{ line: {:?}, over: {} }}",
            g.print(&line.0),
            finite_why(over, g)
        ),
        FiniteBy::Define(name) => format!("Define({name:?})"),
        FiniteBy::Bound(name) => format!("Bound({name:?})"),
        FiniteBy::MemberOf(whole) => format!("MemberOf({})", finite_why(whole, g)),
        FiniteBy::Made(made) => format!("Made({})", making(made, g)),
    }
}

/// How a finite set is made, its parts' reasons printed by `finite_why`.
fn making(made: &Making, g: &Grammar) -> String {
    match made {
        Making::Empty => "Empty".to_string(),
        Making::Listed => "Listed".to_string(),
        Making::Range => "Range".to_string(),
        Making::Minus(a) => format!("Minus({})", finite_why(a, g)),
        Making::Inter(a) => format!("Inter({})", finite_why(a, g)),
        Making::Union(a, b) => {
            format!("Union({}, {})", finite_why(a, g), finite_why(b, g))
        }
        Making::Powerset(a) => format!("Powerset({})", finite_why(a, g)),
        Making::Builder(a) => format!("Builder({})", finite_why(a, g)),
        Making::Image(a) => format!("Image({})", finite_why(a, g)),
        Making::Mapped(a) => format!("Mapped({})", finite_why(a, g)),
        Making::Coset(a) => format!("Coset({})", finite_why(a, g)),
        Making::Applied(name) => format!("Applied({name:?})"),
        Making::Functions(a, b) => {
            format!("Functions({}, {})", finite_why(a, g), finite_why(b, g))
        }
        Making::Product(a, b) => {
            format!("Product({}, {})", finite_why(a, g), finite_why(b, g))
        }
    }
}

/// A citation in one line. `rewritten` says whether the line the record
/// names so is a requires line a rewrite changed, whose meeting with what
/// it supplies is not compared.
fn citation(cited: &Cited, g: &Grammar, rewritten: &dyn Fn(&str) -> bool) -> String {
    // A binding says what each letter stands for, in no order.
    let mut binding: Vec<String> = cited
        .binding
        .iter()
        .map(|(k, v)| format!("{k} := {}", g.print(v)))
        .collect();
    binding.sort();
    let mut bound: Vec<String> = cited
        .bound
        .iter()
        .map(|(k, v)| format!("{k} := {}", g.print(v)))
        .collect();
    bound.sort();
    if !bound.is_empty() {
        binding.push(format!("bound {}", bound.join(", ")));
    }
    let concluded: Vec<String> = cited
        .concluded
        .iter()
        .map(|c| match c.part {
            Some(p) => format!("{} {:?} part {p}", c.sentence, c.way),
            None => format!("{} {:?}", c.sentence, c.way),
        })
        .collect();
    // Each reading's parts asked first, each with the line read from and
    // how it met the part where that took anything (`Cited::firsts`).
    // How a requires line the rewrite changed meets is left out, as it is
    // where the line supplies a hypothesis.
    let first_words = |f: &First| match &f.meeting {
        Some(m)
            if took_anything(m)
                && !matches!(&f.by, SuppliedBy::Line(at) if rewritten(&at.line)) =>
        {
            format!("{} met {}", supplier(g, &f.by), meeting_words(m))
        }
        _ => supplier(g, &f.by),
    };
    let firsts: Vec<String> = cited
        .firsts
        .iter()
        .filter(|reading| !reading.is_empty())
        .map(|reading| {
            let parts: Vec<String> = reading.iter().map(first_words).collect();
            format!("[{}]", parts.join(", "))
        })
        .collect();
    let from = if firsts.is_empty() {
        "no line".to_string()
    } else {
        firsts.join(", ")
    };
    // Each by where the item writes it: hypothesis line, then sentence,
    // each from 1; with how the fact met it where that took anything, and
    // the set a "for all" was narrowed to.
    let supplied: Vec<String> = cited
        .supplied
        .iter()
        .map(|s| {
            let mut said = match s.at {
                Some(at) => {
                    format!(
                        "{}.{} {}",
                        at.line + 1,
                        at.sentence + 1,
                        supplier(g, &s.by)
                    )
                }
                None => supplier(g, &s.by),
            };
            // How a requires line the rewrite changed meets is left out, as
            // that line's own citation is (`RequiresRewrite::omitted`).
            let changed = matches!(&s.by, SuppliedBy::Line(at) if rewritten(&at.line));
            if let Some(m) = s.meeting.as_ref().filter(|m| took_anything(m) && !changed)
            {
                write!(said, " met {}", meeting_words(m)).unwrap();
            }
            if let Some(n) = &s.narrowed {
                write!(said, " narrowed to {}", g.print(&n.to)).unwrap();
            }
            for w in &s.witnesses {
                write!(
                    said,
                    " at {} := {}, {} by {}",
                    w.letter,
                    g.print(&w.value),
                    g.print(&w.said),
                    supplier(g, &w.member)
                )
                .unwrap();
            }
            said
        })
        .chain(cited.kinds.iter().map(|k| {
            let by = k.line.as_deref().unwrap_or("its own shape");
            format!("{}.1 {} of its kind by {by}", k.at.line + 1, k.letter)
        }))
        .collect();
    // Each letter's number systems, the item's then its value's, in no
    // order.
    let mut letters: Vec<String> = cited
        .item_letters
        .iter()
        .map(|l| {
            let item = l.item_system.map_or("none", |s| s.label());
            let value = l.value_system.map_or("none", |s| s.label());
            match l.value_set {
                Some(set) => {
                    format!("{} {item} from {value}, the set {}", l.letter, set.label())
                }
                None => format!("{} {item} from {value}", l.letter),
            }
        })
        .collect();
    letters.sort();
    let facings: Vec<&str> = cited.facings.iter().map(|f| facing_word(*f)).collect();
    // Which part of a property's body each claim sentence is, where one is.
    let within = match cited.within.iter().any(Option::is_some) {
        true => {
            let parts: Vec<String> = cited
                .within
                .iter()
                .map(|w| w.map_or("whole".to_string(), |j| format!("part {j}")))
                .collect();
            format!("; within {}", parts.join(", "))
        }
        false => String::new(),
    };
    // How each conclusion met the claim's sentence: as written, or what the
    // meeting took to meet them; apart where they did not meet as wholes.
    let met: Vec<String> = cited
        .meetings
        .iter()
        .map(|m| match m {
            None => "apart".to_string(),
            Some(m) => meeting_words(m),
        })
        .collect();
    // What a definition read backwards asks of its right side, where one is.
    let unfolded = match cited.unfolded.iter().any(Option::is_some) {
        true => {
            let each: Vec<String> = cited
                .unfolded
                .iter()
                .map(|u| match u {
                    None => "none".to_string(),
                    Some(parts) => format!("[{}]", unfolded_parts(parts, g, rewritten)),
                })
                .collect();
            format!("; unfolded {}", each.join(", "))
        }
        false => String::new(),
    };
    // The sentence an obtain takes its "there is" from, counted across the
    // item's groups.
    let obtained = cited
        .obtained
        .map_or(String::new(), |k| format!("; obtains sentence {k}"));
    format!(
        "cites {} group {}; {}; concludes {}{obtained}; from {from}; supplied by {}; letters {}; facing {}; met {}{within}{unfolded}",
        cited.item,
        cited.group,
        binding.join(", "),
        concluded.join(", "),
        supplied.join(", "),
        letters.join(", "),
        facings.join(", "),
        met.join(", "),
    )
}

/// Whether a meeting took anything to meet two trees, a spelling read
/// otherwise included, which a backend writing the two alike passes over
/// (`Meeting::as_written`).
fn took_anything(m: &Meeting) -> bool {
    !m.as_written() || m.respells() || in_other_form(m)
}

/// Whether either tree was read in its other form, `X ⊆ A` as `X ∈ 𝒫A`.
fn in_other_form(m: &Meeting) -> bool {
    [Tree::First, Tree::Second]
        .into_iter()
        .any(|t| m.other_forms(t).next().is_some())
}

/// What a meeting took to meet two trees, in words; "as written" where it
/// took nothing.
fn meeting_words(m: &Meeting) -> String {
    let mut took: Vec<&str> = Vec::new();
    for (flag, word) in [
        (m.turned, "turned"),
        (m.permuted, "permuted"),
        (m.renamed, "renamed"),
        (m.respells(), "respelled"),
        (in_other_form(m), "in its other form"),
        (m.reads_out_define(), "defines read out"),
        (m.drops_identity(), "identities dropped"),
        (!m.flips.is_empty(), "flipped"),
    ] {
        if flag {
            took.push(word);
        }
    }
    match took.is_empty() {
        true => "as written".to_string(),
        false => took.join(" and "),
    }
}

/// The parts of a definition's right side (`Cited::unfolded`): each fact
/// and what supplies it, each witness with its membership and its body's
/// parts.
fn unfolded_parts(
    parts: &[Unfolded],
    g: &Grammar,
    rewritten: &dyn Fn(&str) -> bool,
) -> String {
    let each: Vec<String> = parts
        .iter()
        .map(|p| match p {
            Unfolded::Fact { fact, by, meeting } => {
                let mut said = format!("{} by {}", g.print(fact), supplier(g, by));
                // How a requires line the rewrite changed meets is left
                // out, as it is of a supplier (`citation`).
                let changed = matches!(by, SuppliedBy::Line(at) if rewritten(&at.line));
                if let Some(m) =
                    meeting.as_ref().filter(|m| took_anything(m) && !changed)
                {
                    write!(said, " met {}", meeting_words(m)).unwrap();
                }
                said
            }
            Unfolded::Witness {
                value,
                member,
                body,
            } => format!(
                "witness {} with {}; {}",
                g.print(value),
                unfolded_parts(slice::from_ref(member.as_ref()), g, rewritten),
                unfolded_parts(body, g, rewritten)
            ),
        })
        .collect();
    each.join(", ")
}

/// How the one membership rule derives a membership (`record::Shown`), in
/// words: by its shape and its terms, never a line's text, which a respelt
/// line changes and the record's meaning does not.
fn shown_words(shown: &Shown, g: &Grammar) -> String {
    let part = |p: &ShownPart| {
        format!(
            "{} in {} {}",
            g.print(&p.term),
            p.system.label(),
            shown_words(&p.shown, g)
        )
    };
    let parts = |ps: &[&ShownPart]| {
        let each: Vec<String> = ps.iter().map(|p| part(p)).collect();
        format!("[{}]", each.join("; "))
    };
    match shown {
        Shown::Walked { reason, taken } => match taken.as_slice() {
            [] => format!("walked {reason:?}"),
            _ => format!(
                "walked {reason:?} {}",
                parts(&taken.iter().collect::<Vec<_>>())
            ),
        },
        Shown::Stated { .. } => "stated".to_string(),
        Shown::Whole { op, parts: whole } => {
            format!(
                "by the {op} row {}",
                parts(&whole.iter().collect::<Vec<_>>())
            )
        }
        Shown::Summed {
            pointwise: Some(_), ..
        } => "summed by a line at every index".to_string(),
        Shown::Summed { body: Some(b), .. } => format!("summed {}", parts(&[b])),
        Shown::Summed { .. } => "summed".to_string(),
        Shown::Powered { base, exponent } => {
            format!("a power {}", parts(&[base, exponent]))
        }
        Shown::Valued { at, .. } => match at.as_ref() {
            InDomain::Within(p) => format!("valued {}", parts(&[p])),
            InDomain::Ranged => "valued over its range".to_string(),
            InDomain::Stated { .. } => "valued at a stated point".to_string(),
        },
        Shown::Cased { value, otherwise } => {
            format!("by cases {}", parts(&[value, otherwise]))
        }
        Shown::Beside {
            other, other_shown, ..
        } => format!("beside {} {}", g.print(other), shown_words(other_shown, g)),
        Shown::Entry { matrix, .. } => format!("an entry of {}", g.print(matrix)),
        Shown::Determinant { matrix, .. } => {
            format!("the determinant of {}", g.print(matrix))
        }
        Shown::Trace { matrix, .. } => format!("the trace of {}", g.print(matrix)),
    }
}

/// Which way an equation or congruence faces another, in a word.
fn facing_word(facing: Option<Facing>) -> &'static str {
    match facing {
        Some(Facing::Straight) => "straight",
        Some(Facing::Turned) => "turned",
        None => "none",
    }
}

/// Where a fact stands in a line, by its sentence and part, and the rule
/// where the line implies it (`record::FirstAt`).
pub fn place(f: &FirstAt) -> String {
    let mut at = f.line.clone();
    if let Some(s) = f.sentence {
        write!(at, " sentence {s}").unwrap();
    }
    if let Some(p) = f.part {
        write!(at, " part {p}").unwrap();
    }
    if let Some(rule) = f.implied {
        write!(at, " implied by {rule:?}").unwrap();
    }
    at
}

/// What one part of an order step rests on (`record::OrderPart`).
fn order_part(part: &OrderPart, flipped: bool) -> String {
    let facts = |of: &[OrderFact]| -> String {
        of.iter().map(order_fact).collect::<Vec<_>>().join(", ")
    };
    let mut said = match &part.restates {
        Some(r) => format!(
            "restates {}{}",
            order_fact(&r.by),
            if r.turned != flipped { ", turned" } else { "" }
        ),
        None => format!("adds [{}]", facts(&part.uses)),
    };
    if !part.split.is_empty() {
        write!(said, " split on [{}]", facts(&part.split)).unwrap();
    }
    if let Some(w) = part.weakened {
        write!(said, " weakened from {w:?}").unwrap();
    }
    if let Some(c) = &part.combination {
        write!(said, " as {}", weighed(c, &order_fact)).unwrap();
    }
    said
}

/// What puts a define's or a map's argument in its domain.
fn domain_said(said: &DomainSaid, g: &Grammar) -> String {
    match said {
        DomainSaid::Line { at, .. } => place(at),
        DomainSaid::Introduced(at) => {
            format!("its introduction, {}", place(at))
        }
        DomainSaid::TakenFrom(at) => {
            format!("the set it is taken from, {}", place(at))
        }
        DomainSaid::Member { set } => {
            format!("the claim's member, of {}", g.print(set))
        }
        DomainSaid::SumRange { range } => {
            format!("the sum's range, {}", g.print(range))
        }
        DomainSaid::Shown { shown, .. } => shown_words(shown, g),
        DomainSaid::ShownReadOut { shown, read, .. } => {
            format!(
                "{}, written out as {}",
                shown_words(shown, g),
                g.print(read)
            )
        }
        DomainSaid::Supplied(by) => {
            format!("what supplies a hypothesis, {}", supplier(g, by))
        }
        DomainSaid::Between { low, high } => {
            let bound = |b: &MemberBound| {
                format!("{} by {}", g.print(&b.bound), g.print(&b.member))
            };
            format!(
                "its ends, at least the first by {}, at most the last by {}",
                weighed(low, &bound),
                weighed(high, &bound)
            )
        }
        DomainSaid::Valued { typed, by, at } => format!(
            "the type {}, from {}, its own argument {} there by {}",
            g.print(typed),
            supplier(g, by),
            g.print(&at.arg),
            domain_said(&at.said, g)
        ),
    }
}

/// How an order step's part combines its facts (`record::Weighed`): each
/// fact and the claim denied at its multiple, and a split's two readings.
fn weighed<F>(found: &Weighed<F>, fact: &dyn Fn(&F) -> String) -> String {
    let added = |a: &Added<F>| match a {
        Added::Fact(f) => fact(f),
        Added::Denied => "the claim denied".to_string(),
    };
    match found {
        Weighed::Sum(sum) => sum
            .iter()
            .map(|m| format!("{} times {}", m.times, added(&m.added)))
            .collect::<Vec<_>>()
            .join(" + "),
        Weighed::Split { at, below, above } => format!(
            "{} taken both ways, below ({}), above ({})",
            added(at),
            weighed(below, fact),
            weighed(above, fact)
        ),
    }
}

/// A cited equation multiplied on both sides (`record::EquationUsed`).
fn equation_used(
    used: &EquationUsed,
    flipped: bool,
    group: &str,
    g: &Grammar,
) -> String {
    let by = |m: &Option<Node>| match m {
        Some(m) => g.print(m),
        None => "nothing".to_string(),
    };
    let turned = match used.turned != flipped {
        true => " turned round",
        false => "",
    };
    format!(
        "{}{turned} between {} and {} in {group}",
        order_fact(&used.fact),
        by(&used.before),
        by(&used.after),
    )
}

/// How an `algebra` claim is made of the lines it cites
/// (`record::AlgebraMade`), read as the claim turned round where it is
/// `flipped`: an equation or a disequality turned round is made of the
/// cited ones times the multipliers' negatives.
fn algebra_made(made: &AlgebraMade, flipped: bool, g: &Grammar) -> String {
    match made {
        AlgebraMade::Sum(sum) => {
            let terms: Vec<String> = sum
                .terms
                .iter()
                .map(|t| {
                    let by = signed(&t.multiplier, flipped, g);
                    format!("{} times {}", order_fact(&t.fact), g.print(&by))
                })
                .collect();
            let terms = match terms.is_empty() {
                true => "nothing".to_string(),
                false => terms.join(" + "),
            };
            let linear = if sum.linear { ", its sums linear" } else { "" };
            format!("the sum of {terms}, reading {}{linear}", sum.reading)
        }
        AlgebraMade::Rescaled(r) => format!(
            "{} times {}, its equation the claim's times {} at reading {}",
            order_fact(&r.fact),
            g.print(&signed(&r.by, flipped, g)),
            g.print(&signed(&r.back.multiplier, flipped, g)),
            r.back.reading
        ),
        AlgebraMade::Pairs(each) => {
            let each: Vec<String> = each
                .iter()
                .map(|(at, one)| format!("at {at:?} {}", algebra_made(one, flipped, g)))
                .collect();
            format!("by coordinate: {}", each.join("; "))
        }
        AlgebraMade::Group(made) => match &made.used {
            None => format!("one product in {}", made.group),
            Some(used) => equation_used(used, flipped, made.group.as_str(), g),
        },
        // A sum modulo 2 has no sign to turn.
        AlgebraMade::Ring(made) => {
            let moves = made.moves.iter().map(|m| {
                format!(
                    "{} moved past {} leaving {}, by {}",
                    g.print(&m.mover),
                    g.print(&m.past),
                    g.print(&m.becomes),
                    equation_used(&m.used, false, made.group.as_str(), g)
                )
            });
            let used = made.used.iter();
            let used = used.map(|u| {
                let by = equation_used(&u.equation, false, made.group.as_str(), g);
                match u.lifted {
                    true => format!("{by}, lifted to its ring"),
                    false => by,
                }
            });
            let by: Vec<String> = moves.chain(used).collect();
            format!("one sum in 𝔽₂[{}]: {}", made.group, by.join("; "))
        }
        AlgebraMade::Matrices(made) => {
            let terms: Vec<String> = made
                .terms
                .iter()
                .map(|t| {
                    format!(
                        "{}{}{}{} times {} on the {:?}",
                        order_fact(&t.fact),
                        cleared_by(t.cleared.as_ref(), g),
                        transposed(t.transposed),
                        into_number(t.into_number.as_ref(), g),
                        g.print(&t.multiplier),
                        t.side
                    )
                })
                .collect();
            let terms = match terms.is_empty() {
                true => "nothing".to_string(),
                false => terms.join(" + "),
            };
            match &made.cleared {
                Some(f) => format!(
                    "the matrix sum of {terms}, the claim cleared by {}",
                    g.print(f)
                ),
                None => format!("the matrix sum of {terms}"),
            }
        }
    }
}

/// The row and the column an equation between matrices is taken into a
/// number between, where it is (`MatrixCombined::into_number`), "nothing"
/// for a side nothing multiplies; nothing is said where it is not.
fn into_number(between: Option<&RowAndColumn>, g: &Grammar) -> String {
    let Some(RowAndColumn { row, column }) = between else {
        return String::new();
    };
    let side = |m: &Option<Node>| match m {
        Some(m) => g.print(m),
        None => "nothing".to_string(),
    };
    format!(" into a number between {} and {}", side(row), side(column))
}

/// The factor an equation of a matrix combination is cleared by, where it
/// has one (`MatrixCombined::cleared`); nothing is said where it has none.
fn cleared_by(cleared: Option<&Node>, g: &Grammar) -> String {
    match cleared {
        Some(f) => format!(" cleared by {}", g.print(f)),
        None => String::new(),
    }
}

/// That an equation of a matrix combination is transposed before it is
/// multiplied, where it is (`MatrixCombined::transposed`); nothing is said
/// where it is not.
fn transposed(transposed: bool) -> &'static str {
    match transposed {
        true => " transposed",
        false => "",
    }
}

/// Whether `formula` is an equation or a disequality whose sides stand
/// after one another in the other order than their text does: of an equation
/// and the same turned round, one faces back, unless its sides are one.
fn faces_back(formula: &Node, g: &Grammar) -> bool {
    let equation = match formula.children() {
        [inside] => inside,
        _ => formula,
    };
    match (equation.notation() == EQUALITY, equation.children()) {
        (true, [left, right]) => g.print(left) > g.print(right),
        _ => false,
    }
}

/// An equation or a disequality with its two sides swapped where `turned`,
/// as the line turned round writes it; as it is otherwise. A disequality
/// holds its equation, whose sides are one level down.
fn sides_turned(formula: &Node, turned: bool) -> Node {
    match (turned, formula.children()) {
        (true, [left, right]) => {
            formula.with_children(vec![right.clone(), left.clone()])
        }
        (true, [equation]) => formula.with_children(vec![sides_turned(equation, true)]),
        _ => formula.clone(),
    }
}

/// A place in `formula`, an equation or a disequality, on the other side
/// where `turned`: [0, 1] of an equation is [1, 1], and [0, 0, 1] of a
/// disequality [0, 1, 1].
fn side_turned(formula: &Node, at: &[usize], turned: bool) -> Vec<usize> {
    let mut out = at.to_vec();
    let depth = usize::from(formula.children().len() == 1);
    if let (true, Some(side @ 0..=1)) = (turned, out.get_mut(depth)) {
        *side = 1 - *side;
    }
    out
}

/// A multiplier as the record writes it (`checker::formulas::relations`:
/// a negative one under a unary minus), negated where `flipped`.
fn signed(multiplier: &Node, flipped: bool, g: &Grammar) -> Node {
    match (flipped, multiplier.notation() == UNARY_MINUS) {
        (false, _) => multiplier.clone(),
        (true, true) => multiplier.children()[0].clone(),
        (true, false) => page::made_by_name(g, UNARY_MINUS, vec![multiplier.clone()]),
    }
}

/// Where a fact an order step adds stands (`record::OrderFact`).
fn order_fact(fact: &OrderFact) -> String {
    match fact {
        OrderFact::Line(at) => place(at),
        OrderFact::Define(label) => format!("define {label}"),
        OrderFact::Kind {
            define, implied, ..
        } => format!("kind of {define} implied by {implied:?}"),
        OrderFact::Member { implied, .. } => format!("member implied by {implied:?}"),
    }
}

/// What supplies a hypothesis (`record::SuppliedBy`); a walk with the
/// places of the parts it takes from lines (`SaidOnceFact::stated`).
fn supplier(g: &Grammar, by: &SuppliedBy) -> String {
    match by {
        SuppliedBy::Line(at) => place(at),
        SuppliedBy::SaidOnce(at) => format!("once {}", place(at)),
        SuppliedBy::Walked(walked) => {
            let mut said = format!("walked {:?}", walked.reason);
            for part in &walked.stated {
                write!(
                    said,
                    "; {} in {:?} by {}",
                    g.print(&part.term),
                    part.system,
                    supplier(g, &part.by)
                )
                .unwrap();
            }
            said
        }
        // How the fact met the line at the member is a backend's to read.
        SuppliedBy::Through {
            carrier, member, ..
        } => {
            format!(
                "through {} and {}",
                supplier(g, carrier),
                supplier(g, member)
            )
        }
        SuppliedBy::Bound { letter } => format!("bound {letter}"),
        SuppliedBy::Identity(met) => format!("identity {met:?}"),
        SuppliedBy::Numerals { apart: None } => "numerals".to_string(),
        SuppliedBy::Numerals { apart: Some(at) } => format!("numerals apart at {at:?}"),
        SuppliedBy::Either { side, by } => {
            format!("either {side:?} by {}", supplier(g, by))
        }
        // A part's supplier; how it met the line is a backend's to read.
        SuppliedBy::Parts(parts) => format!(
            "parts [{}]",
            parts
                .iter()
                .map(|p| supplier(g, &p.by))
                .collect::<Vec<_>>()
                .join("; ")
        ),
        SuppliedBy::Pointwise(rule) => format!(
            "pointwise {} at {} in {} in {:?}",
            g.print(&rule.term),
            rule.letter,
            g.print(&rule.domain),
            rule.system
        ),
        SuppliedBy::MatrixPointwise(rule) => format!(
            "matrices pointwise {} at {} in {} in {}",
            g.print(&rule.term),
            rule.letter,
            g.print(&rule.domain),
            g.print(&rule.set)
        ),
        SuppliedBy::OnAPart {
            declared,
            typed,
            narrowed,
        } => format!(
            "on a part {} of {} by {}",
            g.print(&narrowed.to),
            g.print(declared),
            supplier(g, typed)
        ),
        SuppliedBy::DefinedValues { values, by, over } => {
            let over = match over {
                Some(domain) => format!(" over {}", g.print(domain)),
                None => String::new(),
            };
            format!("values {}{over} by {}", g.print(values), supplier(g, by))
        }
        SuppliedBy::Unstated => "unstated".to_string(),
    }
}
