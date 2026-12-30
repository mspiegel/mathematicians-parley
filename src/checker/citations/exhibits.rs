//! Exhibits, instantiations and the values they write.

use std::{iter, slice};

use super::*;
use crate::checker::record::{AtClaim, MetTrees};
use crate::citing::{says_range, BoundLevel};
use crate::matching::Meeting;

/// An exhibit's lines say every part of its body at one value.
///
/// `exhibit, from L` claims a bare "there is", and the lines L state its
/// body with some value in place of the bound letter (`SYNTAX.md`). Each
/// part is stated, the value's membership of the domain among them: "there
/// is d ∈ ℤ with d > 1, d divides p" at d = 2 asks 2 ∈ ℤ and 2 > 1 as
/// surely as 2 divides p, since `READERS.md` writes a dull fact wherever
/// what a step rests on demands it, a numeral's included.
pub fn check_exhibited(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
) {
    for step in thm.steps.iter().filter(|s| s.just.head.is(Method::Exhibit)) {
        check_exhibit(report, thm, step, library, known);
    }
}

/// Whether the line `r` an exhibit cites states a part of its body, short
/// of a letter's membership of its domain, at some value: the line shows
/// the reader the value (`SYNTAX.md`, `exhibit`: "the reader finds the
/// value by comparing"), as `p·q = p·q` shows n := q for "there is n ∈ ℕ
/// with p·q = p·n", though the equation would name its value itself.
pub(in crate::checker) fn shows_value(
    step: &Step,
    r: &str,
    library: &Library,
    known: &Known,
) -> bool {
    let scope = known.scope(step);
    let Some(written) = scope.get(r) else {
        return false;
    };
    let said = known.supplied(written);
    let parts = known.parts(step, library);
    let cite = parts.cite(library);
    parts.claims.iter().any(|claim| {
        let facts = exhibit_facts(&parts.facts, library);
        let read = shown(claim, &facts, &cite, known)
            .map(|at| at.exhibited)
            .or_else(|| exhibited(claim, library));
        let Some(Exhibited { wants, letters }) = read else {
            return false;
        };
        let mut sites = Sites::new();
        for t in &wants {
            binding_sites(t, &library.ctx, &[], &mut sites);
        }
        wants.iter().filter(|w| !says_range(w, &letters)).any(|w| {
            // The line itself says the part at the value, and not only
            // an equation true of itself there, n = n of q = n.
            supply(
                slice::from_ref(w),
                &said,
                &Binding::new(),
                &letters,
                &cite,
                &sites,
                true,
            )
            .is_some_and(|at| {
                let there = substitute_apart(w, &at, &library.ctx);
                said.iter()
                    .any(|s| known.alike_through(s, &there, cite.unfolds).is_some())
            })
        })
    })
}

/// One exhibit's claim, a "there is", each part of it said of one value by
/// what the step cites or requires.
pub(super) fn check_exhibit(
    report: &mut Report,
    thm: &Theorem,
    step: &Step,
    library: &Library,
    known: &Known,
) {
    let parts = known.parts(step, library);
    let cite = parts.cite(library);
    let written: Vec<Node> = step
        .claim
        .sentences()
        .iter()
        .filter_map(|s| known.read_as_written(s))
        .collect();
    let facts = exhibit_facts(&parts.facts, library);
    for (claim, as_written) in parts.claims.iter().zip(&written) {
        // An exhibit claims a "there is" and shows a value for it
        // (`SYNTAX.md`, `exhibit`).
        let Some(ex) = exhibited(claim, library) else {
            if library.ctx.existences.contains(&claim.notation()) {
                continue;
            }
            report.say(
                    &thm.path,
                    step.just.line,
                    format!(
                        "{} is an exhibit, and {} is no \"there is\" for it to give a value of",
                        step.called(),
                        known.print(as_written)
                    ),
                );
            continue;
        };
        if shown(claim, &facts, &cite, known).is_some() {
            continue;
        }
        let Some(at) = most_said_value(&ex, &facts, &cite, known) else {
            report.say(
                    &thm.path,
                    step.just.line,
                    format!(
                        "{} exhibits a value, and nothing it cites or requires says the claim's body of any one value",
                        step.called()
                    ),
                );
            continue;
        };
        let Exhibited { wants, letters } = ex;
        let shown = exhibited(as_written, library)
            .map(|e| e.wants)
            .filter(|w| w.len() == wants.len())
            .unwrap_or_else(|| wants.clone());
        let values: Vec<String> = letters
            .iter()
            .filter_map(|l| {
                at.get(l.as_str())
                    .map(|v| format!("{l} := {}", known.print(v)))
            })
            .collect();
        for (want, show) in wants.iter().zip(&shown) {
            if holds_at(want, &at, &facts, &cite, known) {
                continue;
            }
            report.say(
                    &thm.path,
                    step.just.line,
                    format!(
                        "{} exhibits {}, so it needs {}, and nothing it cites or requires says it",
                        step.called(),
                        values.join(", "),
                        known.print(&substitute_apart(show, &at, &library.ctx))
                    ),
                );
        }
    }
}

/// What an exhibit reads its values from: what the step cites and
/// requires, with the parts of each and the types said otherwise.
pub(super) fn exhibit_facts(cited: &[Node], library: &Library) -> Vec<Node> {
    let mut facts = with_parts(cited, library);
    let typed: Vec<Node> = facts
        .iter()
        .filter_map(|f| type_said_otherwise(f, library))
        .collect();
    facts.extend(typed);
    facts
}

/// Where each property in what an exhibit asks may decide what it stands
/// for (`binding_sites`).
pub(super) fn exhibit_sites(wants: &[Node], library: &Library) -> Sites {
    let mut sites = Sites::new();
    for t in wants {
        binding_sites(t, &library.ctx, &[], &mut sites);
    }
    sites
}

/// A term equals itself, which no line need write: gH = aH at a = g is
/// stated by nothing and needs nothing; a define the citation cites is
/// read out where the two sides differ (`Cite`).
pub(super) fn equal_to_itself(w: &Node, cite: &Cite, known: &Known) -> bool {
    w.notation() == EQUALITY
        && w.children().len() == 2
        && known
            .alike_through(&w.children()[0], &w.children()[1], cite.unfolds)
            .is_some()
}

/// The value an exhibit shows, each letter bound: one under which the facts
/// state every part of what it asks, or every part but the equations, each
/// of which is then a term equal to itself. None where no value is shown,
/// which `check_exhibit` reports.
pub(super) fn exhibit_value(
    ex: &Exhibited,
    facts: &[Node],
    cite: &Cite,
    known: &Known,
) -> Option<Binding> {
    let library = cite.library;
    let sites = exhibit_sites(&ex.wants, library);
    let stated = |wants: &[Node]| {
        supply(
            wants,
            facts,
            &Binding::new(),
            &ex.letters,
            cite,
            &sites,
            true,
        )
    };
    let (equations, rest): (Vec<Node>, Vec<Node>) = ex
        .wants
        .iter()
        .cloned()
        .partition(|w| w.notation() == EQUALITY && w.children().len() == 2);
    stated(&ex.wants).or_else(|| {
        if equations.is_empty() {
            return None;
        }
        stated(&rest).filter(|at| {
            equations.iter().all(|e| {
                equal_to_itself(&substitute_apart(e, at, &library.ctx), cite, known)
            })
        })
    })
}

/// Whether a part `w` of what an exhibit asks holds at the value `at`: it is
/// then an equation of a term with itself, or a fact says it, alike but for
/// what goes without saying (`Known::alike`), as x = −(b + T)/3 says
/// x = −(b + 1·T)/3; a define the citation cites is read out where the two
/// differ (`Cite`).
pub(super) fn holds_at(
    w: &Node,
    at: &Binding,
    facts: &[Node],
    cite: &Cite,
    known: &Known,
) -> bool {
    let w = substitute_apart(w, at, &cite.ctx);
    equal_to_itself(&w, cite, known)
        || facts
            .iter()
            .any(|f| known.alike_through(f, &w, cite.unfolds).is_some())
}

/// The value the most parts of what an exhibit asks are said of, each
/// part's own line suggesting one, every letter bound; None where no part
/// suggests one.
pub(super) fn most_said_value(
    ex: &Exhibited,
    facts: &[Node],
    cite: &Cite,
    known: &Known,
) -> Option<Binding> {
    let Exhibited { wants, letters } = ex;
    let sites = exhibit_sites(wants, cite.library);
    // A letter's bare membership, n ∈ ℕ, fits every number in ℕ, and
    // a numeral's membership is said once (`said_once`), so the value
    // it suggests is no reading of the claim: what the body says is
    // asked first, and wins where as many parts are said of each.
    let bare = |w: &Node| says_range(w, letters);
    let mut best: Option<(usize, Binding)> = None;
    for w in wants
        .iter()
        .filter(|w| !bare(w))
        .chain(wants.iter().filter(|w| bare(w)))
    {
        let Some(at) = supply(
            slice::from_ref(w),
            facts,
            &Binding::new(),
            letters,
            cite,
            &sites,
            true,
        ) else {
            continue;
        };
        if !letters.iter().all(|l| at.contains_key(l.as_str())) {
            continue;
        }
        let count = wants
            .iter()
            .filter(|w| holds_at(w, &at, facts, cite, known))
            .count();
        if best.as_ref().is_none_or(|(most, _)| count > *most) {
            best = Some((count, at));
        }
    }
    best.map(|(_, at)| at)
}

/// The value an exhibit shows, as `check_exhibit` accepts one: the value
/// `exhibit_value` reads, where the facts state each part, and otherwise
/// the value the most parts are said of where every part holds there
/// (`holds_at`). None where the exhibit shows no value.
pub(super) fn shown_value(
    ex: &Exhibited,
    facts: &[Node],
    cite: &Cite,
    known: &Known,
) -> Option<Binding> {
    exhibit_value(ex, facts, cite, known).or_else(|| {
        most_said_value(ex, facts, cite, known)
            .filter(|at| ex.wants.iter().all(|w| holds_at(w, at, facts, cite, known)))
    })
}

/// What each exhibit step shows, by the line of its justification: for each
/// sentence of its claim, the value each letter of its "there is" stands
/// for, as `check_exhibit` reads it, and where each fact it asks of them
/// stands among the lines the step names, its requires lines and the `let`
/// lines in scope (`supplied_at`); None for a sentence that is no "there
/// is" the step gives a value of. The build exhibits these values.
pub fn exhibit_values(
    thm: &Theorem,
    library: &Library,
    known: &Known,
) -> IndexMap<usize, Vec<Option<Exhibit>>> {
    thm.steps
        .iter()
        .filter(|s| s.just.head.is(Method::Exhibit))
        .map(|step| {
            let parts = known.parts(step, library);
            let cite = parts.cite(library);
            let facts = exhibit_facts(&parts.facts, library);
            let values = parts
                .claims
                .iter()
                .map(|claim| {
                    let ShownAt {
                        exhibited: ex,
                        values,
                    } = shown(claim, &facts, &cite, known)?;
                    let asked =
                        ex.wants.iter().cloned().map(Supplying::sought).collect();
                    let shown = supplied_at(
                        step,
                        &step.just.refs,
                        None,
                        asked,
                        Values {
                            binding: &values,
                            bound: None,
                        },
                        None,
                        known,
                        library,
                    );
                    Some(Exhibit { values, shown })
                })
                .collect();
            (step.just.line, values)
        })
        .collect()
}

/// What a "there is" asks of the value exhibited for it: each letter in its
/// domain, then each part of the body; and the letters.
pub(super) struct Exhibited {
    pub(super) wants: Vec<Node>,
    pub(super) letters: BTreeSet<String>,
}

/// What an exhibit asks, and the values that show it.
struct ShownAt {
    exhibited: Exhibited,
    values: Binding,
}

/// What the facts show of a claim's "there is", as `check_exhibit` accepts
/// it: a value for each letter of the nest where they state its innermost
/// body, and otherwise for as many of the outer letters as leave a "there
/// is" the facts state whole. "There is g ∈ S with j(g) = σ" states the body
/// of "there is f : S → T with there is g ∈ S with f(g) = σ" at f := j, and
/// no g need be named (`SYNTAX.md`, `exhibit`).
fn shown(claim: &Node, facts: &[Node], cite: &Cite, known: &Known) -> Option<ShownAt> {
    let nested = there_is_nest(claim).count();
    (1..=nested).rev().find_map(|levels| {
        let exhibited = exhibited_to(claim, levels, cite.library)?;
        let values = shown_value(&exhibited, facts, cite, known)?;
        Some(ShownAt { exhibited, values })
    })
}

/// Each "there is" of the claim's nest, from the outermost in: the claim,
/// its body where that is one again, and so on.
fn there_is_nest(claim: &Node) -> impl Iterator<Item = &Node> {
    let is_one =
        |n: &&Node| matches!(n.notation(), THERE_IS | THERE_IS_SOME | THERE_IS_GROUP);
    iter::successors(Some(claim).filter(is_one), move |at| {
        BoundLevel::of(at)
            .and_then(|(_, inner)| inner)
            .filter(is_one)
    })
}

/// What the claim's "there is" asks, all of its nest opened.
pub(super) fn exhibited(claim: &Node, library: &Library) -> Option<Exhibited> {
    exhibited_to(claim, there_is_nest(claim).count(), library)
}

/// What the claim's "there is" asks, the outer `levels` of its nest opened:
/// the rest of it is its body.
fn exhibited_to(claim: &Node, levels: usize, library: &Library) -> Option<Exhibited> {
    // The letters and their domains, then the body: a "there is" whose body
    // is a "there is" again, as "there are k, m, n ∈ ℕ with …" builds, binds
    // each letter in turn. "There is s ∈ S" binds its letter over nothing,
    // and asks only that the value is in S.
    let mut bound: Vec<BoundLevel> = Vec::new();
    let mut body = Some(claim);
    for at in there_is_nest(claim).take(levels) {
        let (level, inner) = BoundLevel::of(at)?;
        bound.push(level);
        body = inner;
    }
    if bound.is_empty() {
        return None;
    }
    let mut wants: Vec<Node> = bound
        .iter()
        .map(|level| level.said(library.env.g))
        .collect();
    if let Some(body) = body {
        wants.extend(conjuncts(body, library));
    }
    let letters = bound
        .iter()
        .flat_map(|l| l.names)
        .map(|name| name.text().to_string())
        .collect();
    Some(Exhibited { wants, letters })
}

/// An instantiation's values are in the domains they are put in.
///
/// `instantiate v := t in line L, from L2`: line L says "for all v ∈ X, B",
/// and L2 supplies t ∈ X (`SYNTAX.md`), or a requires line does. A numeral
/// is no exception: `y := 1` in "for all x, y ∈ ℤ" asks 1 ∈ ℤ, written
/// `requires 1 ∈ ℤ: arithmetic`, as a cited item's hypothesis does.
pub fn check_instantiated(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
) {
    for step in &thm.steps {
        if !step.just.head.is(Method::Instantiate) {
            continue;
        }
        let Some(target) = step.just.target.clone() else {
            continue;
        };
        let Some(line) = known.scope(step).get(&target).cloned() else {
            continue;
        };
        let parts = known.parts(step, library);
        let unfolds = parts.unfolds.as_deref();
        let alike = |a: &Node, b: &Node| known.alike_through(a, b, unfolds).is_some();
        let written = values_written(step, known);
        // Each thing the line says, as the page writes it; None where the
        // line does not read.
        let mut said: Vec<Option<Node>> = known
            .says(&line)
            .iter()
            .map(|s| Some(s.written.clone()))
            .collect();
        if !known.reads(&line) {
            said.push(None);
        }
        // What the values put in the domains need, each found among the
        // step's facts; unjudged where a domain is one `bound_in` does not
        // read, or a membership is missing and reported.
        let mut wants: Vec<Node> = Vec::new();
        let mut judged = true;
        for read in said {
            let Some(read) = read else {
                judged = false;
                continue;
            };
            // The part instantiated is one the values fit, as
            // `check_instance_claimed` takes it: inside a block, a line
            // "for all a, for all x" also says "for all x" at the block's
            // letter, which the values for a and x do not fit.
            if fit_of(&read, &parts.seed) != Fit::Fits {
                continue;
            }
            // A cited line may meet a condition of the line as well, "if ε
            // > 0 then" in "for all ε > 0", which the elaborator judges.
            if read
                .walk()
                .iter()
                .any(|n| matches!(n.notation(), IMPLICATION | CONDITIONAL))
            {
                judged = false;
            }
            let binders = binders_of(&read);
            if !binders
                .iter()
                .any(|b| parts.seed.contains_key(&b.names[0].text()))
            {
                continue;
            }
            for m in value_memberships(&read, &parts.seed, &written, library) {
                // A function's type is its membership of the functions
                // between its sets (`type_said_otherwise`), so `g : X → Y`
                // supplies g for "for all f : X → Y" (`SYNTAX.md`).
                let supplied = parts.facts.iter().any(|f| {
                    alike(f, &m.read)
                        || type_said_otherwise(f, library)
                            .is_some_and(|member| alike(&member, &m.read))
                });
                if supplied {
                    wants.push(m.read);
                    continue;
                }
                judged = false;
                report.say(
                    &thm.path,
                    step.just.line,
                    format!(
                        "{} puts {} for {} in line {target}, so it needs {}, and nothing it cites or requires says it",
                        step.called(),
                        known.print(&m.value),
                        m.letter,
                        known.print(&m.written)
                    ),
                );
            }
        }
        // A line the step cites supplies a value's membership of its domain
        // (`SYNTAX.md`, instantiate), so one whose absence leaves every
        // membership supplied supplies none: `instantiate x := x in H2, from
        // K2` where K2 lets x ∈ ℝ, which is said once.
        if !judged || wants.is_empty() {
            continue;
        }
        for r in step.just.refs.iter().filter(|r| **r != target) {
            let mut lighter = step.clone();
            lighter.just.refs.retain(|x| x != r);
            let left = known.parts(&lighter, library);
            // A define the claim is read through does work, `e` of line 1
            // read as a + 1 in the claim, though no value needs it.
            let claimed = instance_reading(&lighter, library, known)
                .is_some_and(|read| read.faults.is_empty());
            if claimed
                && wants.iter().all(|w| {
                    left.facts.iter().any(|f| {
                        known.alike_through(f, w, left.unfolds.as_deref()).is_some()
                    })
                })
            {
                report.say(
                    &thm.path,
                    step.just.line,
                    format!(
                        "{} cites {r}, and no value it puts in line {target} needs what it says",
                        step.called()
                    ),
                );
            }
        }
    }
}

/// The values `step` writes, each by the letter it is given to, as the page
/// writes them. A value that does not read is the elaborator's to report,
/// and is left out.
pub(super) fn values_written(step: &Step, known: &Known) -> IndexMap<String, Node> {
    step.just
        .values
        .read(known.env.g, &known.sorts)
        .unwrap_or_default()
        .into_iter()
        .map(|v| (v.name, v.value))
        .collect()
}

/// A value an instantiation puts in a domain of the sentence it reads, and
/// the membership that asks.
pub(super) struct ValueMembership {
    /// The letter of the sentence the value is given to.
    pub(super) letter: String,
    /// The value as the page writes it.
    pub(super) value: Node,
    /// The membership as it is compared, defined names written out.
    pub(super) read: Node,
    /// The membership as the page writes it.
    pub(super) written: Node,
}

/// The membership each value of `seed` asks of its domain in `read`, a
/// sentence of the line an instantiation names as the page writes it,
/// outermost letter first; `written` is the values as the step writes them.
/// A domain may name the letters bound before it, and only those.
pub(super) fn value_memberships(
    read: &Node,
    seed: &Binding,
    written: &IndexMap<String, Node>,
    library: &Library,
) -> Vec<ValueMembership> {
    let mut outer = Binding::new();
    let mut outer_written = Binding::new();
    let mut out = Vec::new();
    for b in binders_of(read) {
        let letter = b.names[0].text();
        let Some(value) = seed.get(&letter) else {
            continue;
        };
        let value_written = written
            .get(letter.as_str())
            .cloned()
            .unwrap_or_else(|| value.clone());
        // The domain is read before its own letter has a value: the x of "for
        // all x ∈ A(x)" is no letter of A(x).
        let domain = b.domain.as_ref();
        let domain_read = domain.map(|d| substitute_apart(d, &outer, &library.ctx));
        let domain_written =
            domain.map(|d| substitute_apart(d, &outer_written, &library.ctx));
        for name in &b.names {
            let Some(value) = seed.get(&name.text()) else {
                continue;
            };
            let as_written = written.get(name.text().as_str()).unwrap_or(value);
            outer.insert(name.text(), value.clone());
            outer_written.insert(name.text(), as_written.clone());
        }
        let said = |values: &Binding, domain: &Option<Node>| match domain {
            Some(domain) => bound_in(&values[&letter], domain, library.env.g),
            None => {
                let group = b.level().said(library.env.g);
                substitute_apart(&group, values, &library.ctx)
            }
        };
        out.push(ValueMembership {
            letter: letter.to_string(),
            read: said(&outer, &domain_read),
            written: said(&outer_written, &domain_written),
            value: value_written,
        });
    }
    out
}

/// `seed` with the letter of `read`'s binders it gives no value, whose
/// domain at the values before it is the set the claim's own "for all"
/// ranges over, `step`'s member (`Known::step_member`), given the claim's
/// letter: "for all j ∈ {1, …, N}" at N := n, read in a claim "for all j ∈
/// {1, …, n}", at j.
pub(super) fn at_claim_letter(
    read: &Node,
    seed: &Binding,
    step: &Step,
    known: &Known,
    library: &Library,
) -> Binding {
    let mut out = seed.clone();
    if let Some(open) = open_at_claim(read, seed, step, known, library) {
        out.insert(open.letter, open.claim);
    }
    out
}

/// The binder of `read` the values in `seed` leave open that a step reads
/// at its claim's own letter (`at_claim_letter`): the first one they give
/// no value, where its domain at the values before it is the set `step`'s
/// member ranges over, a define the step cites read out where the two
/// differ.
pub(super) fn open_at_claim(
    read: &Node,
    seed: &Binding,
    step: &Step,
    known: &Known,
    library: &Library,
) -> Option<OpenAtClaim> {
    let member = known.step_member(step)?;
    let [letter, set] = member.children() else {
        return None;
    };
    let (place, b) = binders_of(read)
        .into_iter()
        .enumerate()
        .find(|(_, b)| !seed.contains_key(&b.names[0].text()))?;
    let domain = substitute_apart(b.domain.as_ref()?, seed, &library.ctx);
    let unfolds = known.unfolds_step(step);
    known
        .alike_through(&domain, set, Some(&unfolds))
        .map(|_| OpenAtClaim {
            place,
            letter: b.names[0].text(),
            claim: letter.clone(),
        })
}

/// A binder an instantiation leaves open, read at the claim's letter
/// (`open_at_claim`).
pub(super) struct OpenAtClaim {
    /// Its place among the line's binders, outermost first.
    pub(super) place: usize,
    /// The letter the instantiated line binds.
    pub(super) letter: Symbol,
    /// The letter of the claim's own "for all".
    pub(super) claim: Node,
}

/// `open_at_claim` of the sentence an instantiation takes, with the line's
/// letter as the page writes it (`Instantiated::at_claim`).
pub(super) fn at_claim_written(
    said: &super::super::library::Said,
    seed: &Binding,
    step: &Step,
    known: &Known,
    library: &Library,
) -> Option<AtClaim> {
    let open = open_at_claim(&said.written, seed, step, known, library)?;
    let written = binders_of(&said.written).into_iter().nth(open.place)?;
    Some(AtClaim {
        letter: written.names[0].text().to_string(),
        claim: open.claim,
    })
}

/// Where each value `step` puts in a domain of `said`, the sentence it
/// instantiates, is shown to be in it (`Instantiated::guards`): among the
/// lines the step names, its requires lines, or the `let` line that says
/// it once, as a citation's hypothesis is (`supplied_at`). A letter the
/// step gives no value is read at the letter of the claim's own "for all"
/// over its domain (`at_claim_letter`), whose membership the claim gives.
pub(super) fn value_guards(
    step: &Step,
    said: &super::super::library::Said,
    seed: &Binding,
    known: &Known,
    library: &Library,
) -> Vec<Guard> {
    let written = values_written(step, known);
    let seed = at_claim_letter(&said.written, seed, step, known, library);
    value_memberships(&said.written, &seed, &written, library)
        .into_iter()
        .map(|m| {
            let supplied = supplied_at(
                step,
                &step.just.refs,
                None,
                vec![Supplying::sought(m.read.clone())],
                Values {
                    binding: &Binding::new(),
                    bound: None,
                },
                None,
                known,
                library,
            )
            .pop();
            let (by, meeting) = match supplied {
                Some(s) => (s.by, s.meeting),
                None => (SuppliedBy::Unstated, None),
            };
            Guard {
                letter: m.letter,
                written: m.written,
                read: m.read,
                by,
                meeting,
            }
        })
        .collect()
}

/// Where each condition an instantiation takes off, `conditions`, stands
/// (`Instantiated::conditions`): among the lines the step names, or its
/// requires lines, as a citation's hypothesis is (`supplied_at`).
pub(super) fn conditions_supplied(
    step: &Step,
    conditions: &[Node],
    known: &Known,
    library: &Library,
) -> Vec<Condition> {
    let supplying = conditions.iter().cloned().map(Supplying::sought).collect();
    supplied_at(
        step,
        &step.just.refs,
        None,
        supplying,
        Values {
            binding: &Binding::new(),
            bound: None,
        },
        None,
        known,
        library,
    )
    .into_iter()
    .map(|s| Condition {
        read: s.want,
        by: s.by,
        meeting: s.meeting,
    })
    .collect()
}

/// Whether `part` is an equation whose two sides are one term, a define of
/// `unfolds` read out where they differ.
pub(super) fn sides_alike(
    part: &Node,
    unfolds: Option<&Unfolds>,
    known: &Known,
) -> bool {
    match part.children() {
        [left, right] if known.ctx.equations.contains(&part.notation()) => {
            known.alike_through(left, right, unfolds).is_some()
        }
        _ => false,
    }
}

/// One binder of a "for all", as `BoundLevel` reads it: a letter and the set
/// it is over, or a group and its identity.
pub(super) struct Binder {
    pub(super) names: Vec<Node>,
    pub(super) domain: Option<Node>,
}

impl Binder {
    fn level(&self) -> BoundLevel<'_> {
        BoundLevel {
            names: &self.names,
            domain: self.domain.as_ref(),
        }
    }
}

/// An instantiation claims what its line says at the values it writes
/// (`SYNTAX.md`, instantiate): the "for all" of the line binding the names
/// it gives values, read at those values, and where what that says is an
/// implication, what it concludes, its conditions being the lines the step
/// cites. Compared as one formula (`Known::alike`), a claim of several
/// sentences as their conjunction.
pub fn check_instance_claimed(
    report: &mut Report,
    thm: &Theorem,
    library: &Library,
    known: &Known,
) {
    for step in &thm.steps {
        if let Some(read) = instance_reading(step, library, known) {
            for said in read.faults {
                report.say(&thm.path, step.just.line, said);
            }
        }
    }
}

/// How each instantiation's instance reaches its claim
/// (`record::Instantiated`), a step's, a calculation row's or a requires
/// line's, by the line of its justification; none for one whose instance
/// does not.
pub fn instantiations(
    thm: &Theorem,
    library: &Library,
    known: &Known,
) -> IndexMap<usize, Instantiated> {
    let mut out = IndexMap::new();
    for step in &thm.steps {
        let as_step = |req: &Requires| {
            let by = req.by.as_ref().ok()?;
            Some(reason_as_step(step, req, by))
        };
        // A row's reason rests on the step's requires lines, as the step does
        // (`Step::requires_under`).
        let rows = chain_reasons(&step.just, &thm.path, known.rows_met());
        let rows = rows.iter().filter_map(as_step).map(|row| Step {
            requires: step.requires.clone(),
            ..row
        });
        let requires = step.requires.iter().filter_map(as_step);
        for at in iter::once(step.clone()).chain(rows).chain(requires) {
            let Some(read) = instance_reading(&at, library, known) else {
                continue;
            };
            if let (true, Some(found)) = (read.faults.is_empty(), read.found) {
                out.insert(at.just.line, found);
            }
        }
    }
    out
}

/// An `instantiate` step read against the line it names: what is wrong, and
/// the instance that reaches the claim.
pub(super) struct InstanceReading {
    pub(super) faults: Vec<String>,
    pub(super) found: Option<Instantiated>,
}

/// `check_instance_claimed` of one step; None for a step that is no
/// instantiation, or whose line or claim another check reports.
pub(super) fn instance_reading(
    step: &Step,
    library: &Library,
    known: &Known,
) -> Option<InstanceReading> {
    let mut reading = InstanceReading {
        faults: Vec::new(),
        found: None,
    };
    if !step.just.head.is(Method::Instantiate) {
        return None;
    }
    let target = step.just.target.clone()?;
    // A line or claim that does not read is another check's to report.
    let line = known.scope(step).get(&target).cloned()?;
    let claim = known.whole_as_written(&step.claim)?;
    {
        let named = known.parts(step, library);
        let seed = &named.seed;
        let unfolds = named.unfolds.as_deref();
        let says = known.says(&line);
        let own = known.sentence_count(&line);
        let fits: Vec<Fit> = says
            .iter()
            .map(|said| fit_of(&said.written, seed))
            .collect();
        // The part instantiated is one the values fit: a part they leave
        // values over gives no instance, however its own letters fall.
        let instances: Vec<(&super::super::library::Said, Node)> = says
            .iter()
            .zip(&fits)
            .filter(|(_, fit)| **fit == Fit::Fits)
            .filter_map(|(said, _)| {
                Some((said, instance_at(&said.written, seed, library)?))
            })
            .collect();
        if !fits.contains(&Fit::Fits) {
            let why = if fits.contains(&Fit::Skips) {
                "quantifies a name the step gives no value, before the ones it does"
            } else if fits.contains(&Fit::Over) {
                "quantifies fewer names than the step gives values"
            } else {
                "claims nothing of every such name"
            };
            reading.faults.push(format!(
                "{} instantiates {target}, which {why}",
                step.called()
            ));
            return Some(reading);
        }
        if instances.is_empty() {
            return None;
        }
        // The instance reaching the claim, and each condition met on the way
        // among what the step names; one it does not supply is said.
        let reached: Vec<(&super::super::library::Said, Concluded)> = instances
            .iter()
            .filter_map(|(said, i)| {
                Some((*said, concludes_claim(i, &claim, unfolds, known)?))
            })
            .collect();
        if let Some((said, concluded)) =
            reached.iter().min_by_key(|(_, c)| c.conditions.len())
        {
            let conditions = &concluded.conditions;
            reading.found = super::super::citations::placed(&target, said, &says, own)
                .map(|at| Instantiated {
                    at,
                    conditions: conditions_supplied(step, conditions, known, library),
                    meeting: concluded.meeting.clone(),
                    met_trees: MetTrees {
                        item: concluded.met.clone(),
                        claim: claim.clone(),
                    },
                    guards: value_guards(step, said, seed, known, library),
                    at_claim: at_claim_written(said, seed, step, known, library),
                });
            // A condition of several parts is met where each part is. An
            // equation whose two sides are then the same needs no line
            // (`SYNTAX.md`, an identity element goes without saying), as
            // k = a + b is at k := a + b.
            let unmet = conditions.iter().find(|c| {
                !conjuncts(c, library).iter().all(|part| {
                    sides_alike(part, unfolds, known)
                        || named
                            .facts
                            .iter()
                            .any(|f| known.alike_through(f, part, unfolds).is_some())
                })
            });
            if let Some(unmet) = unmet {
                reading.faults.push(format!(
                    "instantiating at that term wants {}, which {} does not supply",
                    known.print(unmet),
                    step.called()
                ));
            }
            return Some(reading);
        }
        // Said as the page writes the claim, not as it is compared.
        let written = known
            .whole_as_written(&step.claim)
            .map_or_else(|| step.claim_text(), |w| known.print(&w));
        reading.faults.push(format!(
            "{target} at those terms says {}, and the step claims {written}",
            known.print(&instances[0].1),
        ));
    }
    Some(reading)
}

/// What `said` says at the values `seed` gives the letters it binds, where
/// it is a "for all" binding at least one of them; None otherwise.
/// How an instantiation's values meet a sentence of the line it names
/// (`SYNTAX.md`, `instantiate`): the values are for the sentence's leading
/// "for all" letters, outermost first, each one given.
#[derive(PartialEq)]
pub(super) enum Fit {
    /// The values are for a run of its leading binders.
    Fits,
    /// A leading binder has no value before one that does.
    Skips,
    /// Values are left when its leading binders end.
    Over,
    /// No leading binder is one the values are for.
    Nothing,
}

/// How `seed`, the step's values by letter, meets the sentence `said`.
pub(super) fn fit_of(said: &Node, seed: &Binding) -> Fit {
    let mut body = said;
    let mut taken = 0;
    let mut skipped = false;
    while let Some(Universal { letters, inner }) = Universal::of(body) {
        if letters.iter().all(|l| seed.contains_key(&l.text())) {
            if skipped {
                return Fit::Skips;
            }
            taken += letters.len();
        } else if taken > 0 {
            break;
        } else {
            skipped = true;
        }
        body = inner;
    }
    match taken {
        0 => Fit::Nothing,
        n if n < seed.len() => Fit::Over,
        _ => Fit::Fits,
    }
}

/// A "for all" with no value put in it yet: "for all x ∈ S, B" and "for all
/// X ⊆ A, B" bind x over a set; "for all sets X, B" binds X over every set,
/// and "for all groups" a group and its identity.
struct Universal<'n> {
    letters: &'n [Node],
    inner: &'n Node,
}

impl<'n> Universal<'n> {
    fn of(node: &'n Node) -> Option<Universal<'n>> {
        let kids = node.children();
        match (node.notation(), kids) {
            (FOR_ALL, [_, _, inner]) | (FOR_ALL_SETS, [_, inner]) => Some(Universal {
                letters: &kids[..1],
                inner,
            }),
            (FOR_ALL_GROUPS, [_, _, inner]) => Some(Universal {
                letters: &kids[..2],
                inner,
            }),
            _ => None,
        }
    }
}

/// `said` at the values `seed` gives the letters it binds first; None where
/// it gives none of them one.
pub(super) fn instance_at(
    said: &Node,
    seed: &Binding,
    library: &Library,
) -> Option<Node> {
    let mut body = said.clone();
    let mut put = Binding::new();
    while let Some(Universal { letters, inner }) = Universal::of(&body) {
        let values: Vec<&Node> =
            letters.iter().filter_map(|l| seed.get(&l.text())).collect();
        if values.len() < letters.len() {
            break;
        }
        for (letter, value) in letters.iter().zip(values) {
            put.insert(letter.text(), value.clone());
        }
        body = inner.clone();
    }
    (!put.is_empty()).then(|| substitute_apart(&body, &put, &library.ctx))
}

/// What an instance comes to on its way to the claim (`concludes_claim`).
pub(super) struct Concluded {
    /// Each implication's condition taken off, outermost first.
    pub(super) conditions: Vec<Node>,
    /// How what is left meets the claim.
    pub(super) meeting: Meeting,
    /// What is left, the first tree of `meeting`.
    pub(super) met: Node,
}

/// The conditions an instance asks on its way to the claim: none where it
/// is the claim, and each implication's condition taken off until what is
/// left is; None where it never is. A define of `unfolds` is read out where
/// the two differ, and the meeting records where.
pub(super) fn concludes_claim(
    instance: &Node,
    claim: &Node,
    unfolds: Option<&Unfolds>,
    known: &Known,
) -> Option<Concluded> {
    let mut at = instance.clone();
    let mut asked = Vec::new();
    loop {
        if let Some(meeting) = known.alike_through(&at, claim, unfolds) {
            return Some(Concluded {
                conditions: asked,
                meeting,
                met: at,
            });
        }
        match (at.notation(), at.children()) {
            (IMPLICATION | CONDITIONAL, [condition, then]) => {
                asked.push(condition.clone());
                at = then.clone();
            }
            _ => return None,
        }
    }
}

/// The binders a sentence opens with, outermost first.
pub(super) fn binders_of(node: &Node) -> Vec<Binder> {
    let mut out = Vec::new();
    let mut node = node.clone();
    while matches!(node.notation(), FOR_ALL | FOR_ALL_GROUPS) {
        let Some((level, Some(inner))) = BoundLevel::of(&node) else {
            break;
        };
        out.push(Binder {
            names: level.names.to_vec(),
            domain: level.domain.cloned(),
        });
        node = inner.clone();
    }
    out
}
