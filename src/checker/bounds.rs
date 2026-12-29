//! What the lines in scope at each step bound below (`citing::bounds`), as
//! the checker reads them: the statement's hypotheses, and the lines a step
//! may cite (`CheckedTheorem::bounds`). A backend that writes a square root
//! or a real power as a real one where its base is at least 0 takes that
//! from here.

use std::sync::Arc;

use super::citations;
use super::library::{Known, Said, Stated};
use crate::citing::bounds::{
    self, Bound, BoundsAsk, PartBounds, RangeEnds, SaidBounds,
};
use crate::citing::{index_system, set_system, Introduced};
use crate::formula::{page, Grammar, Node};
use crate::matching;
use crate::matching::Context;
use crate::notations::{
    APPLICATION, COMMA_CONJUNCTION, CONDITIONAL, CONJUNCTION, FOR_ALL, IMPLICATION,
    INTEGER_RANGE, ORDER, PRODUCT, SQUARE_ROOT, SUM, THERE_IS,
};
use crate::rules::System;

/// The checker's view for the bounds rule: the letters in scope, what the
/// lines bound, and how a sum is read.
struct ScopeAsk<'a> {
    letters: Introduced,
    said: SaidBounds,
    ctx: &'a Context,
}

impl BoundsAsk for ScopeAsk<'_> {
    fn bounds(&self) -> &SaidBounds {
        &self.said
    }

    fn same(&self, a: &Node, b: &Node) -> bool {
        matching::alike_top(a, b, self.ctx)
    }

    fn natural_letter(&self, letter: &str) -> bool {
        matches!(self.letters.get(letter), Some(System::N | System::N0))
    }

    fn summed_nonnegative(&self, node: &Node) -> bool {
        let Some(summed) = Summed::of(node) else {
            return false;
        };
        if !summed.index.is_name() {
            return false;
        }
        let mut letters = self.letters.clone();
        letters.shift_remove(&*summed.index.text());
        if let Some(RangeEnds { from, .. }) = summed.range {
            if let Some(s @ (System::N | System::N0)) = index_system(from) {
                letters.insert(summed.index.text().to_string(), s);
            }
        }
        let inner = ScopeAsk {
            said: bounds::inside_sum(self, summed.index, summed.range),
            letters,
            ctx: self.ctx,
        };
        bounds::nonnegative(&inner, summed.term)
    }

    fn exponential(&self, node: &Node) -> bool {
        node.notation() == APPLICATION
            && node.children().first().is_some_and(|f| &*f.text() == "exp")
    }
}

/// A sum or a product taken apart: its index, the range it runs over where
/// it runs over one, and its term.
struct Summed<'n> {
    index: &'n Node,
    range: Option<RangeEnds<'n>>,
    term: &'n Node,
}

impl<'n> Summed<'n> {
    fn of(node: &'n Node) -> Option<Summed<'n>> {
        match (node.notation(), node.children()) {
            (SUM | PRODUCT, [index, from, to, term]) => Some(Summed {
                index,
                range: Some(RangeEnds { from, to }),
                term,
            }),
            (_, [index, set, term])
                if matches!(&*node.notation_name(), "sum-over" | "product-over") =>
            {
                let range = match (set.notation(), set.children()) {
                    (INTEGER_RANGE, [from, to]) => Some(RangeEnds { from, to }),
                    _ => None,
                };
                Some(Summed { index, range, term })
            }
            _ => None,
        }
    }
}

/// What `lines` bound below, read with `letters` (`bounds::from_lines`).
pub fn said_by(lines: &[Node], letters: &Introduced, ctx: &Context) -> SaidBounds {
    let ask = ScopeAsk {
        letters: letters.clone(),
        said: SaidBounds::default(),
        ctx,
    };
    let lines: Vec<&Node> = lines.iter().collect();
    let mut out = SaidBounds::default();
    bounds::from_lines(&ask, &lines, &mut out);
    out
}

/// `A ≥ 0` of each real letter A that `lines` assert an order of √A for, and
/// `said`, what they bound, does not bound: only a real number is ordered,
/// and √A is real only of an A at least 0. Only what a line asserts: an order inside a ↔, an "if" or a "not"
/// is mentioned there.
pub fn roots_said(
    lines: &[Node],
    letters: &Introduced,
    said: &SaidBounds,
    ctx: &Context,
    g: &Grammar,
) -> Vec<Node> {
    let ask = ScopeAsk {
        letters: letters.clone(),
        said: said.clone(),
        ctx,
    };
    let mut roots: Vec<&Node> = Vec::new();
    for line in lines {
        roots_asserted(line, &mut roots);
    }
    let mut out: Vec<Node> = Vec::new();
    for root in roots {
        let [under] = root.children() else {
            continue;
        };
        let real = letters
            .get(&*under.text())
            .is_some_and(|s| s.within(System::R));
        if !under.is_name() || !real || bounds::nonnegative(&ask, under) {
            continue;
        }
        let zero = page::numeral("0");
        let Some(at_least) = page::made_as(g, "_ ≥ _", vec![under.clone(), zero])
        else {
            continue;
        };
        if !out.iter().any(|o| ask.same(o, &at_least)) {
            out.push(at_least);
        }
    }
    out
}

/// The square roots a line asserts an order of: √x a side of one that is the
/// line, or a part of its "and"s. A line that only says √x ∈ ℝ is written as
/// that, of the principal root, which a real root would make true of any x.
fn roots_asserted<'n>(line: &'n Node, out: &mut Vec<&'n Node>) {
    let root = |n: &Node| n.notation() == SQUARE_ROOT;
    match (line.notation(), line.children()) {
        (CONJUNCTION | COMMA_CONJUNCTION, parts) => {
            for part in parts {
                roots_asserted(part, out);
            }
        }
        (ORDER, sides) => out.extend(sides.iter().filter(|s| root(s))),
        _ => {}
    }
}

/// The bound `at_least`, `A ≥ 0`, is (`roots_said`).
pub fn root_bound(at_least: &Node) -> Bound {
    Bound {
        term: at_least.children()[0].clone(),
        least: 0,
        said_by: Some(at_least.clone()),
        said_at: None,
    }
}

/// `said`, what the lines in scope bound, with what `lines` beside them bound
/// below, read with `letters` and `said` (`bounds::from_lines`): a line
/// bounding a term by one `said` bounds, n ≥ N of an N ≥ 1, bounds it too.
pub fn said_beside(
    lines: &[Node],
    letters: &Introduced,
    said: &SaidBounds,
    ctx: &Context,
) -> SaidBounds {
    let ask = ScopeAsk {
        letters: letters.clone(),
        said: said.clone(),
        ctx,
    };
    let lines: Vec<&Node> = lines.iter().collect();
    let mut out = said.clone();
    bounds::from_lines(&ask, &lines, &mut out);
    out
}

/// Each bound of `said` that one of `lines` states, placed where the line
/// states it (`Bound::said_at`), as a citation of the line is placed
/// (`citations::placed`): at the line's saying written as `said_by` is. A
/// bound already placed keeps its place; one no line states, a fact the
/// checker derives, has none.
pub fn place(said: &mut SaidBounds, lines: &[(String, Stated)], known: &Known) {
    if said
        .terms
        .iter()
        .all(|b| b.said_at.is_some() || b.said_by.is_none())
    {
        return;
    }
    let read: Vec<(&str, Arc<[Said]>, usize)> = lines
        .iter()
        .map(|(label, stated)| {
            (
                label.as_str(),
                known.says(stated),
                known.sentence_count(stated),
            )
        })
        .collect();
    for bound in &mut said.terms {
        let Some(by) = bound.said_by.as_ref().filter(|_| bound.said_at.is_none())
        else {
            continue;
        };
        bound.said_at = read.iter().find_map(|(label, says, own)| {
            let s = says
                .iter()
                .filter(|s| s.implied.is_none())
                .find(|s| s.written.spelt_alike(by))?;
            citations::placed(label, s, says, *own)
        });
    }
}

/// What the parts before each part of `lines` bound below, read with
/// `letters` and `said` (`citing::bounds::PartBounds`), added to `out`
/// where it holds nothing for those parts yet: inside "for all x ∈ S" or
/// "there is x ∈ S" with x in S's system and bounded by it
/// (`bounds::binder_least`, `PartBounds::binders`), and each later part of an "and", a comma
/// conjunction, an implication or a conditional read knowing the earlier.
pub fn parts_bounded(
    lines: &[Node],
    letters: &Introduced,
    said: &SaidBounds,
    ctx: &Context,
    out: &mut PartBounds,
) {
    let ask = ScopeAsk {
        letters: letters.clone(),
        said: said.clone(),
        ctx,
    };
    for line in lines {
        part_bounds_in(line, &ask, out);
    }
}

/// The least `letter`, a define's argument, is in `domain`, read with
/// `letters` and `said` (`bounds::binder_least`), added to `out`'s binders
/// as a binder's letter is.
pub fn argument_bounded(
    letter: &Node,
    domain: &Node,
    letters: &Introduced,
    said: &SaidBounds,
    ctx: &Context,
    out: &mut PartBounds,
) {
    let ask = ScopeAsk {
        letters: letters.clone(),
        said: said.clone(),
        ctx,
    };
    out.binders
        .entry(bounds::binder_key(letter, domain))
        .or_insert(bounds::binder_least(&ask, domain));
}

/// `parts_bounded` of one formula, read with `ask`.
fn part_bounds_in(node: &Node, ask: &ScopeAsk<'_>, out: &mut PartBounds) {
    if let ([letter, set, body], FOR_ALL | THERE_IS) =
        (node.children(), node.notation())
    {
        part_bounds_in(set, ask, out);
        let mut letters = ask.letters.clone();
        match set_system(set, &ask.letters) {
            Some(system) => letters.insert(letter.text().to_string(), system),
            None => letters.shift_remove(&*letter.text()),
        };
        let least = bounds::binder_least(ask, set);
        out.binders
            .entry(bounds::binder_key(letter, set))
            .or_insert(least);
        let inner = ScopeAsk {
            said: bounds::inside_binder(&ask.said, letter, least),
            letters,
            ctx: ask.ctx,
        };
        part_bounds_in(body, &inner, out);
        return;
    }
    let and =
        ask.ctx.conjunctions.contains(&node.notation()) && node.children().len() == 2;
    let guarded = and
        || matches!(
            node.notation(),
            COMMA_CONJUNCTION | IMPLICATION | CONDITIONAL
        );
    for (i, child) in node.children().iter().enumerate() {
        if !guarded || i == 0 {
            part_bounds_in(child, ask, out);
            continue;
        }
        let before = &node.children()[..i];
        let lines: Vec<&Node> = before.iter().collect();
        let mut added = SaidBounds::default();
        bounds::from_lines(ask, &lines, &mut added);
        let inner = ScopeAsk {
            said: ask.said.with(&added),
            letters: ask.letters.clone(),
            ctx: ask.ctx,
        };
        out.before.entry(bounds::parts_key(before)).or_insert(added);
        part_bounds_in(child, &inner, out);
    }
}

/// Whether a number is at least 1 by the letters in scope and what the lines
/// bound (`citing::bounds::least`): 2, n of an n ∈ ℕ, k + 1 of a k ∈ ℕ₀, or
/// a term a line says is at least 1. What a count given as a number must be
/// to make its set finite (`citing::finite::finite_sets`).
pub fn positive_by<'a>(
    letters: &Introduced,
    said: &SaidBounds,
    ctx: &'a Context,
) -> impl Fn(&Node) -> bool + 'a {
    let ask = ScopeAsk {
        letters: letters.clone(),
        said: said.clone(),
        ctx,
    };
    move |n: &Node| bounds::least(&ask, n).is_some_and(|least| least >= 1)
}
