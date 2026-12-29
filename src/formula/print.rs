//! A tree written back as the page writes it.
//!
//! A message that names a formula the tools built, rather than one cut from
//! the page, prints it: `requires −f(c) ∈ ℝ` from the membership the
//! instantiation asks. Each node is written by the plain pattern of the
//! notation that built it, with its children in the holes, and a negation is
//! written by the pattern its record declares for it, so `not (a = b)` comes
//! out `a ≠ b`. A child at the edge of a pattern is bracketed where the
//! parser would otherwise read it into a different tree, by the same
//! precedence the parser uses. A child between two tokens is bracketed only
//! where the tokens after it would extend its last term, as the bracket of
//! f(x) does in `lim(x → a) (f + g)(x) = L`.

use super::grammar::{letter_set, Grammar};
use super::node::{Node, Sort};
use super::notation::{binds_tighter, Notation, Part, Tighter, RAISED_HOLE};
use super::notation_id::Spelling;
use super::page;
use super::token::raised;
use crate::matching::map_of_values;
use crate::notations::{APPLICATION, ELEMENT_IN_RING, LOGICAL_NOT, MAP, NUMERAL};

impl Grammar {
    /// The node as page text.
    pub fn print(&self, node: &Node) -> String {
        let node = as_written(node);
        if node.children().is_empty() {
            return node.text().to_string();
        }
        // A negation its record spells as one pattern: `a ≠ b`.
        if node.notation() == LOGICAL_NOT && node.children().len() == 1 {
            let inner = &node.children()[0];
            if let Some(n) = self.writing(inner.spelling()).find(|n| {
                n.folds.is_some()
                    && n.writes(inner)
                    && holes(n) == inner.children().len()
            }) {
                return self.fill(n, inner.children());
            }
        }
        // A set the page never writes alone, joined from two holes by the
        // spelling that writes it: "there is f ∈ (the functions from X to
        // Y) with …" is `there is f : X → Y with …`.
        if let Some((n, parts)) = self.joined_term(node) {
            return self.fill(n, &parts);
        }
        if self.plain(node).is_none() {
            if let Some(n) = self.placed_by(node.spelling()).filter(|n| {
                n.places.as_ref().map(Vec::len) == Some(node.children().len())
            }) {
                return self.fill(n, &with_letter_left_out(self, n, node));
            }
        }
        match self.plain(node) {
            Some(n) => self.fill(n, node.children()),
            None => {
                let inner: Vec<String> =
                    node.children().iter().map(|c| self.print(c)).collect();
                format!("{}({})", node.notation_name(), inner.join(", "))
            }
        }
    }

    /// The spelling that joins two of its holes into a set or a pair where `node`
    /// holds that, and the children it is filled with: the node's own,
    /// that taken apart into the two it was joined from. None where no
    /// spelling joins what the node holds.
    fn joined_term(&self, node: &Node) -> Option<(&Notation, Vec<Node>)> {
        self.writing(node.spelling()).find_map(|n| {
            let j = n.joins.as_ref()?;
            let at = j.first - 1;
            let set = node.children().get(at)?;
            let fits = n.spelling() == node.spelling()
                && joins_a_term(n)
                && holes(n) == node.children().len() + 1
                && set.spelling() == j.by.spelling
                && set.children().len() == 2;
            if !fits {
                return None;
            }
            let mut parts = node.children().to_vec();
            parts.splice(at..=at, set.children().iter().cloned());
            Some((n, parts))
        })
    }

    /// The plain pattern a node of this notation and literal is written by,
    /// where it has one: what each hole takes and what it yields.
    pub fn written_by(&self, spelling: Spelling) -> Option<&Notation> {
        let literal = spelling.text();
        self.of_record(spelling.notation).find(|n| {
            *n.literal == *literal
                && n.places.is_none()
                && n.nests.is_none()
                && n.bounds.is_none()
                && n.joins.is_none()
                && n.wrap.is_none()
        })
    }

    /// The pattern of this record and literal that writes more holes than
    /// the node it builds holds, and adds no other rule, where the notation
    /// has no plain one: `lim(_ → _) _(_) = _`, whose bound letter, written
    /// twice, is no part of the node (`places`).
    pub fn placed_by(&self, spelling: Spelling) -> Option<&Notation> {
        let literal = spelling.text();
        self.of_record(spelling.notation)
            .find(|n| *n.literal == *literal && leaves_holes_out(n))
    }

    /// The pattern of this record and literal that joins two neighbouring
    /// holes into a set the page never writes alone, `there is _ : _ → _
    /// with _`, where it has one.
    pub fn joined_by(&self, spelling: Spelling) -> Option<&Notation> {
        let literal = spelling.text();
        self.of_record(spelling.notation)
            .find(|n| *n.literal == *literal && joins_a_term(n))
    }

    /// The pattern a node is written by: its own notation's, with its
    /// literal, as many holes as it has children or fewer where a run of
    /// them repeats, and none of the rules a second spelling adds. A pattern
    /// raising a hole, its own record's or one spelling the node's notation
    /// (`superscript` spells `power`), writes the node where the child there
    /// is a numeral, and is then the one taken: `x²` for x^2, as the page
    /// writes it.
    fn plain(&self, node: &Node) -> Option<&Notation> {
        let raised_numerals = |n: &Notation| {
            let fills = n.parts.iter().filter(|p| p.fills());
            n.parts.contains(&Part::Raised)
                && fills.zip(node.children()).all(|(part, child)| {
                    *part != Part::Raised || child.notation() == NUMERAL
                })
        };
        let spelt = |n: &Notation| {
            n.writes(node)
                || n.parts.contains(&Part::Raised) && n.spelling() == node.spelling()
        };
        let plain_parts = |n: &&Notation| {
            spelt(n)
                && n.folds.is_none()
                && n.places.is_none()
                && n.nests.is_none()
                && n.bounds.is_none()
                && n.joins.is_none()
                && n.wrap.is_none()
                && (holes(n) == node.children().len()
                    || n.repeat
                        .as_ref()
                        .is_some_and(|r| r.run.extra(node.children().len()).is_some()))
        };
        // Each pattern `spelt` takes writes the node's spelling.
        let mut written = self.writing(node.spelling()).filter(plain_parts);
        let raising = written.clone().find(|n| raised_numerals(n));
        raising.or_else(|| written.find(|n| !n.parts.contains(&Part::Raised)))
    }

    /// The pattern with each child in its hole, as the record writes the
    /// pattern's spacing.
    ///
    /// A child of a hole that repeats is written after what the pattern
    /// writes before that hole, so each repeat of a run is written after the
    /// separator spaced as the pattern writes it: `, ` in {_, _, _, _}, ` = `
    /// in _ = _ = _, and `, ` then ` ∈ ` in a map's `x ∈ A, y ∈ B, z ∈ C`.
    fn fill(&self, n: &Notation, children: &[Node]) -> String {
        let last = n.parts.len() - 1;
        // Each hole's part, by the hole's place among the holes.
        let places: Vec<usize> =
            (0..n.parts.len()).filter(|&i| n.parts[i].fills()).collect();
        let segments = segments(&n.pattern);
        let count = children.len();
        let mut out = String::new();
        for (at, child) in children.iter().enumerate() {
            let hole = n.hole_of(at, count);
            out.push_str(segments.get(hole).copied().unwrap_or_default());
            let Some(&i) = places.get(hole) else { continue };
            if n.parts[i] == Part::Raised {
                out.push_str(&raised(&child.text()));
                continue;
            }
            let text = self.print(child);
            let repeats = n.repeat.as_ref().is_some_and(|r| {
                (r.run.first..r.run.first + r.run.size).contains(&hole)
            });
            let edge = if repeats {
                None
            } else if i == 0 {
                Some(Edge::Left)
            } else if i == last {
                Some(Edge::Right)
            } else {
                None
            };
            let bracket = match edge {
                Some(e) => self.brackets(n, child, e),
                None => {
                    !repeats && self.taken_by_what_follows(child, &n.parts[i + 1..])
                }
            };
            out.push_str(&if bracket { format!("({text})") } else { text });
        }
        out.push_str(segments.last().copied().unwrap_or_default());
        out
    }

    /// Whether a child in a hole between two tokens needs brackets because
    /// what the pattern writes after the hole would extend the child's last
    /// term. A pattern of no level opening on a hole, as f(x) is, reads its
    /// operand as the last name before its tokens, so where the tokens after
    /// the hole are that pattern's, up to its next hole, the child is
    /// bracketed: in `lim(x → a) _(x) = L` the functions f + g are written
    /// (f + g), since f + g(x) reads g(x). `a ≡ _ (mod n)` writes `(mod`
    /// after its hole, which no such pattern does.
    fn taken_by_what_follows(&self, child: &Node, after: &[Part]) -> bool {
        let opens_on_tokens = self
            .opening_on_a_hole()
            .any(|m| same_tokens_to_a_hole(&m.parts[1..], after));
        opens_on_tokens && self.ends_open(child)
    }

    /// Whether a child is written by a pattern ending in a hole, which a
    /// token after it may extend.
    fn ends_open(&self, child: &Node) -> bool {
        let child = as_written(child);
        !child.children().is_empty()
            && self
                .writing(child.spelling())
                .find(|n| n.writes(child))
                .is_some_and(|n| n.parts.last().is_some_and(Part::is_hole))
    }

    /// Whether a child at an edge of `outer` needs brackets, by the rules the
    /// parser reads it with (`expression`).
    ///
    /// On the left, the outer pattern extends a term only where the term's
    /// level binds tighter, or is the same level and the pattern chains to
    /// the left; a term with no level is extended freely. On the right, the
    /// term the hole reads stops at any pattern that competes with the outer
    /// one, ending in a hole or declaring a level, unless that pattern binds
    /// tighter or is the same level nesting to the right.
    fn brackets(&self, outer: &Notation, child: &Node, edge: Edge) -> bool {
        let child = as_written(child);
        if child.children().is_empty() {
            return false;
        }
        // A pattern of no level that a term opens, as f(x) is, reads its
        // operand as the last name before its token, so a child ending in a
        // hole is bracketed to be the operand: (g ∘ f)(x), not g ∘ (f(x)).
        if outer.level.is_empty() {
            return matches!(edge, Edge::Left) && self.ends_open(child);
        }
        let Some(inner) = self
            .plain(child)
            .or_else(|| self.writing(child.spelling()).find(|n| n.writes(child)))
        else {
            return true;
        };
        let tighter =
            binds_tighter(&self.tighter, &inner.level, &outer.level) == Tighter::Yes;
        match edge {
            Edge::Left => {
                let Some(level) = self
                    .of_record(child.notation())
                    .next()
                    .map(|n| n.level.as_str())
                    .filter(|level| !level.is_empty())
                else {
                    return false;
                };
                let tighter =
                    binds_tighter(&self.tighter, level, &outer.level) == Tighter::Yes;
                let chains =
                    level == outer.level && outer.assoc.as_deref() == Some("left");
                !(tighter || chains)
            }
            Edge::Right => {
                let competes = inner.parts[inner.parts.len() - 1].is_hole()
                    || !inner.level.is_empty();
                let nests = inner.level == outer.level
                    && inner.assoc.as_deref() == Some("right");
                competes && !(tighter || nests)
            }
        }
    }
}

/// The node the page writes for `node`: an element of a group standing in
/// the group's ring is written as the element.
fn as_written(node: &Node) -> &Node {
    match (node.notation(), node.children()) {
        (ELEMENT_IN_RING, [element]) => element,
        _ => node,
    }
}

/// Which edge of a pattern a hole stands at.
#[derive(Clone, Copy)]
enum Edge {
    Left,
    Right,
}

/// Whether a pattern joins two neighbouring holes into a set or a pair, and
/// adds no other rule: "there is f : X → Y with …" joins X and Y into the
/// functions from X to Y, and `f(x, y)` joins x and y into the pair f takes.
/// A join into a formula, "for all x ∈ S with A, B", is a
/// second spelling of what the plain pattern writes, and is not one.
fn joins_a_term(n: &Notation) -> bool {
    n.joins.as_ref().is_some_and(|j| {
        let whole = ["set", "pair"].iter().any(|s| j.by.yields.starts_with(s));
        whole && j.then == j.first + 1
    }) && n.places.is_none()
        && n.nests.is_none()
        && n.bounds.is_none()
        && n.wrap.is_none()
}

/// Whether a pattern writes holes the node it builds does not hold, and adds
/// no other rule (`Grammar::placed_by`).
fn leaves_holes_out(n: &Notation) -> bool {
    n.places.as_ref().is_some_and(|p| p.len() < holes(n))
        && n.folds.is_none()
        && n.nests.is_none()
        && n.bounds.is_none()
        && n.joins.is_none()
        && n.wrap.is_none()
}

/// The letters a pattern's left-out holes may be written with, in the order
/// they are tried: the first the node writes nowhere.
const LEFT_OUT_LETTERS: [&str; 8] = ["x", "t", "s", "u", "v", "w", "y", "z"];

/// What fills each hole `n` writes, for a node that holds only those its
/// `places` name: each of the node's children in its place, and each hole
/// the node leaves out one letter. That letter is the one the text wrote
/// there (`Node::left_out`), and for a node no text wrote, the first the
/// node writes nowhere, so that the text is plain to a reader. The parser
/// reads those holes as one name and drops them, so whatever letter they
/// hold, even one the node writes, the text reads back as the node.
fn with_letter_left_out(g: &Grammar, n: &Notation, node: &Node) -> Vec<Node> {
    let places = n.places.as_deref().unwrap_or_default();
    let letter = match node.left_out() {
        Some(written) => written.as_str(),
        None => {
            let written = node.names();
            LEFT_OUT_LETTERS
                .iter()
                .find(|l| !written.contains(**l))
                .copied()
                .unwrap_or(LEFT_OUT_LETTERS[0])
        }
    };
    let mapped = n.maps.and_then(|m| {
        let at = places.iter().position(|p| *p == m.formula)?;
        Some((m, node.children()[at].clone()))
    });
    // A function the pattern writes by its value, a map by its rule in its
    // own letter and any other applied to the letter (`Maps`). A map whose
    // rule is another function's value, n ∈ ℕ ↦ u(n), is applied as well:
    // `lim(n → ∞) u(n)` reads as the limit of u.
    if let Some((m, function)) = mapped {
        let own = match (function.notation(), function.children()) {
            (MAP, [own, domain, rule]) => {
                let held = |hole: usize| {
                    let at = places.iter().position(|p| *p == hole);
                    &node.children()
                        [at.expect("the node holds what a letter runs over")]
                };
                let over = letter_set(g, own, m.runs, held).spelt_alike(domain);
                (over && map_of_values(&function).is_none())
                    .then(|| (own.clone(), rule.clone()))
            }
            _ => None,
        };
        let (letter, value) = own.unwrap_or_else(|| {
            let letter = Node::name(Sort::none(), letter);
            let applied =
                page::made_by_name(g, APPLICATION, vec![function, letter.clone()]);
            (letter, applied)
        });
        return (1..=holes(n))
            .map(|hole| match places.iter().position(|p| *p == hole) {
                _ if hole == m.formula => value.clone(),
                Some(i) => node.children()[i].clone(),
                None => letter.clone(),
            })
            .collect();
    }
    (1..=holes(n))
        .map(|hole| match places.iter().position(|p| *p == hole) {
            Some(i) => node.children()[i].clone(),
            None => Node::name(Sort::none(), letter),
        })
        .collect()
}

/// Whether two runs of parts open on the same tokens, at least one, and
/// each then comes to a hole.
fn same_tokens_to_a_hole(a: &[Part], b: &[Part]) -> bool {
    let run = a.iter().take_while(|p| p.literal().is_some()).count();
    run > 0
        && a.get(run).is_some_and(Part::is_hole)
        && b.get(run).is_some_and(Part::is_hole)
        && b.get(..run) == Some(&a[..run])
}

fn holes(n: &Notation) -> usize {
    n.parts.iter().filter(|p| p.fills()).count()
}

/// What a pattern writes before each of its holes and after the last,
/// spacing included: `the map sending `, ` ∈ `, `, `, ` ∈ `, ` to ` and
/// `` of `the map sending _ ∈ _, _ ∈ _ to _`.
fn segments(pattern: &str) -> Vec<&str> {
    pattern.split(['_', RAISED_HOLE]).collect()
}
