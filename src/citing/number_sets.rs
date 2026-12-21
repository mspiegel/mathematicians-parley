//! The number system a set letter's members are in, as the page's lines say
//! it: D of `D ⊆ ℝ` or `D ∈ 𝒫ℝ` holds reals, and c of `{1, …, i} ∖ c`
//! holds integers, as the set it is joined with does.
//!
//! A set's sort says only that it holds numbers. The checker records which
//! numbers (`CheckedTheorem::set_systems`), for a backend whose sets are
//! typed: Lean's `Set ℤ` or `Set ℝ`. Metamath's sets are untyped, so it
//! needs none of this.

use std::collections::BTreeSet;

use indexmap::IndexMap;

use crate::formula::{Node, Whole};
use crate::rules::System;

use super::once::set_system;
use crate::notations::{APPLICATION, FUNCTION_TYPE, INTEGER_RANGE, MEMBERSHIP};

/// The number system each letter is in by the lines putting it in sets of
/// numbers, A of `A ∈ ℝ ∖ ℚ`: the widest of those sets' systems, a set
/// letter's by `sets` (`set_letter_systems`). A letter no line puts in such
/// a set is not among them.
pub fn element_systems(
    lines: &[&Node],
    sets: &IndexMap<String, System>,
) -> IndexMap<String, System> {
    let mut out: IndexMap<String, System> = IndexMap::new();
    for node in lines.iter().flat_map(|l| l.walk()) {
        let [x, set] = node.children() else {
            continue;
        };
        if node.notation() != MEMBERSHIP || !x.is_name() {
            continue;
        }
        let system = match set_system(set) {
            Some(s) => s,
            None if set.is_name() => match sets.get(&*set.text()) {
                Some(s) => *s,
                None => continue,
            },
            None => continue,
        };
        out.entry(x.text().to_string())
            .and_modify(|held| {
                if held.within(system) {
                    *held = system;
                }
            })
            .or_insert(system);
    }
    out
}

/// The function letters a line gives a type between sets of numbers, f of
/// `f : D → ℝ` with D a set of numbers, each with the systems of its domain
/// and codomain: a number system's, a range's or an interval's, or a set
/// letter's by `sets`.
pub fn function_systems(
    lines: &[&Node],
    sets: &IndexMap<String, System>,
) -> IndexMap<String, Between> {
    let system = |set: &Node| match set_system(set) {
        Some(s) => Some(s),
        None if set.is_name() => sets.get(&*set.text()).copied(),
        None => None,
    };
    let mut out = IndexMap::new();
    for node in lines.iter().flat_map(|l| l.walk()) {
        let [f, from, to] = node.children() else {
            continue;
        };
        if node.notation() != FUNCTION_TYPE || !f.is_name() {
            continue;
        }
        if let (Some(from), Some(to)) = (system(from), system(to)) {
            out.entry(f.text().to_string())
                .or_insert(Between { from, to });
        }
    }
    out
}

/// The systems of a function's domain and codomain (`function_systems`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Between {
    pub from: System,
    pub to: System,
}

/// The number system each set letter of numbers holds, by the first line
/// that says it, in the order the lines are walked: a subset or member of
/// 𝒫 of a set of numbers, or a letter joined by ∪, ∩ or ∖ with one. A
/// letter none of those lines places holds the numbers of a set of numbers
/// a line says is its subset, D of `(a − p, a + p) ∖ {a} ⊆ D`. The domain
/// of a function a line types holds the numbers of the set it maps from,
/// the domain of f of `f : D → ℝ` D's.
pub fn set_letter_systems(lines: &[&Node]) -> IndexMap<String, System> {
    let mut found: IndexMap<String, System> = IndexMap::new();
    // A letter found makes a set of numbers of a line read earlier: until
    // no more are. A subset says less of a letter than the sets it lies
    // in, so it is read only where those place no more.
    loop {
        let before = found.len();
        let domains = function_domains(lines, &found);
        for node in lines.iter().flat_map(|l| l.walk()) {
            let placed = Placed {
                sets: &found,
                domains: &domains,
            };
            let said =
                subset_system(&node, &placed).or_else(|| joined_system(&node, &placed));
            if let Some((letter, system)) = said {
                found.entry(letter).or_insert(system);
            }
        }
        if found.len() > before {
            continue;
        }
        for node in lines.iter().flat_map(|l| l.walk()) {
            let placed = Placed {
                sets: &found,
                domains: &domains,
            };
            if let Some((letter, system)) = superset_system(&node, &placed) {
                found.entry(letter).or_insert(system);
            }
        }
        if found.len() == before {
            return found;
        }
    }
}

/// What the lines have placed so far (`set_letter_systems`): the system of
/// each set letter found, and of each function letter's domain.
struct Placed<'a> {
    sets: &'a IndexMap<String, System>,
    domains: &'a IndexMap<String, System>,
}

/// The system of the domain of each function letter a line types from a
/// set of numbers, f of `f : D → ℝ` (`function_systems`).
fn function_domains(
    lines: &[&Node],
    sets: &IndexMap<String, System>,
) -> IndexMap<String, System> {
    function_systems(lines, sets)
        .into_iter()
        .map(|(f, between)| (f, between.from))
        .collect()
}

/// D and the system of S of `S ⊆ D`, where D is a set letter of numbers
/// not found yet and S holds numbers; None for any other node.
fn superset_system(node: &Node, found: &Placed<'_>) -> Option<(String, System)> {
    if &*node.notation_name() != "subset" {
        return None;
    }
    let [part, d] = node.children() else {
        return None;
    };
    let of_numbers = matches!(d.sort().full(), Some(Whole::Set(m))
        if matches!(**m, Whole::Number));
    if !d.is_name() || !of_numbers || found.sets.contains_key(&*d.text()) {
        return None;
    }
    Some((d.text().to_string(), members_system(part, found)?))
}

/// The number system a set's members are in: a number system's, a range's
/// or an interval's (`set_system`), a set letter's found already, a
/// function's domain by its type, and what a set made from one of those by
/// ∪, ∩, ∖ or {x ∈ A : …} holds. None for any other set.
fn members_system(set: &Node, found: &Placed<'_>) -> Option<System> {
    if set.is_name() {
        return found.sets.get(&*set.text()).copied();
    }
    if let Some(system) = set_system(set) {
        return Some(system);
    }
    match (&*set.notation_name(), set.children()) {
        ("set-operations", [a, b]) => {
            members_system(a, found).or_else(|| members_system(b, found))
        }
        ("set-builder", [_, a, _]) => members_system(a, found),
        ("domain", [f]) if f.is_name() => found.domains.get(&*f.text()).copied(),
        _ => None,
    }
}

/// D and the system of `D ⊆ S`, `D ∈ 𝒫S` or `D ∈ {T ∈ 𝒫S : …}`, the page's
/// `D ∈ {T ⊆ S : …}`, where S holds numbers; None for any other node.
fn subset_system(node: &Node, found: &Placed<'_>) -> Option<(String, System)> {
    let [d, whole] = node.children() else {
        return None;
    };
    let whole = match (&*node.notation_name(), whole.children()) {
        ("subset", _) => whole,
        ("membership", [inner]) if &*whole.notation_name() == "powerset" => inner,
        ("membership", [_, parts, _])
            if &*whole.notation_name() == "set-builder"
                && &*parts.notation_name() == "powerset" =>
        {
            parts.children().first()?
        }
        _ => return None,
    };
    if !d.is_name() {
        return None;
    }
    Some((d.text().to_string(), members_system(whole, found)?))
}

/// A set letter of numbers not found yet that ∪, ∩ or ∖ joins with a set of
/// numbers, c of `{1, …, i} ∖ c`, and that set's system; None for any other
/// node.
fn joined_system(node: &Node, found: &Placed<'_>) -> Option<(String, System)> {
    if &*node.notation_name() != "set-operations" {
        return None;
    }
    let [a, b] = node.children() else {
        return None;
    };
    let open = |n: &Node| n.is_name() && !found.sets.contains_key(&*n.text());
    let (letter, other) = match (open(a), open(b)) {
        (true, false) => (a, b),
        (false, true) => (b, a),
        _ => return None,
    };
    let of_numbers = matches!(letter.sort().full(), Some(Whole::Set(m))
        if matches!(**m, Whole::Number));
    if !of_numbers {
        return None;
    }
    Some((letter.text().to_string(), members_system(other, found)?))
}

/// Whether the set of that name is the one a function maps from, `t : X →
/// Z`, and the lines apply the function only at letters a range binds,
/// t(k) of "for all k ∈ {a, …, b}" or ∏(k ∈ {a, …, b}) t(k): a set of
/// integers.
pub fn domain_at_integers(set: &str, functions: &[Node], said: &[&Node]) -> bool {
    let maps_from: Vec<&str> = functions
        .iter()
        .filter_map(|n| match n.children() {
            [f, from, _] if from.is_name() && *from.text() == *set => {
                Some(f.text().as_str())
            }
            _ => None,
        })
        .collect();
    let mut applied = said
        .iter()
        .flat_map(|n| n.walk())
        .filter(|n| n.notation() == APPLICATION)
        .filter(
            |n| matches!(n.children().first(), Some(f) if maps_from.contains(&&*f.text())),
        )
        .peekable();
    if applied.peek().is_none() {
        return false;
    }
    let range_letters: BTreeSet<String> = said
        .iter()
        .flat_map(|n| n.walk())
        .filter_map(|n| match n.children() {
            [k, range, _] if range.notation() == INTEGER_RANGE => {
                k.is_name().then(|| k.text().to_string())
            }
            _ => None,
        })
        .collect();
    applied.all(|n| {
        matches!(n.children(), [_, x] if x.is_name() && range_letters.contains(&*x.text()))
    })
}
