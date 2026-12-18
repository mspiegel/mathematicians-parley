//! Terms the checker takes as one where the page writes them apart: two
//! sizes of matrices, (n + 1) − 1 and n, and two values of one function at
//! arguments written apart, f(n + 1 − 1) and f(n). Each pair is equal by
//! `algebra`'s polynomial test with no facts
//! (`methods::algebra::equal_by_algebra`), and is noted for the record
//! (`CheckedTheorem::equal_by_algebra`), which each backend proves equal
//! where it needs the two one.

use super::record::EqualByAlgebra;
use crate::formula::node::{walk, Node};
use crate::formula::notation_id::NotationId;
use crate::methods::algebra;
use crate::methods::terms::{term_of_node, Targets};
use crate::notations::{
    APPLICATION, APPLICATION_TO_SEVERAL, MATRIX_ENTRY, VECTOR_ENTRY,
};
use crate::term::FloatLabels;
use indexmap::IndexMap;

/// The notations of a function's value at its arguments, whose values at
/// arguments equal by algebra are one atom (`values_as_one`).
const VALUES: [NotationId; 4] = [
    APPLICATION,
    APPLICATION_TO_SEVERAL,
    MATRIX_ENTRY,
    VECTOR_ENTRY,
];

/// Whether two terms are one by algebra with no facts: spelt alike, or
/// equal by `algebra`'s polynomial test, numeral denominators included.
pub fn equal(a: &Node, b: &Node, targets: &Targets) -> bool {
    if a.spelt_alike(b) {
        return true;
    }
    let labels = FloatLabels::new(IndexMap::new());
    let (one, other) = (term_of_node(a, targets), term_of_node(b, targets));
    algebra::equal_by_algebra(&one, &other, &[], &labels)
}

/// `met` with the pair `one` and `other` noted, where they are written
/// apart and not noted already either way round.
pub fn note(met: &mut Vec<EqualByAlgebra>, one: &Node, other: &Node) {
    if one.spelt_alike(other) || met.iter().any(|m| m.pairs(one, other)) {
        return;
    }
    met.push(EqualByAlgebra {
        one: one.clone(),
        other: other.clone(),
    });
}

/// Terms read with each function value written as the simplest value of
/// its function the terms write at arguments equal by algebra
/// (`values_as_one`), and the values made one.
pub struct ValuesAsOne {
    /// The terms, in the order given.
    pub nodes: Vec<Node>,
    /// The values found one, the kept value first; their arguments are
    /// pairwise spelt alike or equal by algebra (`equal`).
    pub met: Vec<EqualByAlgebra>,
}

impl ValuesAsOne {
    /// `node` with each value it writes read as `values_as_one` reads it.
    pub fn read(&self, node: &Node) -> Node {
        read_as_one(node, &self.met)
    }
}

/// `nodes` with each value of a function (`VALUES`) written as the
/// simplest value the nodes write of that function at arguments equal by
/// algebra, the one of fewest parts and the first of two as small:
/// f(n + 1 − 1) as f(n). A value inside another's argument is a value of
/// its own, so g(f(n + 1 − 1)) is g(f(n)) once f(n + 1 − 1) is read so.
pub fn values_as_one(nodes: &[Node], targets: &Targets) -> ValuesAsOne {
    let mut groups: Vec<Vec<Node>> = Vec::new();
    for value in walk(nodes)
        .into_iter()
        .filter(|n| VALUES.contains(&n.notation()))
    {
        if groups.iter().flatten().any(|v| v.spelt_alike(&value)) {
            continue;
        }
        match groups
            .iter_mut()
            .find(|g| same_value(&g[0], &value, targets))
        {
            Some(group) => group.push(value),
            None => groups.push(vec![value]),
        }
    }
    let mut met = Vec::new();
    for group in groups.iter().filter(|g| g.len() > 1) {
        let one = group
            .iter()
            .min_by_key(|v| v.walk().len())
            .expect("a group holds a value");
        for value in group.iter().filter(|v| !v.spelt_alike(one)) {
            note(&mut met, one, value);
        }
    }
    let nodes = nodes.iter().map(|n| read_as_one(n, &met)).collect();
    ValuesAsOne { nodes, met }
}

/// `node` with each value of `pairs` written as its `other` written as its
/// `one`, as a step the record took them as one at was decided.
pub fn read_as_one(node: &Node, pairs: &[EqualByAlgebra]) -> Node {
    pairs
        .iter()
        .fold(node.clone(), |n, p| replaced(&n, &p.other, &p.one))
}

/// Whether two values are of one function at arguments equal by algebra:
/// one notation, and each part of one equal to the other's.
fn same_value(a: &Node, b: &Node, targets: &Targets) -> bool {
    a.notation() == b.notation()
        && a.children().len() == b.children().len()
        && a.children()
            .iter()
            .zip(b.children())
            .all(|(x, y)| equal(x, y, targets))
}

/// `node` with each part spelt as `from` written as `to`.
fn replaced(node: &Node, from: &Node, to: &Node) -> Node {
    if node.spelt_alike(from) {
        return to.clone();
    }
    if node.children().is_empty() {
        return node.clone();
    }
    let kids = node
        .children()
        .iter()
        .map(|c| replaced(c, from, to))
        .collect();
    node.with_children(kids)
}
