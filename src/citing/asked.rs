//! What an item a citation names asks for there.

use std::collections::BTreeSet;

use indexmap::IndexMap;

use crate::formula::symbol::Symbol;
use crate::formula::Node;
use crate::matching::{
    fresh_letters, fresh_letters_given, groups_put, letter_sort, renamed_letter,
    substitute_apart, Binding, Context,
};
use crate::notations::PROPERTY_OF;
use crate::outcome::{Built, Declined, Route};

use super::conclude::{taken, Taken};
use super::library::Library;
use super::parts::Parts;

/// What an item asks of one citation: the group the citation takes and the
/// binding it takes it under, and the item's hypotheses said at the citation.
pub struct Asked {
    pub taken: Taken,
    /// Each hypothesis of the group taken, and what each function-type `let`
    /// line of the item says (`Library::function_types`), with the item's
    /// letters replaced by what they stand for. One with a letter the
    /// citation leaves unfixed is left out: `let t : {a, …, b} → ℝ`, where t
    /// stands for a summand, asks nothing a line could write.
    pub hypotheses: Vec<Node>,
}

/// What the item of that full name asks of a citation with these parts;
/// declined where no group of the item concludes what the citation claims.
pub fn asked(name: &str, parts: &Parts, library: &Library) -> Route<Asked> {
    let Some(groups) = library.groups(name) else {
        return Route::no("no item has that name");
    };
    let cite = parts.cite(library);
    let taken = match taken(&groups, &parts.claims, &parts.facts, &parts.seed, &cite) {
        Built(t) => t,
        Declined(d) => return Declined(d),
    };
    let hypotheses = asks_of(name, taken.group, &taken.binding, library);
    Built(Asked { taken, hypotheses })
}

/// What the item of that full name asks of a citation taking its group
/// `group` under `binding` (`Asked::hypotheses`). Empty where no item has
/// the name or the group is not one of its.
pub fn asks_of(
    name: &str,
    group: usize,
    binding: &Binding,
    library: &Library,
) -> Vec<Node> {
    let Some(groups) = library.groups(name) else {
        return Vec::new();
    };
    let Some(taken) = groups.get(group) else {
        return Vec::new();
    };
    let wants = taken.asked().cloned();
    let typed = library.function_types(name);
    let mut hypotheses = Vec::new();
    for asks in wants.chain(typed) {
        let unfixed = asks.names().iter().any(|n| {
            let fixed = binding
                .get(n.as_str())
                .is_some_and(|b| b.notation() != PROPERTY_OF);
            !fixed && !library.env.g.functions.contains_key(n)
        });
        if !unfixed {
            hypotheses.push(filled(&asks, binding, &library.ctx));
        }
    }
    hypotheses
}

/// `node` with each name `bound` fixes replaced by what it stands for, and a
/// letter bound to a rule applied where the node applies it. Where a group is
/// put for a group its elements are the other's (`matching::groups_put`).
pub fn filled(node: &Node, bound: &Binding, ctx: &Context) -> Node {
    put_in(&node.with_groups(&groups_put(bound)), bound, ctx)
}

/// `given`, what a rule is applied at, of the sort its body `body` has the
/// rule's `letter` in where its own is not known. The t of {t ∈ X : P(t)} is
/// an element of any set X, and only the rule put for P, x ↦ x⁻¹ ∈ N, says
/// that it is an element of a group, and of which.
fn sorted_as(given: Node, body: &Node, letter: Symbol) -> Node {
    if !given.is_name() || !given.sort().is_unknown() {
        return given;
    }
    Node::name(letter_sort(body, letter), &given.text())
}

/// `filled`, with the elements' groups as the tree has them.
fn put_in(node: &Node, bound: &Binding, ctx: &Context) -> Node {
    if node.is_name() {
        return match bound.get(&node.text()) {
            Some(stands) if stands.notation() != PROPERTY_OF => stands.clone(),
            _ => node.clone(),
        };
    }
    if ctx.props.contains_key(&node.notation())
        && node.children().len() == 2
        && node.children()[0].is_name()
    {
        if let Some(rule) = bound.get(&node.children()[0].text()) {
            if rule.notation() == PROPERTY_OF {
                let mut at = Binding::new();
                let body = &rule.children()[0];
                let given = put_in(&node.children()[1], bound, ctx);
                at.insert(rule.text(), sorted_as(given, body, rule.text()));
                return substitute_apart(body, &at, ctx);
            }
        }
    }
    if node.children().is_empty() {
        return node.clone();
    }
    // Under a binder its own letters are its own, and a value that mentions
    // one is kept apart from it, as `substitute_apart` keeps it: prime-factor's
    // `there is p ∈ ℕ with … p divides m` at m := p! + 1 binds another letter,
    // and never the p of p!.
    let binds = ctx.held_body(node.notation());
    let (held, body) = (binds.held_of(node), binds.body_of(node));
    if !held.is_empty() && held.iter().all(|&at| node.children()[at].is_name()) {
        let own: BTreeSet<Symbol> =
            held.iter().map(|&at| node.children()[at].text()).collect();
        let mut inner: Binding = bound
            .iter()
            .filter(|(k, _)| !own.contains(*k))
            .map(|(k, v)| (*k, v.clone()))
            .collect();
        let mut used = node.names();
        for v in bound.values() {
            used.extend(v.names());
        }
        let mut spelt: IndexMap<usize, Node> = IndexMap::new();
        for &at in &held {
            let var = &node.children()[at];
            if bound.iter().any(|(k, v)| {
                !own.contains(k) && v.names().contains(var.text().as_str())
            }) {
                let letter = fresh_letters()
                    .into_iter()
                    .find(|c| !used.contains(c))
                    .unwrap_or_default();
                let fresh = renamed_letter(var, &letter);
                used.insert(letter);
                spelt.insert(at, fresh.clone());
                inner.insert(var.text(), fresh);
            }
        }
        let groups = groups_put(&fresh_letters_given(node, &spelt));
        let children = node
            .children()
            .iter()
            .enumerate()
            .map(|(i, c)| {
                if held.contains(&i) {
                    spelt.get(&i).unwrap_or(c).with_groups(&groups)
                } else if body.contains(&i) {
                    put_in(&c.with_groups(&groups), &inner, ctx)
                } else {
                    put_in(c, bound, ctx)
                }
            })
            .collect();
        return node.with_children(children);
    }
    node.with_children(
        node.children()
            .iter()
            .map(|c| put_in(c, bound, ctx))
            .collect(),
    )
}
