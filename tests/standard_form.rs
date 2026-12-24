//! A tree's standard spelling is worked out once and kept on it, with each
//! rewrite that put it there in the order it was made (`matching::
//! standardized`).

use std::fs;
use std::path::Path;
use std::sync::Arc;

use indexmap::IndexMap;
use parley::corpus::{corpus, parse_database, Record};
use parley::formula::{page, Grammar, Node, Sort, Sorts};
use parley::matching::{
    alike_how, standard, standardized, Context, Rewrite, Rewritten, Tree,
};
use parley::source::Disk;

fn records() -> Vec<Record> {
    let file = "corpus/db/notation.records";
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let text = fs::read_to_string(root.join(file)).expect("the records read");
    parse_database(file, &text).expect("the records parse")
}

/// The formula, with x a number.
fn read(text: &'static str, g: &Grammar) -> Node {
    let mut sorts = Sorts::new();
    sorts.insert("x".into(), Sort::of("number"));
    page::template(text, g, &sorts).expect("the formula reads")
}

/// Each note's kind and place.
fn kinds(notes: &[Rewritten]) -> Vec<(&'static str, Vec<usize>)> {
    notes
        .iter()
        .map(|n| {
            let kind = match n.rewrite {
                Rewrite::Turned { .. } => "turned",
                Rewrite::Filled { .. } => "filled",
                Rewrite::MapApplied => "map applied",
                Rewrite::MapOfValues => "map of values",
                Rewrite::Dropped(_) => "dropped",
                Rewrite::OtherForm(_) => "other form",
                Rewrite::ReadOut(_) => "read out",
            };
            (kind, n.at.clone())
        })
        .collect()
}

#[test]
fn a_turned_spelling_is_noted_at_the_top() {
    let records = records();
    let g = Grammar::load(&records).expect("the grammar loads");
    let ctx = Context::new(&g, &records);
    let made = standardized(&read("x > 0", &g), &ctx).expect("x > 0 is turned");
    assert!(made.node.spelt_alike(&read("0 < x", &g)));
    assert_eq!(kinds(&made.notes), vec![("turned", vec![])]);
}

#[test]
fn rewrites_inside_are_noted_first_at_their_place_then() {
    let records = records();
    let g = Grammar::load(&records).expect("the grammar loads");
    let ctx = Context::new(&g, &records);
    let made = standardized(&read("if x > 0 then y > 0", &g), &ctx)
        .expect("if x > 0 then y > 0 is respelt");
    assert!(made.node.spelt_alike(&read("0 < x → 0 < y", &g)));
    // Each > is turned at its place in the conditional before the
    // conditional is respelt as →.
    assert_eq!(
        kinds(&made.notes),
        vec![("turned", vec![0]), ("turned", vec![1]), ("turned", vec![])]
    );
}

#[test]
fn each_identity_element_is_dropped_from_the_inside_out() {
    let records = records();
    let g = Grammar::load(&records).expect("the grammar loads");
    let ctx = Context::new(&g, &records);
    let made = standardized(&read("x + 0 + 0", &g), &ctx).expect("x + 0 + 0 is x");
    assert!(made.node.spelt_alike(&read("x", &g)));
    assert_eq!(
        kinds(&made.notes),
        vec![("dropped", vec![0]), ("dropped", vec![])]
    );
    // The element itself written with one: 0 + 1 is 1, then x^1 is x.
    let made = standardized(&read("x^(0 + 1)", &g), &ctx).expect("x^(0 + 1) is x");
    assert!(made.node.spelt_alike(&read("x", &g)));
    assert_eq!(
        kinds(&made.notes),
        vec![("dropped", vec![1]), ("dropped", vec![])]
    );
}

#[test]
fn an_element_is_dropped_before_the_relation_holding_it_is_turned() {
    let records = records();
    let g = Grammar::load(&records).expect("the grammar loads");
    let ctx = Context::new(&g, &records);
    let written = read("x + 0 > 0", &g);
    let made = standardized(&written, &ctx).expect("x + 0 > 0 is 0 < x");
    assert!(made.node.spelt_alike(&read("0 < x", &g)));
    assert_eq!(
        kinds(&made.notes),
        vec![("dropped", vec![0]), ("turned", vec![])]
    );
    // The standard spelling alone keeps the element.
    assert!(standard(&written, &ctx).spelt_alike(&read("0 < x + 0", &g)));
}

#[test]
fn a_meeting_records_each_tree_s_rewrites_and_they_replay_to_the_tree_met() {
    let records = records();
    let g = Grammar::load(&records).expect("the grammar loads");
    let ctx = Context::new(&g, &records);
    let none = IndexMap::new();
    let (first, second) = (read("x + 0 > 0", &g), read("0 < x", &g));
    let met = alike_how(&first, &second, &ctx, &none, &none).expect("the two meet");
    // The head is only spelt otherwise, so it is turned first and the two
    // then meet part by part: the 0 is dropped where the turn put it.
    assert_eq!(
        kinds(&met.first),
        vec![("turned", vec![]), ("dropped", vec![1])]
    );
    assert!(met.second.is_empty());
    let replayed = met
        .with_changes(&first, Tree::First, &ctx)
        .expect("each change applies where it stands");
    assert!(replayed.spelt_alike(&second));
}

#[test]
fn two_trees_holding_one_element_alike_meet_part_by_part() {
    let records = records();
    let g = Grammar::load(&records).expect("the grammar loads");
    let ctx = Context::new(&g, &records);
    let none = IndexMap::new();
    // Both drop the 0 of x + 0: nothing is recorded of it, and the sides
    // that differ meet as they would alone.
    let met = alike_how(
        &read("x + 0 = 0 + 1", &g),
        &read("x + 0 = 1", &g),
        &ctx,
        &none,
        &none,
    )
    .expect("the two meet");
    assert!(met.first.iter().all(|c| c.at != vec![0]));
    assert_eq!(kinds(&met.first), vec![("dropped", vec![1])]);
    assert!(met.second.is_empty());
}

/// The formula, with X and A sets and P, Q and R points.
fn read_sets_and_points(text: &'static str, g: &Grammar) -> Node {
    let mut sorts = Sorts::new();
    for set in ["X", "A"] {
        sorts.insert(set.into(), Sort::of("set"));
    }
    for point in ["P", "Q", "R"] {
        sorts.insert(point.into(), Sort::of("point"));
    }
    page::template(text, g, &sorts).expect("the formula reads")
}

#[test]
fn a_part_of_a_set_is_read_as_a_member_of_its_power_set() {
    let records = records();
    let g = Grammar::load(&records).expect("the grammar loads");
    let ctx = Context::new(&g, &records);
    let part = read_sets_and_points("X ⊆ A", &g);
    let member = read_sets_and_points("X ∈ 𝒫A", &g);
    let made = standardized(&part, &ctx).expect("X ⊆ A is read in its other form");
    assert!(made.node.spelt_alike(&member));
    assert_eq!(kinds(&made.notes), vec![("other form", vec![])]);
    // The standard spelling is the membership.
    assert!(standard(&part, &ctx).spelt_alike(&member));
    let none = IndexMap::new();
    let met = alike_how(&part, &member, &ctx, &none, &none).expect("the two meet");
    assert_eq!(kinds(&met.first), vec![("other form", vec![])]);
    assert!(met.second.is_empty());
    let replayed = met
        .with_changes(&part, Tree::First, &ctx)
        .expect("the form's change applies at the top");
    assert!(replayed.spelt_alike(&member));
}

#[test]
fn a_point_on_a_line_is_read_as_a_member_of_it() {
    // "P is on line QR" is the notation `define on-line` makes, so the
    // records are the whole corpus's, the defines' included.
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let records = corpus(&Disk::new(root)).expect("the corpus reads").records;
    let g = Grammar::load(&records).expect("the grammar loads");
    let ctx = Context::new(&g, &records);
    let none = IndexMap::new();
    let member = read_sets_and_points("P ∈ line QR", &g);
    let on = read_sets_and_points("P is on line QR", &g);
    let met = alike_how(&member, &on, &ctx, &none, &none).expect("the two meet");
    assert!(met.first.is_empty());
    assert_eq!(kinds(&met.second), vec![("other form", vec![])]);
    assert!(
        standardized(&member, &ctx).is_none(),
        "the membership is the standard form"
    );
    // Denied, "is not on line" is spelt ¬(P is on line QR), and read so
    // under the negation.
    let off = alike_how(
        &read_sets_and_points("P ∉ line QR", &g),
        &read_sets_and_points("P is not on line QR", &g),
        &ctx,
        &none,
        &none,
    )
    .expect("the two meet");
    assert!(off
        .second
        .iter()
        .any(|c| c.at == vec![0] && matches!(c.rewrite, Rewrite::OtherForm(_))));
}

#[test]
fn a_standard_tree_has_nothing_to_note() {
    let records = records();
    let g = Grammar::load(&records).expect("the grammar loads");
    let ctx = Context::new(&g, &records);
    assert!(standardized(&read("0 < x", &g), &ctx).is_none());
}

#[test]
fn the_standard_spelling_is_kept_on_the_node_and_on_what_it_made() {
    let records = records();
    let g = Grammar::load(&records).expect("the grammar loads");
    let ctx = Context::new(&g, &records);
    let node = read("x > 0", &g);
    let first = standardized(&node, &ctx).expect("x > 0 is turned");
    let again = standardized(&node, &ctx).expect("x > 0 is turned");
    assert!(Arc::ptr_eq(&first, &again), "worked out once");
    assert!(
        standardized(&first.node, &ctx).is_none(),
        "the tree it is put in is its own standard"
    );
}

#[test]
fn a_tree_a_tool_builds_is_put_in_its_standard_spelling_as_a_read_one_is() {
    let records = records();
    let g = Grammar::load(&records).expect("the grammar loads");
    let ctx = Context::new(&g, &records);
    let read_one = read("x > 0", &g);
    let built = Node::of(
        read_one.spelling(),
        read_one.sort().clone(),
        read_one.children().to_vec(),
    );
    let made = standardized(&built, &ctx).expect("the built x > 0 is turned");
    assert!(made.node.spelt_alike(&read("0 < x", &g)));
}

#[test]
fn a_context_read_from_other_records_does_not_take_the_kept_spelling() {
    let records = records();
    let g = Grammar::load(&records).expect("the grammar loads");
    let ctx = Context::new(&g, &records);
    // The same records less one that nothing here reads: another context.
    let fewer: Vec<Record> = records
        .iter()
        .filter(|r| r.name != "imaginary-unit")
        .cloned()
        .collect();
    let other = Context::new(&g, &fewer);
    assert_ne!(ctx.id, other.id);
    let node = read("x > 0", &g);
    let first = standardized(&node, &ctx).expect("x > 0 is turned");
    let theirs = standardized(&node, &other).expect("x > 0 is turned there too");
    assert!(
        !Arc::ptr_eq(&first, &theirs),
        "worked out for its own records"
    );
    let kept = node.standard_cache().get().expect("kept for the first");
    assert_eq!(kept.context, ctx.id, "the first context's is the one kept");
}
