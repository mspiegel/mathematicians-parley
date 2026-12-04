//! What the checker records of what the lines in scope say of terms and
//! letters (`docs/CHECKER.md`, `bounds`, `statement_bounds`, `finite_at`,
//! `element_systems`, `function_systems`), as the Lean writer reads it.

use std::path::Path;

use parley::checker::record::CheckedTheorem;
use parley::checker::{checked_where, CheckedCorpus};
use parley::citing::bounds::SaidBounds;
use parley::citing::finite;
use parley::source::{Disk, Overlay};

const PRODUCT_CONSTANT: &str = "stdlib/sums/product-constant";
const BOUND_BY_ALGEBRA: &str =
    "tests/elaborator/reading-memberships/a-membership-bound-read-by-algebra";
const CONGRUENCE_CHAIN: &str = "tests/elaborator/a-congruence-chain-opening-with-an-equation/a-congruence-chain-opening-with-an-equation";
const BOTH_EVEN: &str =
    "proofs/hammack/both-even-from-product-and-sum/both-even-from-product-and-sum";
const REMAINDER_NONNEGATIVE: &str =
    "proofs/setmm/remainder-bounds/remainder-nonnegative";
const RATIONAL_TIMES_IRRATIONAL: &str =
    "proofs/hammack/rational-times-irrational/rational-times-irrational";
const DEFINE_IN_INEQUALITIES: &str =
    "tests/elaborator/reading-defines/a-define-read-in-an-inequalities-step";
const CUBIC: &str = "proofs/wiedijk/cubic/cubic";
const SQUARE_BELOW_ROOT: &str = "proofs/hammack/positive-number-with-square-below-root/positive-number-with-square-below-root";
const PATH_TWO_ODD_ENDS: &str = "tests/notations/graphs/a-path-has-two-odd-ends";
const ODD_FROM_SQUARE: &str = "proofs/hammack/odd-from-square/odd-from-square";
const IDENTITY_PLUS_TWO: &str =
    "proofs/hammack/identity-plus-two-limit/identity-plus-two-limit";

/// The checker's records of these theorems, as the build reads them.
fn read(names: &[&str]) -> CheckedCorpus {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    match checked_where(&Disk::new(root.to_path_buf()), |n| names.contains(&n)) {
        Ok(read) => read,
        Err(said) => panic!("the corpus does not check:\n{}", said.complained),
    }
}

/// The index of the step numbered `number` in the theorem `name`.
fn step_index(read: &CheckedCorpus, name: &str, number: &str) -> usize {
    let thm = read
        .corpus
        .theorems
        .iter()
        .find(|t| t.qualified() == name)
        .expect("the theorem is read");
    thm.steps
        .iter()
        .position(|s| s.number.to_string() == number)
        .expect("the step is there")
}

/// Each term the bounds say is at least a number, as printed, with it.
fn bounded(read: &CheckedCorpus, said: &SaidBounds) -> Vec<(String, i64)> {
    said.terms
        .iter()
        .map(|b| (read.grammar.print(&b.term), b.least))
        .collect()
}

#[test]
fn a_hypothesis_bounds_its_letter_below() {
    let read = read(&[BOUND_BY_ALGEBRA]);
    let record: &CheckedTheorem = &read.theorems[BOUND_BY_ALGEBRA];
    // H2 says x ∈ ℕ: x is at least 1.
    let said = bounded(&read, &record.statement_bounds);
    assert!(said.contains(&("x".to_string(), 1)), "{said:?}");
    // And so at step 1, whose scope holds H2.
    let at = bounded(&read, &record.bounds[0]);
    assert!(at.contains(&("x".to_string(), 1)), "{at:?}");
}

#[test]
fn a_part_of_a_finite_set_is_finite_in_the_steps_it_is_in_scope() {
    let read = read(&[PRODUCT_CONSTANT]);
    let record = &read.theorems[PRODUCT_CONSTANT];
    // Inside the induction's step part, `let Y ⊆ X` with X finite (H2):
    // Y is finite at 2.5.
    let i = step_index(&read, PRODUCT_CONSTANT, "2.5");
    let y = finite::name_key("Y");
    assert!(
        record.finite_at[i].contains_key(&y),
        "{:?}",
        record.finite_at[i]
    );
    // At step 2, which owns the induction, no line in scope lets Y.
    let owner = step_index(&read, PRODUCT_CONSTANT, "2");
    assert!(
        !record.finite_at[owner].contains_key(&y),
        "{:?}",
        record.finite_at[owner]
    );
}

#[test]
fn a_letter_in_a_set_of_numbers_takes_the_widest_system() {
    let read = read(&[RATIONAL_TIMES_IRRATIONAL]);
    let record = &read.theorems[RATIONAL_TIMES_IRRATIONAL];
    // a is let in ℝ and assumed in ℚ: ℝ is the wider.
    assert_eq!(record.element_systems.get("a").map(|s| s.sign()), Some("ℝ"));
}

#[test]
fn an_items_hypotheses_make_its_sets_finite_and_bound_its_terms() {
    let read = read(&[]);
    // finite-part asks X is finite.
    let facts = &read.library.item_facts["stdlib/counting/finite-part"];
    assert!(
        facts
            .iter()
            .any(|g| g.finite.sets.contains_key(&finite::name_key("X"))),
        "{:?}",
        facts.iter().map(|g| &g.finite.sets).collect::<Vec<_>>()
    );
    // real-power-positive asks its base above 0.
    let facts = &read.library.item_facts["stdlib/numbers/real-power-positive"];
    assert!(
        facts.iter().any(|g| !g.bounds.terms.is_empty()),
        "{facts:?}"
    );
}

#[test]
fn a_later_part_of_an_and_knows_what_the_earlier_bounds() {
    let read = read(&[SQUARE_BELOW_ROOT]);
    let record = &read.theorems[SQUARE_BELOW_ROOT];
    // The conclusion's "x > 0 and x² < √x": x ≥ 0 for the √x.
    let x_bounded = record
        .statement_part_bounds
        .before
        .iter()
        .any(|(before, said)| {
            before.len() == 1
                && before[0].0.shape() == "order:>(name:x, numeral:0)"
                && said
                    .terms
                    .iter()
                    .any(|b| b.term.shape() == "name:x" && b.least == 0)
        });
    assert!(x_bounded, "{:?}", record.statement_part_bounds);
}

#[test]
fn a_citation_records_what_the_item_gives_at_its_values_whole() {
    let read = read(&[IDENTITY_PLUS_TWO]);
    let i = step_index(&read, IDENTITY_PLUS_TWO, "1.1.2");
    let cited = read.theorems[IDENTITY_PLUS_TWO].cited[i]
        .as_ref()
        .expect("the step cites abs-difference-lt");
    // c := 0, δ := ε, read forwards: both parts, though each part of the
    // claim met one of them.
    let given: Vec<String> = cited
        .given
        .iter()
        .flatten()
        .map(|g| read.grammar.print(g))
        .collect();
    assert!(
        given.iter().any(|g| g == "0 − ε < x and x < 0 + ε"),
        "{given:?}"
    );
}

#[test]
fn an_obtained_part_has_its_place_in_the_claim_and_in_the_there_is() {
    let read = read(&[ODD_FROM_SQUARE]);
    let record = &read.theorems[ODD_FROM_SQUARE];
    let i = step_index(&read, ODD_FROM_SQUARE, "2.1");
    let line = read
        .corpus
        .theorems
        .iter()
        .find(|t| t.qualified() == ODD_FROM_SQUARE)
        .expect("the theorem is read")
        .steps[i]
        .just
        .line;
    // "there is m ∈ ℤ with … = a", its body after one "there is", the
    // claim's "a = 2k" a sentence of its own.
    let existence = record
        .obtained_existence
        .get(&line)
        .expect("the obtain records what it obtains from");
    assert!(read.grammar.print(existence).starts_with("there is"));
    let parts = &record.obtained_parts[&line];
    assert!(!parts.is_empty());
    for part in parts {
        assert_eq!(part.part_at.as_deref(), Some(&[][..]), "{part:?}");
        assert_eq!(part.owed_at.as_deref().and_then(|a| a.first()), Some(&2));
    }
}

#[test]
fn a_part_of_a_join_vouches_for_the_set_it_counts() {
    let read = read(&[PATH_TWO_ODD_ENDS]);
    let record = &read.theorems[PATH_TWO_ODD_ENDS];
    let vouched = record
        .joined_finite
        .values()
        .flatten()
        .any(|sets| !sets.is_empty());
    assert!(vouched, "{:?}", record.joined_finite);
}

#[test]
fn a_function_typed_between_number_systems_records_both() {
    let read = read(&[CONGRUENCE_CHAIN]);
    let record = &read.theorems[CONGRUENCE_CHAIN];
    // H4 says f : ℤ → ℝ.
    let between = record.function_systems.get("f").expect("f is typed");
    assert_eq!((between.from.sign(), between.to.sign()), ("ℤ", "ℝ"));
}

/// Where the record places `letter` at the step numbered `number`: the
/// line's reference and the sentence of it (`CheckedTheorem::introduced_at`).
fn placed_at(
    read: &CheckedCorpus,
    name: &str,
    number: &str,
    letter: &str,
) -> (String, Option<usize>) {
    let i = step_index(read, name, number);
    let at = read.theorems[name].introduced_at[i]
        .get(letter)
        .unwrap_or_else(|| panic!("{letter} has no place at step {number}"));
    (at.line.clone(), at.sentence)
}

#[test]
fn a_header_let_places_its_letter_at_its_label() {
    let read = read(&[BOTH_EVEN]);
    // H1 says a ∈ ℤ and H2 says b ∈ ℤ, each a sentence of its own.
    assert_eq!(
        placed_at(&read, BOTH_EVEN, "1", "a"),
        ("H1".to_string(), Some(0))
    );
    assert_eq!(
        placed_at(&read, BOTH_EVEN, "1", "b"),
        ("H2".to_string(), Some(0))
    );
}

#[test]
fn an_obtain_places_its_letter_at_its_step_from_the_steps_below_it() {
    let read = read(&[BOTH_EVEN]);
    // Step 2 says m ∈ ℤ in its first sentence; m is in scope from step 3.
    assert_eq!(
        placed_at(&read, BOTH_EVEN, "3", "m"),
        ("2".to_string(), Some(0))
    );
    let at_two = step_index(&read, BOTH_EVEN, "2");
    assert!(
        !read.theorems[BOTH_EVEN].introduced_at[at_two].contains_key("m"),
        "the obtain does not introduce m at its own step"
    );
}

#[test]
fn a_letter_obtained_in_each_case_is_placed_at_that_cases_obtain() {
    let read = read(&[BOTH_EVEN]);
    // Each case obtains its own j: at 3.1 in the first, at 3.5 in the second.
    assert_eq!(
        placed_at(&read, BOTH_EVEN, "3.2", "j"),
        ("3.1".to_string(), Some(0))
    );
    assert_eq!(
        placed_at(&read, BOTH_EVEN, "3.6", "j"),
        ("3.5".to_string(), Some(0))
    );
}

#[test]
fn a_kinds_define_places_its_name_at_the_defines_label() {
    let read = read(&[REMAINDER_NONNEGATIVE]);
    // D1, `let q = ⌊A/B⌋, an integer`, puts q in ℤ from the step after it.
    assert_eq!(
        placed_at(&read, REMAINDER_NONNEGATIVE, "2", "q"),
        ("D1".to_string(), Some(0))
    );
    let record = &read.theorems[REMAINDER_NONNEGATIVE];
    let at_two = step_index(&read, REMAINDER_NONNEGATIVE, "2");
    assert_eq!(
        record.introduced[at_two].get("q").map(|s| s.sign()),
        Some("ℤ"),
        "the place is of the system `introduced` gives"
    );
}

/// The defined names the checker read the reason of step `number` of the
/// theorem `name` with written out (`CheckedTheorem::defines_read`); None
/// where the record has no entry.
fn defines_read_at(
    read: &CheckedCorpus,
    name: &str,
    number: &str,
) -> Option<Vec<String>> {
    let thm = read
        .corpus
        .theorems
        .iter()
        .find(|t| t.qualified() == name)
        .expect("the theorem is read");
    let line = thm.steps[step_index(read, name, number)].just.line;
    read.theorems[name].defines_read.get(&line).cloned()
}

#[test]
fn a_step_citing_a_define_reads_its_name_written_out() {
    let read = read(&[DEFINE_IN_INEQUALITIES]);
    // Step 2, `a + 1 > −1` by inequalities from D1 (`let e = a + 1`) and
    // line 1, `e > 0`: e is read as a + 1.
    assert_eq!(
        defines_read_at(&read, DEFINE_IN_INEQUALITIES, "2"),
        Some(vec!["e".to_string()])
    );
}

#[test]
fn the_defines_a_step_reads_are_in_the_order_they_are_written() {
    let read = read(&[CUBIC]);
    // Step 13.3.5.1 cites D1 (ω₁), D3 (y) and D5 (v = y + ω₁·T + …), which
    // names both of the others: writing v out first, then y and ω₁, leaves
    // none.
    assert_eq!(
        defines_read_at(&read, CUBIC, "13.3.5.1"),
        Some(vec!["ω₁".to_string(), "y".to_string(), "v".to_string()])
    );
}

/// What the checker records the hypotheses of a theorem say of a root's
/// number, the theorem's header being `lines`.
fn roots_of(lines: &str) -> Vec<String> {
    const PAGE: &str = "tests/elaborator/a-root.proof";
    const NAME: &str = "tests/elaborator/a-root/a-root";
    let disk = Disk::new(Path::new(env!("CARGO_MANIFEST_DIR")).to_path_buf());
    let mut tree = Overlay::new(&disk);
    let page = format!(
        "theorem a-root\n  let A ∈ ℝ    (H1)\n  let B ∈ ℝ    (H2)\n{lines}  then B = B\n\n1.  B = B\n    algebra\n"
    );
    tree.write(PAGE, page.into_bytes());
    let read = match checked_where(&tree, |n| n == NAME) {
        Ok(read) => read,
        Err(said) => panic!("the page does not read:\n{}", said.complained),
    };
    read.theorems[NAME]
        .statement_roots
        .iter()
        .map(|n| read.grammar.print(n))
        .collect()
}

#[test]
fn an_order_of_a_root_says_its_number_is_at_least_zero() {
    assert_eq!(roots_of("  assume √A ≥ 0    (H3)\n"), ["A ≥ 0"]);
    assert_eq!(roots_of("  assume B < √A    (H3)\n"), ["A ≥ 0"]);
    // As a part of an "and", and once however often it is said.
    let both = "  assume A = B and √A ≥ 0    (H3)\n  assume √A < 2    (H4)\n";
    assert_eq!(roots_of(both), ["A ≥ 0"]);
}

#[test]
fn an_order_of_a_root_that_is_only_mentioned_says_nothing() {
    let none: [String; 0] = [];
    for line in [
        "A < B ↔ √A < √B",
        "if √A ≥ 0 then A = B",
        "not (√A ≥ 0)",
        "A = B or √A ≥ 0",
        // Real, and of no order: the root is written as it is.
        "√A ∈ ℝ",
        // A longer term may be real of a root that is not.
        "√A + B ≥ 0",
    ] {
        assert_eq!(
            roots_of(&format!("  assume {line}    (H3)\n")),
            none,
            "{line}"
        );
    }
    // A number a line bounds needs no root to say it.
    let bounded = "  assume A ≥ 0    (H3)\n  assume √A < 2    (H4)\n";
    assert_eq!(roots_of(bounded), none);
}

#[test]
fn a_step_citing_no_define_has_no_entry() {
    let read = read(&[CUBIC]);
    // Step 4, `(i·√3)² = −3` by algebra from lines 1, 2 and 3.
    assert_eq!(defines_read_at(&read, CUBIC, "4"), None);
}
