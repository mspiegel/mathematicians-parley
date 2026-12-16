//! An identity element goes without saying, wherever it stands
//! (`SYNTAX.md`): two formulas the same once their identity elements are
//! dropped are one formula wherever the tools compare two. Each case is a
//! proof file of two theorems held in memory over the repository: the
//! proof as the rule has it, with an identity element written, and its
//! control, the same proof without it. The control checks, so a refusal of
//! the first is a refusal of the identity element alone.

use std::path::PathBuf;
use std::sync::Arc;

use parley::checker::record::{CheckedTheorem, DroppedIn};
use parley::checker::{self, checked_where, Outcome};
use parley::formula::{Grammar, Node};
use parley::source::{Disk, Overlay, Source};

/// Where each case's file is put: a directory not on disk.
const DIRECTORY: &str = "tests/identity-elements";

/// The theorem each case's file holds with the identity element written.
const DROPPED: &str = "dropped";

/// The theorem each case's file holds without it.
const CONTROL: &str = "control";

/// What the checker says of the theorem `theorem` of the file `file`
/// holding `text`, the rest of the corpus as it is on disk.
fn checked(file: &str, text: &str, theorem: &str) -> Outcome {
    let disk = Disk::new(PathBuf::from(env!("CARGO_MANIFEST_DIR")));
    let mut tree = Overlay::new(&disk);
    tree.write(
        &format!("{DIRECTORY}/{file}.proof"),
        text.as_bytes().to_vec(),
    );
    checker::run_named(&tree, Some(&format!("{DIRECTORY}/{file}/{theorem}")))
}

/// That the checker finds nothing wrong with the theorem `theorem` of the
/// file `file` holding `text`, printing what it says where it does.
fn assert_checks(file: &str, text: &str, theorem: &str) {
    let said = checked(file, text, theorem);
    assert!(
        said.green(),
        "{file}/{theorem} does not check:\n{}{}",
        said.printed,
        said.complained
    );
}

/// That the control of the file `file` checks, and then the proof with the
/// identity element written.
fn assert_case(file: &str, text: &str) {
    assert_checks(file, text, CONTROL);
    assert_checks(file, text, DROPPED);
}

const MEMBERSHIP_OF_A_VALUE: &str = "\
theorem dropped
  let A be a set                                                      (H1)
  let B be a set                                                      (H2)
  let f : A → B                                                       (H3)
  let j ∈ ℤ                                                           (H4)
  assume f(j + 0) ∈ ℝ                                                 (H5)
  then f(j + 0) + 1 ∈ ℝ

1.  f(j + 0) + 1 ∈ ℝ
    membership, from H5

theorem control
  let A be a set                                                      (H1)
  let B be a set                                                      (H2)
  let f : A → B                                                       (H3)
  let j ∈ ℤ                                                           (H4)
  assume f(j) ∈ ℝ                                                     (H5)
  then f(j) + 1 ∈ ℝ

1.  f(j) + 1 ∈ ℝ
    membership, from H5
";

#[test]
fn a_cited_membership_answers_with_its_zero_dropped() {
    assert_case("membership-of-a-value", MEMBERSHIP_OF_A_VALUE);
}

const VALUE_BY_AN_EQUATION: &str = "\
theorem dropped
  let A be a set                                                      (H1)
  let C be a set                                                      (H2)
  let B : A × A → C                                                   (H3)
  assume B(0, 0 + 1) = 0                                              (H4)
  then B(0, 1) + 1 = 1

1.  B(0, 1) + 1 = 1
    algebra, from H4

theorem control
  let A be a set                                                      (H1)
  let C be a set                                                      (H2)
  let B : A × A → C                                                   (H3)
  assume B(0, 1) = 0                                                  (H4)
  then B(0, 1) + 1 = 1

1.  B(0, 1) + 1 = 1
    algebra, from H4
";

#[test]
fn an_equation_says_its_value_is_a_number_with_its_zero_dropped() {
    assert_case("value-by-an-equation", VALUE_BY_AN_EQUATION);
}

const POWER_BY_AN_EQUATION: &str = "\
theorem dropped
  let x ∈ ℝ                                                           (H1)
  let y ∈ ℝ                                                           (H2)
  assume 2^(x·y + 0) = 3                                              (H3)
  then 2^(x·y)·2 = 6

1.  2^(x·y)·2 = 6
    algebra, from H3

theorem control
  let x ∈ ℝ                                                           (H1)
  let y ∈ ℝ                                                           (H2)
  assume 2^(x·y) = 3                                                  (H3)
  then 2^(x·y)·2 = 6

1.  2^(x·y)·2 = 6
    algebra, from H3
";

#[test]
fn an_equation_says_a_power_is_a_number_with_its_zero_dropped() {
    assert_case("power-by-an-equation", POWER_BY_AN_EQUATION);
}

const RANGE_FROM_ZERO_PLUS_ONE: &str = "\
theorem dropped
  let n ∈ ℕ                                                           (H1)
  let x ∈ ℤ                                                           (H2)
  assume x ∈ {0 + 1, …, n}                                            (H3)
  then x + 1 ∈ ℕ

1.  x + 1 ∈ ℕ
    membership, from H3

theorem control
  let n ∈ ℕ                                                           (H1)
  let x ∈ ℤ                                                           (H2)
  assume x ∈ {1, …, n}                                                (H3)
  then x + 1 ∈ ℕ

1.  x + 1 ∈ ℕ
    membership, from H3
";

#[test]
fn a_range_from_zero_plus_one_puts_its_member_in_the_naturals() {
    assert_case("range-from-zero-plus-one", RANGE_FROM_ZERO_PLUS_ONE);
}

const MATRIX_SIZE: &str = "\
theorem dropped
  let n ∈ ℕ                                                           (H1)
  let A be an (n + 0) × n matrix over ℝ                               (H2)
  then 2·A ∈ the n × n matrices over ℝ

1.  2·A ∈ the n × n matrices over ℝ
    membership

theorem control
  let n ∈ ℕ                                                           (H1)
  let A be an n × n matrix over ℝ                                     (H2)
  then 2·A ∈ the n × n matrices over ℝ

1.  2·A ∈ the n × n matrices over ℝ
    membership
";

#[test]
fn a_matrix_membership_meets_a_size_with_its_zero_dropped() {
    assert_case("matrix-size", MATRIX_SIZE);
}

const INSPECTED_ELEMENT: &str = "\
theorem dropped
  let a ∈ ℝ                                                           (H1)
  let b ∈ ℝ                                                           (H2)
  let x ∈ {a, b}                                                      (H3)
  then x = a + 0 or x = b

1.  x = a + 0 or x = b
    inspection, from H3

theorem control
  let a ∈ ℝ                                                           (H1)
  let b ∈ ℝ                                                           (H2)
  let x ∈ {a, b}                                                      (H3)
  then x = a or x = b

1.  x = a or x = b
    inspection, from H3
";

const INSPECTED_PRIME: &str = "\
theorem dropped
  let m ∈ ℕ                                                           (H1)
  assume m + 0 = 97                                                   (H2)
  then m is prime

1.  m is prime
    inspection, from H2

theorem control
  let m ∈ ℕ                                                           (H1)
  assume m = 97                                                       (H2)
  then m is prime

1.  m is prime
    inspection, from H2
";

#[test]
fn inspection_reads_its_lines_with_their_zeros_dropped() {
    assert_case("inspected-element", INSPECTED_ELEMENT);
    assert_case("inspected-prime", INSPECTED_PRIME);
}

const INEQUALITY_OF_A_VALUE: &str = "\
theorem dropped
  let f : ℤ → ℝ                                                       (H1)
  let j ∈ ℤ                                                           (H2)
  let c ∈ ℝ                                                           (H3)
  assume f(j + 0) ≤ c                                                 (H4)
  then f(j) ≤ c + 1

1.  f(j) ≤ c + 1
    inequalities, from H4
    requires f(j) ∈ ℝ: from H1

theorem control
  let f : ℤ → ℝ                                                       (H1)
  let j ∈ ℤ                                                           (H2)
  let c ∈ ℝ                                                           (H3)
  assume f(j) ≤ c                                                     (H4)
  then f(j) ≤ c + 1

1.  f(j) ≤ c + 1
    inequalities, from H4
    requires f(j) ∈ ℝ: from H1
";

const INEQUALITY_OF_A_POWER: &str = "\
theorem dropped
  let x ∈ ℝ                                                           (H1)
  let y ∈ ℝ                                                           (H2)
  assume x^1 ≤ y                                                      (H3)
  then x ≤ y + 1

1.  x ≤ y + 1
    inequalities, from H3

theorem control
  let x ∈ ℝ                                                           (H1)
  let y ∈ ℝ                                                           (H2)
  assume x ≤ y                                                        (H3)
  then x ≤ y + 1

1.  x ≤ y + 1
    inequalities, from H3
";

#[test]
fn inequalities_read_an_atom_with_its_identity_dropped() {
    assert_case("inequality-of-a-value", INEQUALITY_OF_A_VALUE);
    assert_case("inequality-of-a-power", INEQUALITY_OF_A_POWER);
}

const ALGEBRA_ROW: &str = "\
theorem dropped
  let f : ℤ → ℝ                                                       (H1)
  let j ∈ ℤ                                                           (H2)
  let c ∈ ℝ                                                           (H3)
  assume f(j + 0) ≤ c                                                 (H4)
  then f(j) ≤ c

1.  f(j) ≤ c
    inequalities
      f(j + 0) ≤ c       H4
      f(j) ≤ c           algebra
    requires f(j) ∈ ℝ: from H1

theorem control
  let f : ℤ → ℝ                                                       (H1)
  let j ∈ ℤ                                                           (H2)
  let c ∈ ℝ                                                           (H3)
  assume f(j) + 1 − 1 ≤ c                                             (H4)
  then f(j) ≤ c

1.  f(j) ≤ c
    inequalities
      f(j) + 1 − 1 ≤ c   H4
      f(j) ≤ c           algebra
    requires f(j) ∈ ℝ: from H1
";

#[test]
fn an_algebra_row_drops_a_zero_inside_a_value() {
    assert_case("algebra-row", ALGEBRA_ROW);
}

const MATRIX_POWER: &str = "\
theorem dropped
  let n ∈ ℕ                                                           (H1)
  let A be an n × n matrix over ℝ                                     (H2)
  then A^(2 + 0) = A · A

1.  A^(2 + 0) = A · A
    algebra

theorem control
  let n ∈ ℕ                                                           (H1)
  let A be an n × n matrix over ℝ                                     (H2)
  then A^2 = A · A

1.  A^2 = A · A
    algebra
";

#[test]
fn matrix_algebra_reads_an_exponent_with_its_zero_dropped() {
    assert_case("matrix-power", MATRIX_POWER);
}

const SIZES_OF_DEFINES: &str = "\
theorem dropped
  let g : ℕ → ℕ                                                       (H1)
  let E(i, j) = i + j,   for i ∈ {1, …, g(0 + 1)}, j ∈ {1, …, g(0 + 1)}     (D1)
         reads the sums
  let F(i, j) = i·j,   for i ∈ {1, …, g(1)}, j ∈ {1, …, g(1)}         (D2)
         reads the products
  then E + F = F + E

1.  E + F = F + E
    algebra

theorem control
  let g : ℕ → ℕ                                                       (H1)
  let E(i, j) = i + j,   for i ∈ {1, …, g(1)}, j ∈ {1, …, g(1)}       (D1)
         reads the sums
  let F(i, j) = i·j,   for i ∈ {1, …, g(1)}, j ∈ {1, …, g(1)}         (D2)
         reads the products
  then E + F = F + E

1.  E + F = F + E
    algebra
";

#[test]
fn matrix_sizes_meet_with_a_zero_dropped_inside_a_value() {
    assert_case("sizes-of-defines", SIZES_OF_DEFINES);
}

const SUBSTITUTE_ROW: &str = "\
theorem dropped
  let x ∈ ℝ                                                           (H1)
  let y ∈ ℝ                                                           (H2)
  assume y = 3                                                        (H3)
  assume x + 0 < y                                                    (H4)
  then x < 3

1.  x < 3
    substitute
      x + 0 < y      H4
      x < 3          substitute H3

theorem control
  let x ∈ ℝ                                                           (H1)
  let y ∈ ℝ                                                           (H2)
  assume y = 3                                                        (H3)
  assume x < y                                                        (H4)
  then x < 3

1.  x < 3
    substitute
      x < y      H4
      x < 3      substitute H3
";

#[test]
fn a_substitute_row_makes_one_change_with_a_zero_dropped() {
    assert_case("substitute-row", SUBSTITUTE_ROW);
}

const ARITHMETIC_LINK: &str = "\
theorem dropped
  let j ∈ ℤ                                                           (H1)
  let y ∈ ℤ                                                           (H2)
  assume y = j + 0 + (1 + 1)                                          (H3)
  then y = j + 2

1.  y = j + 2
    calculation
      y = j + 0 + (1 + 1)      H3
        = j + 2                arithmetic

theorem control
  let j ∈ ℤ                                                           (H1)
  let y ∈ ℤ                                                           (H2)
  assume y = j + (1 + 1)                                              (H3)
  then y = j + 2

1.  y = j + 2
    calculation
      y = j + (1 + 1)          H3
        = j + 2                arithmetic
";

#[test]
fn an_arithmetic_link_changes_only_numerals_with_a_zero_dropped() {
    assert_case("arithmetic-link", ARITHMETIC_LINK);
}

const CASES_SIDES: &str = "\
theorem dropped
  let x ∈ ℝ                                                           (H1)
  let y ∈ ℝ                                                           (H2)
  assume x = 1 or x = 2                                               (H3)
  assume y = 1 or y = 2                                               (H4)
  then x + y ≥ x + y

1.  x + y ≥ x + y
    cases, from H3, H4

    case
    assume x = 1                                                      (C1)
    assume y = 1                                                      (C2)

    1.1.  x + y ≥ x + y
          inequalities

    case
    assume x = 0 + 1                                                  (C3)
    assume y = 2                                                      (C4)

    1.2.  x + y ≥ x + y
          inequalities

    case
    assume x = 2                                                      (C5)
    assume y = 1                                                      (C6)

    1.3.  x + y ≥ x + y
          inequalities

    case
    assume x = 2                                                      (C7)
    assume y = 2                                                      (C8)

    1.4.  x + y ≥ x + y
          inequalities

theorem control
  let x ∈ ℝ                                                           (H1)
  let y ∈ ℝ                                                           (H2)
  assume x = 1 or x = 2                                               (H3)
  assume y = 1 or y = 2                                               (H4)
  then x + y ≥ x + y

1.  x + y ≥ x + y
    cases, from H3, H4

    case
    assume x = 1                                                      (C1)
    assume y = 1                                                      (C2)

    1.1.  x + y ≥ x + y
          inequalities

    case
    assume x = 1                                                      (C3)
    assume y = 2                                                      (C4)

    1.2.  x + y ≥ x + y
          inequalities

    case
    assume x = 2                                                      (C5)
    assume y = 1                                                      (C6)

    1.3.  x + y ≥ x + y
          inequalities

    case
    assume x = 2                                                      (C7)
    assume y = 2                                                      (C8)

    1.4.  x + y ≥ x + y
          inequalities
";

#[test]
fn cases_group_a_side_written_with_its_zero_dropped() {
    assert_case("cases-sides", CASES_SIDES);
}

/// The checker's record of the theorem `name` of `tree`, which checks.
fn record_of(tree: &dyn Source, name: &str) -> (CheckedTheorem, Arc<Grammar>) {
    let mut read = match checked_where(tree, |n| n == name) {
        Ok(read) => read,
        Err(said) => panic!("{name} does not check:\n{}", said.complained),
    };
    let record = read
        .theorems
        .shift_remove(name)
        .expect("the theorem is recorded");
    (record, read.grammar)
}

/// The node at the place `at` of `node`.
fn node_at<'n>(node: &'n Node, at: &[usize]) -> &'n Node {
    at.iter().fold(node, |n, &i| &n.children()[i])
}

/// Each element the record says a reason of the theorem drops, as printed:
/// which formula, the operation at its place, and what it leaves.
fn drops_in(record: &CheckedTheorem, g: &Grammar) -> Vec<(DroppedIn, String, String)> {
    record
        .identities_dropped
        .values()
        .flatten()
        .flat_map(|read| {
            read.drops.iter().map(|d| {
                (
                    read.read.clone(),
                    g.print(node_at(&read.formula, &d.at)),
                    g.print(&d.left),
                )
            })
        })
        .collect()
}

#[test]
fn the_record_says_where_an_algebra_step_drops_an_element_of_a_cited_line() {
    let disk = Disk::new(PathBuf::from(env!("CARGO_MANIFEST_DIR")));
    let mut tree = Overlay::new(&disk);
    let file = format!("{DIRECTORY}/value-by-an-equation");
    tree.write(
        &format!("{file}.proof"),
        VALUE_BY_AN_EQUATION.as_bytes().to_vec(),
    );
    let (record, g) = record_of(&tree, &format!("{file}/{DROPPED}"));
    let cited = DroppedIn::Cited {
        line: "H4".to_string(),
    };
    assert_eq!(
        drops_in(&record, &g),
        vec![(cited, "0 + 1".to_string(), "1".to_string())],
        "{:#?}",
        record.identities_dropped
    );
    let reads = record.identities_dropped.values().next().expect("a drop");
    let read = &reads[0];
    assert_eq!(g.print(&read.formula), "B(0, 0 + 1) = 0");
    assert_eq!(read.drops[0].dropped.element, "0");
}

#[test]
fn the_record_says_where_a_citation_drops_an_element_of_a_hypothesis() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let name =
        "tests/elaborator/a-last-term-without-its-zero/a-last-term-without-its-zero";
    let (record, g) = record_of(&Disk::new(root), name);
    // `sum-last` at n := 0 asks t : {0, …, 0 + 1} → ℝ, read as the range
    // ending at 1.
    let drops = drops_in(&record, &g);
    assert!(
        drops.iter().any(|(read, at, left)| {
            matches!(read, DroppedIn::Hypothesis { .. }) && at == "0 + 1" && left == "1"
        }),
        "{drops:#?}"
    );
}

const DOMAIN_BY_A_LINE: &str = "\
define T(k) := k·(k + 1), for k ∈ ℕ                                   (D1)
       reads k times its successor

theorem dropped
  let j ∈ ℤ                                                           (H1)
  assume j + 0 ∈ ℕ                                                    (H2)
  then T(j) = j·(j + 1)

1.  T(j) = j·(j + 1)
    D1, from H2

theorem control
  let j ∈ ℤ                                                           (H1)
  assume j ∈ ℕ                                                        (H2)
  then T(j) = j·(j + 1)

1.  T(j) = j·(j + 1)
    D1, from H2
";

#[test]
fn a_define_reads_its_argument_in_its_domain_with_its_zero_dropped() {
    assert_case("domain-by-a-line", DOMAIN_BY_A_LINE);
    let disk = Disk::new(PathBuf::from(env!("CARGO_MANIFEST_DIR")));
    let mut tree = Overlay::new(&disk);
    let file = format!("{DIRECTORY}/domain-by-a-line");
    tree.write(
        &format!("{file}.proof"),
        DOMAIN_BY_A_LINE.as_bytes().to_vec(),
    );
    let (record, g) = record_of(&tree, &format!("{file}/{DROPPED}"));
    let drops = drops_in(&record, &g);
    assert!(
        drops.contains(&(DroppedIn::Fact, "j + 0".to_string(), "j".to_string())),
        "{drops:#?}"
    );
}

/// A restatement meets its claim with the line only with 1· dropped, which
/// asks that f(j) be a number, and a restate carries no requires line to say
/// it: the step is an algebra step, whose requires line does.
const RESTATED: &str = "\
theorem dropped
  let A be a set                                                      (H1)
  let B be a set                                                      (H2)
  let f : A → B                                                       (H3)
  let j ∈ ℤ                                                           (H4)
  let z ∈ ℝ                                                           (H5)
  assume z = 1·f(j)                                                   (H6)
  assume f(j) ∈ ℝ                                                     (H7)
  then z = f(j)

1.  z = f(j)
    restate H6

theorem control
  let A be a set                                                      (H1)
  let B be a set                                                      (H2)
  let f : A → B                                                       (H3)
  let j ∈ ℤ                                                           (H4)
  let z ∈ ℝ                                                           (H5)
  assume z = 1·f(j)                                                   (H6)
  assume f(j) ∈ ℝ                                                     (H7)
  then z = f(j)

1.  z = f(j)
    algebra, from H6
    requires f(j) ∈ ℝ: from H7
";

#[test]
fn a_restatement_dropping_what_is_not_said_once_is_an_algebra_step() {
    assert_checks("restated", RESTATED, CONTROL);
    let said = checked("restated", RESTATED, DROPPED);
    assert!(
        said.printed.contains(
            "step 1 restates a line by dropping an identity element, and nothing says once that f(j) is a number; it is an algebra step, with a requires line saying so"
        ),
        "{}",
        said.printed
    );
}

/// The matrix membership rule puts k·F(g(j)) among the n × n matrices
/// over ℂ, g(j) in F's domain by H6 read as g(j) ∈ ℤ, with + 0 dropped,
/// which asks that g(j) be a number: in the control a requires line says
/// so.
const MATRIX_RULE: &str = "\
import mundane theorem    stdlib/matrices/matrix-sum-last

theorem dropped
  let n ∈ ℕ                                                           (H1)
  let A be an n × n matrix over ℂ                                     (H2)
  let B be a set                                                      (H3)
  let g : ℤ → B                                                       (H4)
  let j ∈ ℤ                                                           (H5)
  assume g(j) + 0 ∈ ℤ                                                 (H6)
  let F(k) = k·A, for k ∈ ℤ                                           (D1)
         reads k times A
  then Σ(k = 0 to n) k·F(g(j)) = Σ(k = 0 to n − 1) k·F(g(j)) + n·F(g(j))

1.  For all m ∈ ℤ, F(m) ∈ the n × n matrices over ℂ.
    proof
    let m ∈ ℤ                                                         (K1)

    1.1.  F(m) ∈ the n × n matrices over ℂ
          membership, from D1

2.  Σ(k = 0 to n) k·F(g(j)) = Σ(k = 0 to n − 1) k·F(g(j)) + n·F(g(j))
    mun:matrix-sum-last d := n, from H6, 1

theorem control
  let n ∈ ℕ                                                           (H1)
  let A be an n × n matrix over ℂ                                     (H2)
  let B be a set                                                      (H3)
  let g : ℤ → B                                                       (H4)
  let j ∈ ℤ                                                           (H5)
  assume g(j) + 0 ∈ ℤ                                                 (H6)
  assume g(j) ∈ ℂ                                                     (H7)
  let F(k) = k·A, for k ∈ ℤ                                           (D1)
         reads k times A
  then Σ(k = 0 to n) k·F(g(j)) = Σ(k = 0 to n − 1) k·F(g(j)) + n·F(g(j))

1.  For all m ∈ ℤ, F(m) ∈ the n × n matrices over ℂ.
    proof
    let m ∈ ℤ                                                         (K1)

    1.1.  F(m) ∈ the n × n matrices over ℂ
          membership, from D1

2.  Σ(k = 0 to n) k·F(g(j)) = Σ(k = 0 to n − 1) k·F(g(j)) + n·F(g(j))
    mun:matrix-sum-last d := n, from H6, 1
    requires g(j) ∈ ℂ: from H7
";

#[test]
fn a_matrix_membership_dropping_what_is_not_a_number_is_refused() {
    assert_checks("matrix-rule", MATRIX_RULE, CONTROL);
    let said = checked("matrix-rule", MATRIX_RULE, DROPPED);
    assert!(
        said.printed.contains(
            "step 2 drops an identity element, and nothing says g(j) is a number; a requires line says it"
        ),
        "{}",
        said.printed
    );
}

/// The matrix control with g(j) ∈ ℂ cited beside H6 rather than said by a
/// requires line: the walk needs H7 for what + 0 leaves, so H7 is cited
/// for something.
const MATRIX_RULE_CITED: &str = "\
import mundane theorem    stdlib/matrices/matrix-sum-last

theorem control
  let n ∈ ℕ                                                           (H1)
  let A be an n × n matrix over ℂ                                     (H2)
  let B be a set                                                      (H3)
  let g : ℤ → B                                                       (H4)
  let j ∈ ℤ                                                           (H5)
  assume g(j) + 0 ∈ ℤ                                                 (H6)
  assume g(j) ∈ ℂ                                                     (H7)
  let F(k) = k·A, for k ∈ ℤ                                           (D1)
         reads k times A
  then Σ(k = 0 to n) k·F(g(j)) = Σ(k = 0 to n − 1) k·F(g(j)) + n·F(g(j))

1.  For all m ∈ ℤ, F(m) ∈ the n × n matrices over ℂ.
    proof
    let m ∈ ℤ                                                         (K1)

    1.1.  F(m) ∈ the n × n matrices over ℂ
          membership, from D1

2.  Σ(k = 0 to n) k·F(g(j)) = Σ(k = 0 to n − 1) k·F(g(j)) + n·F(g(j))
    mun:matrix-sum-last d := n, from H6, H7, 1
";

#[test]
fn a_line_cited_for_what_a_drop_leaves_is_cited_for_something() {
    assert_checks("matrix-rule-cited", MATRIX_RULE_CITED, CONTROL);
}

/// An algebra step and an exhibit each meet H6 only with 1· dropped, which
/// asks that f(j) be a number: H7, which they cite, says so, and is cited
/// for something.
const CITED_FOR_A_DROP: &str = "\
theorem control
  let A be a set                                                      (H1)
  let B be a set                                                      (H2)
  let f : A → B                                                       (H3)
  let j ∈ ℤ                                                           (H4)
  let z ∈ ℝ                                                           (H5)
  assume z = 1·f(j)                                                   (H6)
  assume f(j) ∈ ℝ                                                     (H7)
  then z = f(j)

1.  z = f(j)
    algebra, from H6, H7

theorem exhibited
  let A be a set                                                      (H1)
  let B be a set                                                      (H2)
  let f : A → B                                                       (H3)
  let j ∈ ℤ                                                           (H4)
  let z ∈ ℝ                                                           (H5)
  assume z = 1·f(j)                                                   (H6)
  assume f(j) ∈ ℝ                                                     (H7)
  then there is w ∈ ℝ with w = f(j)

1.  There is w ∈ ℝ with w = f(j).
    exhibit, from H6, H7
";

#[test]
fn a_method_and_an_exhibit_cite_a_line_for_what_a_drop_leaves() {
    assert_checks("cited-for-a-drop", CITED_FOR_A_DROP, CONTROL);
    assert_checks("cited-for-a-drop", CITED_FOR_A_DROP, "exhibited");
}

/// A requires line met from a line said of every member, under the
/// claim's "for all", with 1· dropped from it, which asks that a(k) be a
/// number by the lines it rests on: H5 says only a(k) ≠ 0, where in the
/// control H3 read at the member says a(k) ∈ ℝ ∖ {0}, so a(k) ∈ ℝ.
const UNDER_THE_CLAIM: &str = "\
theorem dropped
  let N ∈ ℕ                                                           (H1)
  let B be a set                                                      (H2)
  let a : {1, …, N} → B                                               (H3)
  assume for all k ∈ {1, …, N}, a(k) ∈ ℝ ∖ {0}                        (H4)
  assume for all k ∈ {1, …, N}, a(k) ≠ 0                              (H5)
  let c(x) = 2·x, for x ∈ ℝ ∖ {0}                                     (D1)
         reads twice x
  then for all k ∈ {1, …, N}, c(a(k)) = 2·a(k)

1.  For all k ∈ {1, …, N}, c(a(k)) = 2·a(k).
    D1
    requires a(k) ∈ ℝ ∖ {0}: from H4
    requires 1·a(k) ≠ 0: from H5

theorem control
  let N ∈ ℕ                                                           (H1)
  let a : {1, …, N} → ℝ                                               (H2)
  assume for all k ∈ {1, …, N}, a(k) ∈ ℝ ∖ {0}                        (H3)
  let c(x) = 2·x, for x ∈ ℝ ∖ {0}                                     (D1)
         reads twice x
  then for all k ∈ {1, …, N}, c(a(k)) = 2·a(k)

1.  For all k ∈ {1, …, N}, c(a(k)) = 2·a(k).
    D1
    requires a(k) ∈ ℝ: from H2
    requires 1·a(k) ∈ ℝ ∖ {0}: from H3
";

#[test]
fn a_requires_line_under_the_claim_dropping_what_is_not_a_number_is_refused() {
    assert_checks("under-the-claim", UNDER_THE_CLAIM, CONTROL);
    let said = checked("under-the-claim", UNDER_THE_CLAIM, DROPPED);
    assert!(
        said.printed.contains(
            "the requires line 1·a(k) ≠ 0 of step 1, read as a step citing what it cites: step 1 drops an identity element, and nothing says a(k) is a number; a requires line says it"
        ),
        "{}",
        said.printed
    );
}

/// The instance f(j) = f(j)·1 meets the claim with ·1 dropped, which asks
/// that f(j) be a number: a requires line says so.
const INSTANTIATED: &str = "\
theorem dropped
  let A be a set                                                      (H1)
  let B be a set                                                      (H2)
  let f : ℤ → B                                                       (H3)
  assume for all k ∈ ℤ, f(k) = f(k)·1                                 (H4)
  let j ∈ ℤ                                                           (H5)
  assume f(j) ∈ ℝ                                                     (H6)
  then f(j) = f(j)

1.  f(j) = f(j)
    instantiate k := j in H4
    requires f(j) ∈ ℝ: from H6

theorem control
  let A be a set                                                      (H1)
  let B be a set                                                      (H2)
  let f : ℤ → B                                                       (H3)
  assume for all k ∈ ℤ, f(k) = f(k)                                   (H4)
  let j ∈ ℤ                                                           (H5)
  then f(j) = f(j)

1.  f(j) = f(j)
    instantiate k := j in H4
";

#[test]
fn an_instance_meets_its_claim_with_its_one_dropped() {
    assert_case("instantiated", INSTANTIATED);
}

const UNDER_A_DEFINE: &str = "\
define T(k) := k·(k + 1), for k ∈ ℕ                                   (D1)
       reads k times its successor

theorem dropped
  let j ∈ ℕ                                                           (H1)
  assume T(j + 0) = 2                                                 (H2)
  then T(j) + 1 = 3

1.  T(j) + 1 = 3
    algebra, from H2

theorem control
  let j ∈ ℕ                                                           (H1)
  assume T(j) = 2                                                     (H2)
  then T(j) + 1 = 3

1.  T(j) + 1 = 3
    algebra, from H2
";

#[test]
fn the_written_record_places_a_drop_again_where_a_define_is_written_out() {
    assert_case("under-a-define", UNDER_A_DEFINE);
    let disk = Disk::new(PathBuf::from(env!("CARGO_MANIFEST_DIR")));
    let mut tree = Overlay::new(&disk);
    let file = format!("{DIRECTORY}/under-a-define");
    tree.write(&format!("{file}.proof"), UNDER_A_DEFINE.as_bytes().to_vec());
    let (record, g) = record_of(&tree, &format!("{file}/{DROPPED}"));
    let read = drops_in(&record, &g);
    let cited = DroppedIn::Cited {
        line: "H2".to_string(),
    };
    assert!(
        read.contains(&(cited.clone(), "j + 0".to_string(), "j".to_string())),
        "{read:#?}"
    );
    // Written out, T(j + 0) is (j + 0)·((j + 0) + 1): the one drop the
    // line makes stands at two places, each placed in the written formula.
    let written = record.written.as_deref().expect("the file defines T");
    let placed: Vec<Vec<usize>> = written
        .identities_dropped
        .values()
        .flatten()
        .filter(|r| r.read == cited)
        .flat_map(|r| {
            r.drops.iter().map(|d| {
                assert_eq!(g.print(node_at(&r.formula, &d.at)), "j + 0");
                assert_eq!(g.print(&d.left), "j");
                d.at.clone()
            })
        })
        .collect();
    assert_eq!(placed.len(), 2, "{:#?}", written.identities_dropped);
    assert_ne!(placed[0], placed[1]);
}
