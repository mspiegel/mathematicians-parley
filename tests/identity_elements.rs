//! An identity element goes without saying, wherever it stands
//! (`SYNTAX.md`): two formulas the same once their identity elements are
//! dropped are one formula wherever the tools compare two. Each case is a
//! proof file of two theorems: the proof as the rule has it, with an
//! identity element written, and its control, the same proof without it.
//! The control checks, so a refusal of the first is a refusal of the
//! identity element alone.
//!
//! A case that checks is a file of `tests/elaborator/identity-elements/`,
//! which the backends build. A case whose first theorem is refused is held
//! here in memory over the repository, since the corpus checks clean.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use parley::checker::record::{CheckedTheorem, DroppedIn};
use parley::checker::{self, checked_where, Outcome};
use parley::formula::{Grammar, Node};
use parley::lean::modules::ModuleTable;
use parley::lean::names::{module_of, path_of_module};
use parley::metamath::elaborate::Options;
use parley::metamath::Library;
use parley::source::{Disk, Overlay, Source};
use parley::tools::build::lean::{self, Failure};
use parley::tools::build::{elaborate_one, library};

/// Where each case that checks is kept.
const DIRECTORY: &str = "tests/elaborator/identity-elements";

/// Where each refused case's file is put: a directory not on disk.
const REFUSED_DIRECTORY: &str = "tests/identity-elements";

/// The theorem each case's file holds with the identity element written.
const DROPPED: &str = "dropped";

/// The theorem each case's file holds without it.
const CONTROL: &str = "control";

/// The working tree.
fn disk() -> Disk {
    Disk::new(PathBuf::from(env!("CARGO_MANIFEST_DIR")))
}

/// The name of the theorem `theorem` of the case `file` kept on disk.
fn on_disk(file: &str, theorem: &str) -> String {
    format!("{DIRECTORY}/{file}/{theorem}")
}

/// What the checker says of the theorem `theorem` of the case `file` kept
/// on disk.
fn checked(file: &str, theorem: &str) -> Outcome {
    checker::run_named(&disk(), Some(&on_disk(file, theorem)))
}

/// What the checker says of the theorem `theorem` of the file `file`
/// holding `text`, put beside the corpus as it is on disk.
fn checked_in_memory(file: &str, text: &str, theorem: &str) -> Outcome {
    let disk = disk();
    let mut tree = Overlay::new(&disk);
    tree.write(
        &format!("{REFUSED_DIRECTORY}/{file}.proof"),
        text.as_bytes().to_vec(),
    );
    checker::run_named(
        &tree,
        Some(&format!("{REFUSED_DIRECTORY}/{file}/{theorem}")),
    )
}

/// That the checker found nothing wrong with the theorem `name`, printing
/// what it says where it did.
fn assert_green(said: &Outcome, name: &str) {
    assert!(
        said.green(),
        "{name} does not check:\n{}{}",
        said.printed,
        said.complained
    );
}

/// That the checker finds nothing wrong with the theorem `theorem` of the
/// case `file` kept on disk.
fn assert_checks(file: &str, theorem: &str) {
    assert_green(&checked(file, theorem), &on_disk(file, theorem));
}

/// That the control of the case `file` checks, and then the proof with the
/// identity element written.
fn assert_case(file: &str) {
    assert_checks(file, CONTROL);
    assert_checks(file, DROPPED);
}

#[test]
fn a_cited_membership_answers_with_its_zero_dropped() {
    assert_case("membership-of-a-value");
}

#[test]
fn an_equation_says_its_value_is_a_number_with_its_zero_dropped() {
    assert_case("value-by-an-equation");
}

#[test]
fn an_equation_says_a_power_is_a_number_with_its_zero_dropped() {
    assert_case("power-by-an-equation");
}

#[test]
fn a_range_from_zero_plus_one_puts_its_member_in_the_naturals() {
    assert_case("range-from-zero-plus-one");
}

#[test]
fn a_matrix_membership_meets_a_size_with_its_zero_dropped() {
    assert_case("matrix-size");
}

#[test]
fn inspection_reads_its_lines_with_their_zeros_dropped() {
    assert_case("inspected-element");
    assert_case("inspected-prime");
}

#[test]
fn inequalities_read_an_atom_with_its_identity_dropped() {
    assert_case("inequality-of-a-value");
    assert_case("inequality-of-a-power");
}

#[test]
fn an_algebra_row_drops_a_zero_inside_a_value() {
    assert_case("algebra-row");
}

#[test]
fn matrix_algebra_reads_an_exponent_with_its_zero_dropped() {
    assert_case("matrix-power");
}

#[test]
fn matrix_sizes_meet_with_a_zero_dropped_inside_a_value() {
    assert_case("sizes-of-defines");
}

#[test]
fn a_substitute_row_makes_one_change_with_a_zero_dropped() {
    assert_case("substitute-row");
}

#[test]
fn an_arithmetic_link_changes_only_numerals_with_a_zero_dropped() {
    assert_case("arithmetic-link");
}

#[test]
fn cases_group_a_side_written_with_its_zero_dropped() {
    assert_case("cases-sides");
}

#[test]
fn cases_group_a_side_written_as_a_superscript_with_its_zero_dropped() {
    assert_case("cases-sides-squared");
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
    let (record, g) = record_of(&disk(), &on_disk("value-by-an-equation", DROPPED));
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
    let name =
        "tests/elaborator/a-last-term-without-its-zero/a-last-term-without-its-zero";
    let (record, g) = record_of(&disk(), name);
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

#[test]
fn the_record_says_where_a_cited_link_drops_an_element_of_its_item() {
    let name = "proofs/hammack/binomial-diagonal-sum-is-fibonacci/binomial-diagonal-sum-is-fibonacci";
    let (record, g) = record_of(&disk(), name);
    // Step 2.2's link `= C(0, 0)` cites `sum-single` at a := 0, which gives
    // C(0 − 0, 0): met with its 0 − 0 read as 0.
    let drops = drops_in(&record, &g);
    assert!(
        drops.iter().any(|(read, at, left)| {
            matches!(read, DroppedIn::Concluded { .. }) && at == "0 − 0" && left == "0"
        }),
        "{drops:#?}"
    );
}

#[test]
fn a_define_reads_its_argument_in_its_domain_with_its_zero_dropped() {
    assert_case("domain-by-a-line");
    let (record, g) = record_of(&disk(), &on_disk("domain-by-a-line", DROPPED));
    let drops = drops_in(&record, &g);
    assert!(
        drops.contains(&(DroppedIn::Fact, "j + 0".to_string(), "j".to_string())),
        "{drops:#?}"
    );
}

#[test]
fn an_equation_drops_its_one_alike_either_way_round() {
    // The file's two theorems differ in one line, `requires 2²·m − 1 = n·1`
    // and `requires n·1 = 2²·m − 1`. Written the first way the line is
    // spelt as the hypothesis it answers, and the record still says that
    // the line itself is read without its 1.
    let [straight, turned] = ["straight", "turned"].map(|theorem| {
        assert_checks("equation-either-way-round", theorem);
        let name = on_disk("equation-either-way-round", theorem);
        let (record, g) = record_of(&disk(), &name);
        let mut drops: Vec<String> = drops_in(&record, &g)
            .iter()
            .map(|drop| format!("{drop:?}"))
            .collect();
        drops.sort();
        drops
    });
    assert!(!straight.is_empty(), "no drop is recorded");
    assert_eq!(straight, turned);
}

#[test]
fn a_map_read_at_a_value_drops_its_zero_where_the_record_says() {
    assert_case("value-of-a-map");
    let (record, g) = record_of(&disk(), &on_disk("value-of-a-map", DROPPED));
    // h(x) read as h's rule at x, 2·x + 0, met with 2·x.
    let drops = drops_in(&record, &g);
    assert!(
        drops.iter().any(|(read, at, left)| {
            matches!(read, DroppedIn::DefineEquation { right: false, .. })
                && at == "2 · x + 0"
                && left == "2 · x"
        }),
        "{drops:#?}"
    );
}

#[test]
fn a_calculation_link_citing_a_define_drops_its_zero_where_the_record_says() {
    assert_case("value-in-a-calculation");
    let (record, g) = record_of(&disk(), &on_disk("value-in-a-calculation", DROPPED));
    // The link's 1 + h(x) read with h's rule at x, 1 + (2·x + 0), met with
    // 1 + 2·x.
    let drops = drops_in(&record, &g);
    assert!(
        drops.iter().any(|(read, at, left)| {
            matches!(read, DroppedIn::DefineEquation { right: false, .. })
                && at == "2 · x + 0"
                && left == "2 · x"
        }),
        "{drops:#?}"
    );
}

#[test]
fn a_transitivity_link_citing_a_define_drops_its_zero_where_the_record_says() {
    assert_case("value-in-a-chain");
    let (record, g) = record_of(&disk(), &on_disk("value-in-a-chain", DROPPED));
    // The chain's link h(x) = 2·x, h(x) read with h's rule at x, 2·x + 0,
    // met with 2·x.
    let drops = drops_in(&record, &g);
    assert!(
        drops.iter().any(|(read, at, left)| {
            matches!(read, DroppedIn::DefineEquation { right: false, .. })
                && at == "2 · x + 0"
                && left == "2 · x"
        }),
        "{drops:#?}"
    );
}

/// That the theorem `theorem` of the case `file` kept on disk builds in
/// Metamath.
fn assert_elaborates(file: &str, theorem: &str, library: &Library) {
    let name = on_disk(file, theorem);
    if let Err(problem) = elaborate_one(&disk(), &name, library, Options::default()) {
        panic!("{name} does not build in Metamath: {problem}");
    }
}

/// The Lean the build writes of the theorem `theorem` of the case `file`
/// kept on disk, which the build reports no failure of.
fn lean_written(file: &str, theorem: &str) -> String {
    let name = on_disk(file, theorem);
    let checked = checked_where(&disk(), |n| n == name)
        .unwrap_or_else(|said| panic!("{name} does not check:\n{}", said.complained));
    let table = ModuleTable::read(&disk()).expect("the module table reads");
    let made = lean::make(&checked, &table).expect("the Lean is made");
    let failures: Vec<String> = made
        .failures()
        .iter()
        .filter(|f| f.name == name)
        .map(Failure::said)
        .collect();
    assert!(failures.is_empty(), "{failures:#?}");
    let path = path_of_module(&module_of(&name));
    made.files
        .get(&path)
        .unwrap_or_else(|| panic!("{path} is written"))
        .clone()
}

/// A chain's link citing a define the other way round from its equation,
/// `2·x = h(x)` of `h(y) = 2·y + 0`, is read turned in both backends: Lean
/// proves the link as the page writes it, from the define's equation
/// turned, where the checker records that it faces against it
/// (`ChainLink::define_facing`).
#[test]
fn a_transitivity_link_against_a_define_builds_turned() {
    let file = "value-in-a-chain-turned";
    assert_case(file);
    let (record, g) = record_of(&disk(), &on_disk(file, DROPPED));
    let drops = drops_in(&record, &g);
    assert!(
        drops.iter().any(|(read, at, left)| {
            matches!(read, DroppedIn::DefineEquation { .. })
                && at == "2 · x + 0"
                && left == "2 · x"
        }),
        "{drops:#?}"
    );
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let library = library(root, None).expect(
        "set.mm is found: say where it is with SET_MM, or leave a copy at the root",
    );
    for theorem in [CONTROL, DROPPED] {
        assert_elaborates(file, theorem, &library);
        let text = lean_written(file, theorem);
        // The step's line cites the define's equation at x, `hD1 _ r`; the
        // signature names it `hD1 :`.
        let cites: Vec<&str> = text.lines().filter(|l| l.contains("hD1 _")).collect();
        assert!(
            !cites.is_empty() && cites.iter().all(|l| l.contains(").symm")),
            "{theorem}: the link is not turned:\n{text}"
        );
    }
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
    assert_green(
        &checked_in_memory("restated", RESTATED, CONTROL),
        "restated/control",
    );
    let said = checked_in_memory("restated", RESTATED, DROPPED);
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
    assert_green(
        &checked_in_memory("matrix-rule", MATRIX_RULE, CONTROL),
        "matrix-rule/control",
    );
    let said = checked_in_memory("matrix-rule", MATRIX_RULE, DROPPED);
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
#[test]
fn a_line_cited_for_what_a_drop_leaves_is_cited_for_something() {
    assert_checks("matrix-rule-cited", CONTROL);
}

/// An algebra step and an exhibit each meet H6 only with 1· dropped, which
/// asks that f(j) be a number: H7, which they cite, says so, and is cited
/// for something.
#[test]
fn a_method_and_an_exhibit_cite_a_line_for_what_a_drop_leaves() {
    assert_checks("cited-for-a-drop", CONTROL);
    assert_checks("cited-for-a-drop", "exhibited");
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
    assert_green(
        &checked_in_memory("under-the-claim", UNDER_THE_CLAIM, CONTROL),
        "under-the-claim/control",
    );
    let said = checked_in_memory("under-the-claim", UNDER_THE_CLAIM, DROPPED);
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
#[test]
fn an_instance_meets_its_claim_with_its_one_dropped() {
    assert_case("instantiated");
}

#[test]
fn the_written_record_places_a_drop_again_where_a_define_is_written_out() {
    assert_case("under-a-define");
    let (record, g) = record_of(&disk(), &on_disk("under-a-define", DROPPED));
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
