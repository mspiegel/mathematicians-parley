//! Every partial operation's record states its condition, and each reads
//! as a formula over the operation's holes (`DATABASE.md`, condition).

use std::fs;
use std::path::Path;

use parley::checker::conditions;
use parley::corpus::{parse_database, Record};
use parley::formula::Grammar;

/// The records the conditions are stated in, and those their formulas use:
/// "is odd" is divisibility's.
const FILES: [&str; 3] = [
    "corpus/db/notation.records",
    "corpus/stdlib/logarithms.records",
    "corpus/stdlib/divisibility.records",
];

/// The partial operations the library has: each has a value only where a
/// fact about its inputs holds.
const PARTIAL: [&str; 6] = [
    "multiplicative",
    "power",
    "real-power",
    "square-root",
    "root",
    "ln",
];

fn records() -> Vec<Record> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    FILES
        .iter()
        .flat_map(|file| {
            let text = fs::read_to_string(root.join(file)).expect("the records read");
            parse_database(file, &text).expect("the records parse")
        })
        .collect()
}

#[test]
fn every_partial_operation_states_a_condition_that_reads() {
    let records = records();
    let g = Grammar::load(&records).expect("the grammar loads");
    let (read, problems) = conditions::read(&records, &g);
    let said: Vec<String> = problems.iter().map(|p| p.to_string()).collect();
    assert!(said.is_empty(), "{}", said.join("\n"));
    let stating: Vec<&str> = records
        .iter()
        .filter(|r| r.field("condition").is_some())
        .map(|r| r.name.as_str())
        .collect();
    let mut want = PARTIAL.to_vec();
    want.sort_unstable();
    let mut got = stating.clone();
    got.sort_unstable();
    assert_eq!(got, want);
    // The quotient's pattern has one, the product's none; each prints as
    // its record writes it.
    let printed: Vec<String> = read
        .operations
        .values()
        .chain(read.functions.values())
        .map(|n| g.print(n))
        .collect();
    assert_eq!(
        printed,
        [
            "_2 ≠ 0",
            "_2 ∈ ℕ₀ or _1 ≠ 0",
            "_1 > 0",
            "_1 ≥ 0",
            "_1 is odd or _2 ≥ 0",
            "_1 > 0",
        ]
    );
}
