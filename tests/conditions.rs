//! Every partial operation's record states its condition, and each reads
//! as a formula over the operation's holes (`DATABASE.md`, condition).

use std::fs;
use std::path::Path;

use parley::checker::conditions::{self, Ask};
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
const PARTIAL: [&str; 21] = [
    "multiplicative",
    "power",
    "real-power",
    "square-root",
    "root",
    "ln",
    "matrix-entry",
    "matrix-power",
    "matrix-over-number",
    "vector-entry",
    "sign",
    "minor",
    "matrix-inverse",
    "identity-matrix",
    "zero-matrix",
    "zero-vector",
    "real-matrices",
    "complex-matrices",
    "real-vectors",
    "complex-vectors",
    "group-power",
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
        .map(|c| g.print(&c.formula))
        .collect();
    assert_eq!(
        printed,
        [
            "_2 ≠ 0",
            "_1 ∈ ℕ and _2 ∈ ℕ",
            "_2 ∈ {1, …, @rows1} and _3 ∈ {1, …, @cols1} and @rows1 ≥ 2 and @cols1 ≥ 2",
            "det(_1) ≠ 0",
            "_2 ≠ 0",
            "_2 ∈ ℕ₀",
            "_1 ∈ ℕ and _2 ∈ ℕ",
            "_1 ∈ ℕ",
            "_2 ∈ ℕ₀ or _1 ≠ 0",
            "_1 > 0 or (_1 ≥ 0 and _2 > 0)",
            "_1 ≥ 0",
            "not (2 divides _1) or _2 ≥ 0",
            "_1 ∈ the permutations of @set1",
            "_1 ∈ ℕ and _2 ∈ ℕ",
            "_1 ∈ ℕ and _2 ∈ ℕ",
            "_1 ∈ ℕ",
            "_1 ∈ ℕ",
            "_2 ∈ {1, …, @rows1} and _3 ∈ {1, …, @cols1}",
            "_2 ∈ {1, …, @rows1}",
            "_2 ∈ ℤ",
            "_1 > 0",
        ]
    );
    // Each is read as the shape the checker asks: the root's "is odd" is
    // decided on numerals alone.
    let asks: Vec<Ask> = read
        .operations
        .values()
        .chain(read.functions.values())
        .map(|c| c.ask.clone())
        .collect();
    assert!(matches!(asks[0], Ask::NotZero(1)));
    // Each size an identity, a zero matrix, a zero vector or a set of
    // matrices or vectors writes is in ℕ, at least 1.
    for k in [1, 6, 13, 14] {
        let sizes = both_parts(&asks[k]);
        assert!(
            matches!(sizes.as_slice(), [Ask::Natural(0), Ask::Natural(1)]),
            "{sizes:?}"
        );
    }
    for k in [7, 15, 16] {
        assert!(matches!(asks[k], Ask::Natural(0)), "{:?}", asks[k]);
    }
    // A minor's row and column are each asked in a range, sized by the
    // matrix, and the matrix has at least two rows and two columns, so
    // that what is left has a size of at least 1.
    let minor = both_parts(&asks[2]);
    assert!(
        matches!(
            minor.as_slice(),
            [
                Ask::Member { hole: 1, .. },
                Ask::Member { hole: 2, .. },
                Ask::AtLeastOf(_),
                Ask::AtLeastOf(_),
            ]
        ),
        "{minor:?}"
    );
    // A matrix's inverse asks its determinant not 0.
    assert!(matches!(asks[3], Ask::NotZeroOf(_)));
    // A matrix or a vector is divided by a number that is not 0.
    assert!(matches!(asks[4], Ask::NotZero(1)));
    // A matrix's power is taken to a whole number.
    assert!(matches!(asks[5], Ask::Whole(1)));
    assert!(matches!(&asks[8], Ask::Either(whole, nonzero)
        if matches!(**whole, Ask::Whole(1)) && matches!(**nonzero, Ask::NotZero(0))));
    assert!(matches!(&asks[9], Ask::Either(positive, both)
        if matches!(**positive, Ask::Positive(0))
            && matches!(&**both, Ask::Both(base, exponent)
                if matches!(**base, Ask::AtLeastZero(0))
                    && matches!(**exponent, Ask::Positive(1)))));
    assert!(matches!(asks[10], Ask::AtLeastZero(0)));
    assert!(matches!(&asks[11], Ask::Either(odd, at_least)
        if matches!(**odd, Ask::Closed(_)) && matches!(**at_least, Ask::AtLeastZero(1))));
    // A sign is taken of a member of the permutations of a set.
    assert!(matches!(asks[12], Ask::Member { hole: 0, .. }));
    // An entry's indices are each asked in a range, sized by the matrix.
    assert!(matches!(&asks[17], Ask::Both(row, column)
        if matches!(**row, Ask::Member { hole: 1, .. })
            && matches!(**column, Ask::Member { hole: 2, .. })));
    assert!(matches!(asks[18], Ask::Member { hole: 1, .. }));
    // A group's element is raised to an integer.
    assert!(matches!(asks[19], Ask::Integer(1)));
    assert!(matches!(asks[20], Ask::Positive(0)));
}

/// The parts an "and" of several asks, in the order they are written.
fn both_parts(ask: &Ask) -> Vec<&Ask> {
    match ask {
        Ask::Both(one, other) => {
            let mut parts = both_parts(one);
            parts.extend(both_parts(other));
            parts
        }
        _ => vec![ask],
    }
}
