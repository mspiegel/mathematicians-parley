//! What the checker hands the build, for a few theorems, as the build reads
//! it.
//!
//! The build decides nothing of the page: the checker's record of each
//! theorem says it (`record`). Each theorem's record is printed in the
//! page's notation and compared with the one kept under `tests/records/`,
//! so a change to any decision the build is handed shows as a changed line,
//! read in review as any other. Set `PARLEY_RECORD_WRITE=1` to write the
//! kept records anew.
//!
//! The theorems are chosen for the decisions they hold between them: an
//! induction and its parts, cases, both directions, citations read
//! forwards and backwards, a sum said once, a chain, an exhibit's values,
//! the witnesses of a "there is" a citation asks and where each witness's
//! membership stands, the line introducing a thing of a kind an item names,
//! the sets hypotheses make
//! finite, and the numbers a set letter holds; a conjunct taken from a
//! property's body, a congruence row facing the line it reads, and a
//! define's argument put in its domain by the claim's member and by a `let`
//! line; a restate of a "for all" line read at the block's letter, a
//! requires line read from the lines it names, an instantiation's value put
//! in its domain by a "for all" line read at the block's letter and its
//! conditions met by the lines it names, and a definition read backwards,
//! where each part of its right side stands; and what each order step
//! adds: a disequality taken both ways, an antisymmetry's two lines, a
//! requires line weakened to a disequality, and rows from a line; and a
//! `suffices` line, its goal proved by a block and its own step carrying a
//! requires line; and algebra steps between vectors: one that takes a 1 × 1
//! piece out of a product, one that meets a 1 × 1 product turned, one
//! whose cited equation is cleared of the number it divides by, and claims
//! of numbers that take a cited equation between vectors into a number
//! between a row and a column; and an equation of a group's ring that takes
//! a cited one times the shortest element that will do.

use std::path::{Path, PathBuf};
use std::{env, fs};

use parley::checker::record::{DroppedIn, ReadWithout};
use parley::checker::{checked_where, CheckedCorpus};
use parley::source::Disk;

mod record;

/// The theorems whose records are kept, by full name.
const KEPT: [&str; 34] = [
    "proofs/setmm/floor-below-non-integer/floor-below-non-integer",
    "proofs/setmm/limit-unique/limit-unique",
    "proofs/setmm/remainder-bounds/remainder-nonnegative",
    "proofs/wiedijk/harmonic/harmonic-unbounded",
    "tests/stdlib/sums/range",
    "tests/elaborator/sets-a-define-names/a-conjunct-of-a-property",
    "tests/elaborator/a-for-all-line-read-in-a-block/a-for-all-line-in-a-calculation-link",
    "tests/elaborator/a-define-at-every-member-of-a-range/a-define-at-every-member-of-a-range",
    "tests/elaborator/reading-defines/a-define-applied-substituted-into-a-line",
    "proofs/hammack/geometric-sum-base-two/geometric-sum-base-two",
    "tests/elaborator/a-supposition-written-otherwise/a-claim-denying-its-supposition-written-otherwise",
    "proofs/wiedijk/euclid/euclid",
    "proofs/setmm/floor-quotient-zero/floor-quotient-zero",
    "proofs/wiedijk/triangular-reciprocals/triangular-reciprocals",
    "tests/docs/syntax/triangle-by-cases",
    "proofs/hammack/abs-limit-zero/abs-limit-zero",
    "tests/elaborator/an-exhibit-from-an-and/two-witnesses-beside-an-equation",
    "tests/elaborator/a-witness-the-checker-read/a-set-member-beside-an-equation",
    "proofs/wiedijk/inclusion-exclusion/inclusion-exclusion-two",
    "proofs/wiedijk/ballot/prefix-unchanged",
    "tests/elaborator/a-for-all-line-read-in-a-block/a-for-all-line-joined-in-a-block",
    "tests/elaborator/a-value-put-in-its-domain-by-a-line-read-in-a-block/a-value-put-in-its-domain-by-a-line-read-in-a-block",
    "proofs/setmm/function-into-empty/function-into-empty",
    "tests/elaborator/matrix-algebra/matrix-algebra-an-identity",
    "tests/elaborator/matrix-algebra/matrix-algebra-multiplied-on-the-left",
    "tests/elaborator/ring-algebra/another-equation-times-one-element",
    "tests/elaborator/vectors/an-outer-product-times-a-vector",
    "tests/elaborator/vectors/a-row-times-a-column-turned",
    "tests/elaborator/vectors/a-vector-equation-turned-into-a-row-times-a-column",
    "tests/elaborator/vectors/a-vector-equation-into-a-product-of-two-rows-times-columns",
    "tests/elaborator/vectors/a-number-equation-beside-a-vector-equation",
    "tests/elaborator/vectors/a-vector-equation-into-the-second-of-two-numbers",
    "tests/elaborator/vectors/a-vector-equation-into-a-number-written-both-ways",
    "tests/notations/vectors/a-vector-over-a-number",
];

/// Every sentence of the theorem's page as the checker read it and the build
/// takes it (`CheckedTheorem::page`): by line and text, the tree's shape and
/// its sort. Kept apart from `record::printed_but`, which a rewrite of the
/// page must leave as it was, since a rewrite changes the page's text.
fn page_printed(read: &CheckedCorpus, name: &str) -> String {
    let record = &read.theorems[name];
    let mut read: Vec<_> = record.page.entries().collect();
    read.sort_by(|a, b| (a.0.line, &a.0.text).cmp(&(b.0.line, &b.0.text)));
    let mut out = String::new();
    for (at, node) in read {
        let line = format!(
            "read {}: {}  as  {}  {}\n",
            at.line,
            at.text,
            node.shape(),
            node.sort().describe()
        );
        out.push_str(&line);
    }
    out
}

/// How the checker met each pair it compared that the build reads: each
/// step ending a block or the proof with what it owes, each supposition with
/// what it denies, and each contradicting step with its line. Kept apart from
/// `record::printed_but`, since a rewrite that spells a line otherwise
/// changes how the two meet and nothing else.
fn meetings_printed(read: &CheckedCorpus, name: &str) -> String {
    let record = &read.theorems[name];
    let thm = read
        .corpus
        .theorems
        .iter()
        .find(|t| t.qualified() == name)
        .expect("a kept theorem is in the corpus");
    let mut out = String::new();
    // The step whose justification is on `line`.
    let step_at = |line: usize| {
        thm.steps
            .iter()
            .find(|s| s.just.line == line)
            .map_or_else(|| format!("line {line}"), |s| s.number.to_string())
    };
    for (line, met) in &record.ends_met {
        let step = step_at(*line);
        out.push_str(&format!("step {step} ends meeting {met:?}\n"));
    }
    for (line, s) in &record.supposed {
        out.push_str(&format!(
            "suppose on line {line}: {:?}, meeting {:?}\n",
            s.shape, s.meeting
        ));
    }
    for (line, c) in &record.contradicted {
        let step = step_at(*line);
        out.push_str(&format!(
            "step {step} contradicts {}: {:?}, meeting {:?}\n",
            c.at.line, c.negated, c.meeting
        ));
    }
    out
}

/// Where a theorem's kept record is.
fn kept_at(root: &Path, name: &str) -> PathBuf {
    root.join("tests/records")
        .join(format!("{}.txt", name.replace('/', "--")))
}

#[test]
fn the_record_the_build_is_handed_is_the_one_kept() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    // Only the theorems whose records are kept are checked: a record depends
    // on the corpus as read and on no other theorem's check.
    let source = Disk::new(root.to_path_buf());
    let read = match checked_where(&source, |name| KEPT.contains(&name)) {
        Ok(read) => read,
        Err(out) => panic!("the corpus does not read: {}", out.printed),
    };
    let write = env::var("PARLEY_RECORD_WRITE").is_ok();
    let mut differ = Vec::new();
    for name in KEPT {
        let untouched = record::RequiresRewrite {
            omitted: &|_| false,
            flipped: &|_| false,
            either_way: false,
        };
        let now = record::printed_but(&read, name, &untouched)
            + &page_printed(&read, name)
            + &meetings_printed(&read, name);
        let at = kept_at(root, name);
        if write {
            fs::create_dir_all(at.parent().unwrap()).unwrap();
            fs::write(&at, &now).unwrap();
            continue;
        }
        let kept = fs::read_to_string(&at).unwrap_or_default();
        if kept != now {
            differ.push(format!(
                "{name}: the record differs from {}\n--- kept\n{kept}--- now\n{now}",
                at.display()
            ));
        }
    }
    assert!(differ.is_empty(), "{}", differ.join("\n"));
}

/// Two theorems alike but for one requires line, `2²·m − 1 = n·1` in the
/// first and `n·1 = 2²·m − 1` in the second.
const EITHER_WAY: [&str; 2] = [
    "tests/elaborator/identity-elements/equation-either-way-round/straight",
    "tests/elaborator/identity-elements/equation-either-way-round/turned",
];

/// What the record of `name` says of the elements its reasons drop and of
/// how its algebra is made, as two pages with an equation turned round are
/// compared (`RequiresRewrite::either_way`), its requires lines read as
/// turned where `flipped`.
fn compared(read: &CheckedCorpus, name: &str, flipped: bool) -> Vec<String> {
    let rewrite = record::RequiresRewrite {
        omitted: &|_| false,
        flipped: &|_| flipped,
        either_way: true,
    };
    record::printed_but(read, name, &rewrite)
        .lines()
        .filter(|l| l.contains(", without the ") || l.contains(" times "))
        .map(str::to_string)
        .collect()
}

#[test]
fn an_equation_turned_round_is_compared_by_what_its_sides_hold() {
    let source = Disk::new(PathBuf::from(env!("CARGO_MANIFEST_DIR")));
    let mut read = match checked_where(&source, |name| EITHER_WAY.contains(&name)) {
        Ok(read) => read,
        Err(out) => panic!("the corpus does not read: {}", out.printed),
    };
    let [straight, turned] = EITHER_WAY;
    let as_turned = compared(&read, turned, false);
    assert_eq!(compared(&read, straight, true), as_turned);

    // The algebra read as the line is written, not as it is turned: the
    // cited equation times the multiplier of the wrong sign.
    let wrong_sign = compared(&read, straight, false);
    let times = |lines: &[String]| -> Vec<String> {
        let found = lines.iter().filter(|l| l.contains(" times "));
        found.cloned().collect()
    };
    assert_ne!(times(&wrong_sign), times(&as_turned));

    // Each note of the equation in turn, first with its element put on the
    // other side, and then left out.
    let of_the_line = |r: &ReadWithout| {
        matches!(r.read, DroppedIn::Claim | DroppedIn::Fact) && !r.drops.is_empty()
    };
    let kept = read.theorems[straight].identities_dropped.clone();
    let places: Vec<(usize, usize)> = kept
        .iter()
        .flat_map(|(&line, reads)| {
            let found = reads.iter().enumerate().filter(|(_, r)| of_the_line(r));
            found.map(move |(i, _)| (line, i))
        })
        .collect();
    assert_eq!(places.len(), 2, "the claim's note and the fact's");
    for (line, i) in places {
        let mut wrong_side = kept.clone();
        let side = &mut wrong_side[&line][i].drops[0].at[0];
        *side = 1 - *side;
        let mut left_out = kept.clone();
        left_out[&line].remove(i);
        for wrong in [wrong_side, left_out] {
            read.theorems[straight].identities_dropped = wrong;
            assert_ne!(compared(&read, straight, true), as_turned);
        }
    }
}
