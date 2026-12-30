//! `proved.mm`: what the library proves below the readable layer.
//!
//! The corpus supplies an item in one of three ways: a set.mm label, a proof
//! file in the readable layer, or a Metamath bridge here, for what set.mm does
//! not state and the readable layer cannot. Each group of them is a text
//! file in `corpus/metamath-bridges/`, written as a proof worksheet (`worksheet`), and
//! each is written in a block of its own, so what one group holds apart
//! (`$d`) holds nothing apart in another. A label is global all the same,
//! and a proof file that cites any of them includes this one file.

use std::collections::BTreeSet;
use std::iter;

use crate::metamath::compress::{compressed, shapes_of};
use crate::metamath::{Builder, Signatures};
use crate::outcome::{Checked, Problem};

use super::Lemma;

/// The groups, in the order they are written: a later group may take a
/// label an earlier one proved. Each is `corpus/metamath-bridges/<name>.bridge`.
pub const NAMES: [&str; 31] = [
    "geometry",
    "parallels",
    "triangles",
    "plane",
    "postulates",
    "circles",
    "functions",
    "sets",
    "zfc",
    "reasoning",
    "induction",
    "groups",
    "group-existence",
    "group-words",
    "group-rings",
    "ring-words",
    "numbers",
    "divisors",
    "parity",
    "powers",
    "roots",
    "calculus",
    "totient",
    "bounds",
    "ranges",
    "polynomials",
    "counts",
    "graphs",
    "fractions",
    "matrices",
    "pointwise",
];

const HEAD: &str = "$( stdlib/proved, built by parley build.

   What the library proves below the readable layer: facts this corpus
   needs, set.mm does not state, and the readable layer cannot. Each group
   stands in a block of its own. $)

$[ stdlib/definitions.mm $]

";

/// Where the worksheets `proved` reads are, each by its name.
pub const WORKSHEETS: &str = "corpus/metamath-bridges/";

/// The text of `proved.mm`, from each group's worksheet, which `read` gives
/// by its path, and the library read alongside the corpus's definitions:
/// the angle is a constant this corpus introduces, `angval` says what a
/// value of it is, and discharging that needs `df-ang`.
pub fn proved(
    sigs: Signatures,
    read: &dyn Fn(&str) -> Option<String>,
) -> Checked<String> {
    let mut b = Builder::new(sigs);
    let mut out = String::from(HEAD);
    for name in NAMES {
        let path = format!("{WORKSHEETS}{name}.bridge");
        let text =
            read(&path).ok_or_else(|| Problem::new(&path, 0, "cannot read it"))?;
        let group = super::worksheet::read(&path, &text, &mut b)?;
        out.push_str("${\n");
        out.push_str(&group.head);
        for lemma in &group.lemmas {
            out.push_str(&written(lemma, &b));
        }
        out.push_str("$}\n\n");
    }
    Ok(out)
}

/// One lemma as `proved.mm` writes it: in a block of its own where it
/// states hypotheses (`$e`), as set.mm's deductions do, and its proof
/// compressed, as the elaborator writes its proofs.
fn written(lemma: &Lemma, b: &Builder) -> String {
    let mut out = String::new();
    let hyps = &lemma.hyps;
    if !hyps.is_empty() {
        out.push_str("  ${\n");
        for hyp in hyps {
            out.push_str(&format!("    {} $e {} $.\n", hyp.label, hyp.statement));
        }
    }
    out.push_str(&format!("  {} $p {} $=\n", lemma.label, lemma.statement));
    // What a lemma takes is the variables of its statement and hypotheses,
    // then the hypotheses.
    let words: Vec<&str> = iter::once(lemma.statement.as_str())
        .chain(hyps.iter().map(|h| h.statement.as_str()))
        .flat_map(|s| s.split_whitespace())
        .collect();
    let mut floats: Vec<String> = words
        .iter()
        .filter_map(|t| b.flabel.get(t).map(String::from))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    floats.sort_by_key(|one| b.float_order(one).unwrap_or(usize::MAX));
    let mut mandatory = floats;
    mandatory.extend(hyps.iter().map(|h| h.label.clone()));
    let (root, kinds) = shapes_of(&lemma.proof.items)
        .unwrap_or_else(|e| panic!("{}: {e}", lemma.label));
    let said = compressed(root, &kinds, &mandatory);
    let mut line = String::from("   ");
    for token in said.split_whitespace() {
        if line.len() + token.len() > 76 {
            out.push_str(&line);
            out.push('\n');
            line = String::from("   ");
        }
        line.push(' ');
        line.push_str(token);
    }
    out.push_str(&format!("{line} $.\n"));
    if !hyps.is_empty() {
        out.push_str("  $}\n");
    }
    out.push('\n');
    out
}
