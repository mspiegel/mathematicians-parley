//! The gate's read-back: whether each statement Lean proved does the
//! page's arithmetic.
//!
//! The page computes every number as a number: its subtraction never stops
//! at 0 and its division never rounds. Lean computes in a type, and a
//! subtraction in ℕ or a division in ℤ is another operation. So each
//! statement Lean elaborated, as lean4export writes it, is read for the
//! arithmetic it does and the type of each operation, and compared with the
//! page's tree: every operation the page writes is in Lean's statement, as
//! many of each kind, and none is done in a type that computes otherwise
//! (`export::unfaithful`). A membership the letter's type already gives is
//! no statement in Lean, and its arithmetic is not counted.

use std::collections::{BTreeMap, BTreeSet};

use super::expr::Writer;
use crate::formula::Node;
use crate::notations::{
    COMPLEX_MATRICES, COMPLEX_VECTORS, CONDITIONAL, COSET, DIVIDED, DOT_PRODUCT,
    FOR_ALL, FUNCTION_LIMIT, FUNCTION_TYPE, GROUP_OPERATION, IMPLICATION,
    MATRIX_DIFFERENCE, MATRIX_NEGATION, MATRIX_POWER, MATRIX_PRODUCT, MATRIX_SUM,
    MEMBERSHIP, MINUS, ONE_BY_ONE_PRODUCT, PLUS, POWER, REAL_MATRICES, REAL_POWER,
    REAL_VECTORS, SUPERSCRIPT, THERE_IS, TIMES, UNARY_MINUS,
};
use crate::outcome::Route;

/// The arithmetic the page writes in these sentences, by the name
/// `export::operation` gives each kind.
pub fn page_arithmetic(writer: &Writer, sentences: &[Node]) -> BTreeMap<String, usize> {
    let mut out = BTreeMap::new();
    for s in sentences {
        count(writer, s, &mut out);
    }
    out
}

fn count(writer: &Writer, node: &Node, out: &mut BTreeMap<String, usize>) {
    // A map between sets, f : ℤ → {2ⁿ : n ∈ ℤ} is onto, writes each set as
    // often as its claim's parts name it, `Set.MapsTo f A B ∧ Set.SurjOn f
    // A B` (`sets::map_claim_parts`); `f : ℤ → ℚ` alone, between number
    // systems, is said by f's type (`statement::introduces_function`).
    let of_map = matches!(
        node.children()
            .first()
            .and_then(|f| writer.letters.get(f.text().as_str())),
        Some(
            super::expr::LetterType::Map { .. }
                | super::expr::LetterType::Function { .. }
        )
    );
    let by_type = super::statement::introduces_function(writer, node).is_some();
    if let (true, false, Some(parts), [_, from, to]) = (
        of_map,
        by_type,
        super::sets::map_claim_parts(&node.notation_name()),
        node.children(),
    ) {
        for (hole, set) in [("_A", from), ("_B", to)] {
            for _ in 0..parts.iter().map(|p| p.matches(hole).count()).sum::<usize>() {
                count(writer, set, out);
            }
        }
        return;
    }
    // A function between number systems or on a range, t : {1, …, n + 1}
    // → ℝ, is a Lean function on ℤ, so its statement writes no arithmetic
    // of the range's ends.
    // Into a set that is no whole Lean type, X : {a, …, b + 1} → the n × n
    // matrices over ℂ, the type is a guard beside the function, `Set.MapsTo
    // X (Set.Icc a (b + 1)) Set.univ`, which writes both sets.
    if let (FUNCTION_TYPE, [_, from, to]) = (node.notation(), node.children()) {
        if !super::expr::whole_type(to) {
            count(writer, from, out);
            count(writer, to, out);
        }
        return;
    }
    // A membership or a quantifier Lean states as nothing says nothing.
    if matches!(node.notation(), MEMBERSHIP | FOR_ALL | THERE_IS) {
        if let Route::Built(p) = writer.formula(node) {
            if p.text() == "True" {
                // A letter's membership in a set of matrices or vectors is
                // the letter's type, `B : Matrix (Finset.Icc 1 (n - 1)) …`,
                // which writes the sizes of the set once. Of any other term
                // the type is its own, and the claim writes nothing.
                if let (MEMBERSHIP, [member, set]) = (node.notation(), node.children())
                {
                    if member.is_name()
                        && matches!(
                            set.notation(),
                            REAL_MATRICES
                                | COMPLEX_MATRICES
                                | REAL_VECTORS
                                | COMPLEX_VECTORS
                        )
                    {
                        count(writer, set, out);
                    }
                }
                return;
            }
            // A quantifier the writer states with its body `True`, ∀ x ∈
            // [0, 1], True of "1/(1 + x²) ∈ ℝ", says only its set.
            if let ([_, set, _], true) = (node.children(), p.text().ends_with(", True"))
            {
                count(writer, set, out);
                return;
            }
        }
    }
    // f tends to L at c is written with c twice, the point and the point
    // left out of the domain: `nhdsWithin c (D \ {c})`.
    if let (FUNCTION_LIMIT, [_, _, at]) = (node.notation(), node.children()) {
        count(writer, at, out);
    }
    let spelling = node.spelling();
    // A sum, a difference, a product and a power of matrices are Lean's
    // `+`, `-`, `*` and `^` on `Matrix`, and the negation of a matrix its
    // `-`; a number times a matrix is `•`, which is no arithmetic Lean
    // counts.
    let op = if spelling == PLUS || node.notation() == MATRIX_SUM {
        Some("addition")
    } else if spelling == MINUS || node.notation() == MATRIX_DIFFERENCE {
        Some("subtraction")
    } else if spelling == TIMES
        || matches!(
            node.notation(),
            GROUP_OPERATION | COSET | MATRIX_PRODUCT | ONE_BY_ONE_PRODUCT | DOT_PRODUCT
        )
    {
        // A group's operation a·b is its multiplication, Lean's `*` on G;
        // a coset gH is g times each element of H, `(g * ·) '' H`. A 1 × 1
        // product and a dot product are a product of matrices read at its
        // one entry, `entry (xᵀ * y) 1 1`.
        Some("multiplication")
    } else if spelling == DIVIDED {
        Some("division")
    } else if matches!(
        node.notation(),
        POWER | SUPERSCRIPT | REAL_POWER | MATRIX_POWER
    ) {
        Some("power")
    } else if matches!(node.notation(), UNARY_MINUS | MATRIX_NEGATION) {
        Some("negation")
    } else {
        None
    };
    if let Some(op) = op {
        *out.entry(op.to_string()).or_insert(0) += 1;
    } else if let Route::Built(t) = writer.template(node) {
        // A notation that is no operation but whose Lean form does some, n
        // is perfect as `σ 1 n = 2 * n`: the page's word says that
        // arithmetic, which Lean's statement does.
        for (written, op) in [
            ("+", "addition"),
            ("-", "subtraction"),
            ("*", "multiplication"),
            ("/", "division"),
            ("^", "power"),
        ] {
            let n = t
                .skeleton
                .walk()
                .into_iter()
                .filter(|n| matches!(&n.kind, super::doc::TermKind::Infix { op, .. } if op.symbol == written))
                .count();
            if n > 0 {
                *out.entry(op.to_string()).or_insert(0) += n;
            }
        }
    }
    // Each part counted as the writer writes it: a quantifier's body with
    // its letter introduced, and the later parts of "P and Q" or "if P then
    // Q" knowing the earlier, √x of "x > 0 and x² < √x" the real square
    // root (`Writer::template`).
    if let ([letter, set, body], FOR_ALL | THERE_IS) =
        (node.children(), node.notation())
    {
        if let Some(inner) = writer.inside_number_quantifier(letter, set) {
            count(writer, set, out);
            count(&inner, body, out);
            return;
        }
    }
    let guarded =
        writer.is_and(node) || matches!(node.notation(), IMPLICATION | CONDITIONAL);
    for (i, c) in node.children().iter().enumerate() {
        match guarded && i > 0 {
            true => count(&writer.knowing(&node.children()[..i]), c, out),
            false => count(writer, c, out),
        }
    }
}

/// What differs between the page's arithmetic and Lean's, each said once;
/// none where they agree.
pub fn differences(
    page: &BTreeMap<String, usize>,
    lean: &BTreeMap<(String, String), usize>,
) -> Vec<String> {
    let mut out = Vec::new();
    let mut lean_counts: BTreeMap<&str, usize> = BTreeMap::new();
    for ((op, ty), n) in lean {
        *lean_counts.entry(op.as_str()).or_insert(0) += n;
        if let Some(why) = super::export::unfaithful(op, ty) {
            out.push(why);
        }
    }
    let ops: BTreeSet<&str> = page
        .keys()
        .map(String::as_str)
        .chain(lean_counts.keys().copied())
        .collect();
    for op in ops {
        let p = page.get(op).copied().unwrap_or(0);
        let l = lean_counts.get(op).copied().unwrap_or(0);
        if p != l {
            out.push(format!("the page writes {p} {op} and Lean's statement {l}"));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_subtraction_in_the_naturals_is_not_the_pages() {
        let page = BTreeMap::from([("subtraction".to_string(), 1)]);
        let lean =
            BTreeMap::from([(("subtraction".to_string(), "Nat".to_string()), 1)]);
        assert_eq!(
            differences(&page, &lean),
            vec!["subtraction in ℕ, where it stops at 0".to_string()]
        );
        let rational =
            BTreeMap::from([(("subtraction".to_string(), "Rat".to_string()), 1)]);
        assert!(differences(&page, &rational).is_empty());
    }

    #[test]
    fn an_operation_lean_lost_is_reported() {
        let page = BTreeMap::from([("addition".to_string(), 2)]);
        let lean = BTreeMap::from([(("addition".to_string(), "Int".to_string()), 1)]);
        assert_eq!(
            differences(&page, &lean),
            vec!["the page writes 2 addition and Lean's statement 1".to_string()]
        );
    }
}
