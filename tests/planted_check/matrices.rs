//! The planted cases about matrices, vectors and permutations: sizes that
//! do not fit, entries whose indices nothing puts in range, and a function
//! used as a term where nothing supports it.

use super::*;

const FILE: &str = "tests/notations/matrices.proof";

const ALGEBRA: &str = "tests/elaborator/matrix-algebra.proof";

const PERMUTATIONS: &str = "tests/notations/permutations.proof";

const ENTRYWISE: &str = "tests/elaborator/an-entrywise-matrix.proof";

pub(super) fn cases() -> Vec<Case> {
    vec![
        // An entry's indices are in range by the entry's condition
        // (`SYNTAX.md`): numerals by their values.
        case(
            "an entry in a column the matrix does not have",
            vec![edit(
                FILE,
                Some("  let A be a 2 × 3 matrix over ℝ".to_string()),
                "  let A be a 2 × 1 matrix over ℝ".to_string(),
            )],
            "step 1 writes A(1, 2), which asks 1 ∈ {1, …, 2} and 2 ∈ {1, …, 1}, and nothing it cites or requires says so",
        ),
        // A letter by the range its `let` line puts it in, and by nothing
        // else said once.
        case(
            "an entry at an index no line puts in range",
            vec![edit(
                FILE,
                Some(
                    "  let i ∈ {1, …, n}                                                   (H3)\n  then A(i, i)"
                        .to_string(),
                ),
                "  let i ∈ ℤ                                                           (H3)\n  then A(i, i)"
                    .to_string(),
            )],
            "step 1 writes A(i, i), which asks i ∈ {1, …, n} and i ∈ {1, …, n}, and nothing it cites or requires says so",
        ),
        case(
            "a product of matrices whose sizes do not fit",
            vec![edit(
                FILE,
                Some("  let B be an m × p matrix over ℝ".to_string()),
                "  let B be an n × p matrix over ℝ".to_string(),
            )],
            "A · B multiplies a matrix of m columns by one of n rows; a product of matrices needs as many columns in the first as rows in the second",
        ),
        case(
            "a matrix times a vector of another length",
            vec![edit(
                FILE,
                Some("  let x be a vector of m complex numbers".to_string()),
                "  let x be a vector of n complex numbers".to_string(),
            )],
            "A · x multiplies a matrix of m columns by a vector of n numbers; the vector needs as many numbers as the matrix has columns",
        ),
        case(
            "an identity matrix that is not square",
            vec![edit(
                FILE,
                Some("  let I = the n × n identity matrix".to_string()),
                "  let I = the n × 2 identity matrix".to_string(),
            )],
            "the n × 2 identity matrix is not square; an identity matrix is n × n",
        ),
        case(
            "a column replaced by a vector of another length",
            vec![edit(
                FILE,
                Some("  let b be a vector of n real numbers".to_string()),
                "  let b be a vector of 2 real numbers".to_string(),
            )],
            "puts a vector of 2 numbers in a column of n entries",
        ),
        case(
            "a determinant of a matrix that is not square",
            vec![edit(
                FILE,
                Some(
                    "  let A be an n × n matrix over ℝ                                     (H2)\n  assume det(A)"
                        .to_string(),
                ),
                "  let A be an n × 2 matrix over ℝ                                     (H2)\n  assume det(A)"
                    .to_string(),
            )],
            "det(A) takes a square matrix, and this one is n × 2",
        ),
        case(
            "a sum of matrices of two sizes",
            vec![edit(
                FILE,
                Some("  let B be an n × m matrix over ℝ".to_string()),
                "  let B be an m × n matrix over ℝ".to_string(),
            )],
            "A + B joins a n × m matrix and a m × n one; a sum or difference of matrices needs one size",
        ),
        case(
            "a power of a matrix that is not square",
            vec![edit(
                FILE,
                Some(
                    "  let A be an n × n matrix over ℝ                                     (H3)\n  let B be an n × n matrix over ℝ                                     (H4)\n  assume B = A^k"
                        .to_string(),
                ),
                "  let A be an n × 2 matrix over ℝ                                     (H3)\n  let B be an n × n matrix over ℝ                                     (H4)\n  assume B = A^k"
                    .to_string(),
            )],
            "A^k takes a square matrix, and this one is n × 2",
        ),
        // `algebra` never reorders a product of matrices (`METHODS.md`,
        // Matrices).
        case(
            "a product of matrices reordered by algebra",
            vec![edit(
                ALGEBRA,
                Some(
                    "  then A · (t · B + C) − (t · A) · B = A · C + (A · B)^0 − the n × n identity matrix\n\n1.  A · (t · B + C) − (t · A) · B = A · C + (A · B)^0 − the n × n identity matrix"
                        .to_string(),
                ),
                "  then A · (t · B + C) − (t · A) · B = C · A + (A · B)^0 − the n × n identity matrix\n\n1.  A · (t · B + C) − (t · A) · B = C · A + (A · B)^0 − the n × n identity matrix"
                    .to_string(),
            )],
            "is not an identity, nor does it follow from what step 1 cites",
        ),
        case(
            "two matrices said to differ by algebra",
            vec![edit(
                ALGEBRA,
                Some(
                    "  assume s = t + 1                                                    (H5)\n  then s · X = t · X + X\n\n1.  s · X = t · X + X"
                        .to_string(),
                ),
                "  assume X ≠ t · X                                                    (H5)\n  then t · X ≠ X\n\n1.  t · X ≠ X"
                    .to_string(),
            )],
            "t · X ≠ X says two matrices differ, and algebra decides only equations between matrices",
        ),
        // A function is a term only as a member of a set of functions so
        // far (`SYNTAX.md`): an equation of two is refused where it is read.
        case(
            "an equation of two permutations",
            vec![edit(
                PERMUTATIONS,
                Some("  assume sgn(σ) = 1                                                   (H3)".to_string()),
                "  assume σ = σ                                                        (H3)".to_string(),
            )],
            "'σ = σ' puts the function σ where `_ = _` takes a term; a function stands as a term only as a member of a set of functions, so far",
        ),
        // {σ} holds functions, as a part of a set of them is written; a
        // set listing two is read nowhere yet.
        case(
            "two permutations listed",
            vec![edit(
                PERMUTATIONS,
                Some("  assume sgn(σ) = 1                                                   (H3)".to_string()),
                "  assume {σ, σ} ⊆ the permutations of {1, …, m}                       (H3)".to_string(),
            )],
            "'{σ, σ}' puts the function σ where `{_, _}` takes a term; a function stands as a term only as a member of a set of functions, so far",
        ),
        // sgn(σ) asks that σ is a permutation of the set a line says it
        // permutes; a map no line says permutes a set is not one.
        case(
            "the sign of a map no line says is a permutation",
            vec![edit(
                PERMUTATIONS,
                Some("  let σ ∈ the permutations of {1, …, m}                               (H2)".to_string()),
                "  let σ : {1, …, m} → {1, …, m}                                       (H2)".to_string(),
            )],
            "step 1 writes sgn(σ), which asks σ ∈ the permutations of @set1, and nothing it cites or requires says so",
        ),
        // A define of two arguments on {1, …, n} is a matrix by the define
        // itself; a step that does not cite it has nothing to build it from.
        case(
            "an entrywise matrix whose define is not cited",
            vec![edit(
                ENTRYWISE,
                Some("1.  E ∈ the n × n matrices over ℂ\n    membership, from D1".to_string()),
                "1.  E ∈ the n × n matrices over ℂ\n    membership".to_string(),
            )],
            "E ∈ the n × n matrices over ℂ is not built from what step 1 cites",
        ),
        // A function's value outside a sum is not said once (`READERS.md`):
        // algebra over F(k) asks for the line typing F's values.
        case(
            "algebra over a function's matrix value, its type not cited",
            vec![edit(
                "proofs/wiedijk/cayley-hamilton.proof",
                Some("t^(k + 1)·F(k))       algebra, from 7, 11.5.1".to_string()),
                "t^(k + 1)·F(k))       algebra, from 11.5.1".to_string(),
            )],
            "nothing says F(k) ∈ the n × n matrices over ℂ, which this step needs",
        ),
    ]
}
