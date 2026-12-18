//! The planted cases about matrices, vectors and permutations: sizes that
//! do not fit, entries whose indices nothing puts in range, and a function
//! used as a term where nothing supports it.

use super::*;

const FILE: &str = "tests/notations/matrices.proof";

const ALGEBRA: &str = "tests/elaborator/matrix-algebra.proof";

const PERMUTATIONS: &str = "tests/notations/permutations.proof";

const ENTRYWISE: &str = "tests/elaborator/an-entrywise-matrix.proof";

const MEMBERSHIP: &str = "tests/elaborator/matrix-membership.proof";

const RECTANGULAR: &str = "tests/elaborator/rectangular-matrices.proof";

const VECTORS: &str = "tests/notations/vectors.proof";

const VECTOR_ALGEBRA: &str = "tests/elaborator/vectors.proof";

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
            "step 1 writes A(i, i), which asks i ∈ {1, …, n}, and nothing it cites or requires says so",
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
                Some(
                    "  let B be an n × m matrix over ℝ                                     (H4)\n  let C"
                        .to_string(),
                ),
                "  let B be an m × n matrix over ℝ                                     (H4)\n  let C"
                    .to_string(),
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
        // A theorem with no matrix letter has its sizes checked too: the
        // identity carries its own.
        case(
            "an identity matrix that is not square, in a theorem with no matrix letter",
            vec![edit(
                FILE,
                Some(
                    "  let A be an n × n matrix over ℝ                                     (H2)\n  assume det(A) = 2"
                        .to_string(),
                ),
                "  assume det(the n × 2 identity matrix) = 2".to_string(),
            )],
            "the n × 2 identity matrix is not square; an identity matrix is n × n",
        ),
        // A function's values have the size of the set it maps into, with
        // no matrix letter in the theorem.
        case(
            "a function's matrix value put in a set of another size",
            vec![edit(
                MEMBERSHIP,
                Some(
                    "  let B : {0, …, n} → the n × n matrices over ℂ                       (H2)"
                        .to_string(),
                ),
                "  let B : {0, …, n} → the n × 2 matrices over ℂ                       (H2)"
                    .to_string(),
            )],
            "B(k) ∈ the n × n matrices over ℂ says a n × 2 matrix is one of the n × n matrices over ℂ",
        ),
        // Lean types a matrix by its size, so an equation across two sizes
        // has no reading there (`SYNTAX.md`).
        case(
            "matrices of two sizes said equal",
            vec![edit(
                FILE,
                Some(
                    "  let A be an n × m matrix over ℝ                                     (H3)\n  let O"
                        .to_string(),
                ),
                "  let A be an m × n matrix over ℝ                                     (H3)\n  let O"
                    .to_string(),
            )],
            "A = O equates a m × n matrix and a n × m matrix; two matrices or vectors are equal only at one size",
        ),
        case(
            "vectors of two lengths said equal",
            vec![edit(
                FILE,
                Some(
                    "  let b be a vector of n complex numbers                              (H5)"
                        .to_string(),
                ),
                "  let b be a vector of m complex numbers                              (H5)"
                    .to_string(),
            )],
            "equates a vector of m numbers and a vector of n numbers",
        ),
        case(
            "a matrix said to be in a set of matrices of another size",
            vec![edit(
                FILE,
                Some("  assume C = A + B − A".to_string()),
                "  assume C ∈ the m × n matrices over ℝ".to_string(),
            )],
            "C ∈ the m × n matrices over ℝ says a n × m matrix is one of the m × n matrices over ℝ",
        ),
        case(
            "an adjugate of a matrix that is not square",
            vec![edit(
                FILE,
                Some(
                    "  let A be an n × n matrix over ℂ                                     (H2)\n  let B be an n × n matrix over ℂ                                     (H3)\n  assume B = adj(A)"
                        .to_string(),
                ),
                "  let A be an n × 2 matrix over ℂ                                     (H2)\n  let B be an n × n matrix over ℂ                                     (H3)\n  assume B = adj(A)"
                    .to_string(),
            )],
            "adj(A) takes a square matrix, and this one is n × 2",
        ),
        case(
            "a column replaced in a matrix that is not square",
            vec![
                edit(
                    FILE,
                    Some(
                        "  let A be an n × n matrix over ℝ                                     (H2)\n  let b be a vector of n real numbers"
                            .to_string(),
                    ),
                    "  let A be an n × 2 matrix over ℝ                                     (H2)\n  let b be a vector of n real numbers"
                        .to_string(),
                ),
                edit(
                    FILE,
                    Some("  assume det(I with column i replaced by b) = det(A)".to_string()),
                    "  assume det(A with column i replaced by b) = det(A)".to_string(),
                ),
            ],
            "A with column i replaced by b takes a square matrix, and this one is n × 2",
        ),
        // set.mm sums matrices in the ring of square ones (`matrix-sigma`).
        case(
            "a sum of matrices that are not square",
            vec![edit(
                ALGEBRA,
                Some(
                    "  let B : {0, …, n} → the n × n matrices over ℂ                       (H4)"
                        .to_string(),
                ),
                "  let B : {0, …, n} → the n × 2 matrices over ℂ                       (H4)"
                    .to_string(),
            )],
            "Σ(k = 0 to n) B(k) takes a square matrix, and this one is n × 2",
        ),
        // A matrix's power is to an exponent in ℕ₀, a condition the step
        // writing it asks.
        case(
            "a matrix to a negative power",
            vec![edit(
                ALGEBRA,
                Some(
                    "  then A · (t · B + C) − (t · A) · B = A · C + (A · B)^0 − the n × n identity matrix\n\n1.  A · (t · B + C) − (t · A) · B = A · C + (A · B)^0 − the n × n identity matrix"
                        .to_string(),
                ),
                "  then A · (t · B + C) − (t · A) · B = A · C + (A · B)^(−1) − the n × n identity matrix\n\n1.  A · (t · B + C) − (t · A) · B = A · C + (A · B)^(−1) − the n × n identity matrix"
                    .to_string(),
            )],
            "which asks −1 ∈ ℕ₀, and nothing it cites or requires says so",
        ),
        case(
            "a matrix by cases of two sizes",
            vec![edit(
                MEMBERSHIP,
                Some("             the n × n zero matrix    otherwise".to_string()),
                "             the n × 2 zero matrix    otherwise".to_string(),
            )],
            "is a matrix of one size in one case and of another in another",
        ),
        // A row and a column removed are rows and columns the matrix has.
        case(
            "a row removed that the matrix does not have",
            vec![edit(
                FILE,
                Some("1.  det(A with row i and column j removed) + 1 = 3".to_string()),
                "1.  det(A with row 0 and column j removed) + 1 = 3".to_string(),
            )],
            "which asks 0 ∈ {1, …, n}",
        ),
        // A requires line's terms fit as a step's do.
        case(
            "a product whose sizes do not fit, in a requires line",
            vec![edit(
                FILE,
                Some("    restate H7".to_string()),
                "    restate H7\n    requires B·A ∈ the m × m matrices over ℝ: membership".to_string(),
            )],
            "B · A multiplies a matrix of p columns by one of n rows",
        ),
        case(
            "matrices compared by size",
            vec![edit(
                FILE,
                Some("  assume A = O".to_string()),
                "  assume A ≤ O".to_string(),
            )],
            "A is a matrix, and `_ ≤ _` wants a number",
        ),
        case(
            "a product said to be square when it is not",
            vec![edit(
                RECTANGULAR,
                Some(
                    "  then A·C ∈ the n × n matrices over ℝ\n\n1.  A·C ∈ the n × n matrices over ℝ"
                        .to_string(),
                ),
                "  then A·C ∈ the m × m matrices over ℝ\n\n1.  A·C ∈ the m × m matrices over ℝ"
                    .to_string(),
            )],
            "A · C ∈ the m × m matrices over ℝ says a n × n matrix is one of the m × m matrices over ℝ",
        ),
        // A complex matrix is not a real one by its let line.
        case(
            "a complex matrix said by membership to be real",
            vec![edit(
                MEMBERSHIP,
                Some(
                    "  then A ∈ the n × n matrices over ℂ\n\n1.  A ∈ the n × n matrices over ℂ"
                        .to_string(),
                ),
                "  then A ∈ the n × n matrices over ℝ\n\n1.  A ∈ the n × n matrices over ℝ"
                    .to_string(),
            )],
            "A ∈ the n × n matrices over ℝ is not built from what step 1 cites",
        ),
        // An inverse asks det(A) ≠ 0 of the line writing it.
        case(
            "an inverse with nothing saying its determinant is not 0",
            vec![edit(
                FILE,
                Some("    algebra, from H4, H5".to_string()),
                "    algebra, from H5".to_string(),
            )],
            "step 1 writes A⁻¹, which asks det(A) ≠ 0, and nothing it cites or requires says so",
        ),
        case(
            "an inverse of a matrix that is not square",
            vec![edit(
                FILE,
                Some(
                    "  let A be an n × n matrix over ℂ                                     (H2)\n  let B be an n × n matrix over ℂ                                     (H3)\n  assume det(A) ≠ 0"
                        .to_string(),
                ),
                "  let A be an n × 2 matrix over ℂ                                     (H2)\n  let B be an n × n matrix over ℂ                                     (H3)\n  assume n ≠ 0"
                    .to_string(),
            )],
            "A⁻¹ takes a square matrix, and this one is n × 2",
        ),
        case(
            "a trace of a matrix that is not square",
            vec![edit(
                FILE,
                Some(
                    "  let A be an n × n matrix over ℝ                                     (H2)\n  assume tr(A) = 2"
                        .to_string(),
                ),
                "  let A be an n × 2 matrix over ℝ                                     (H2)\n  assume tr(A) = 2"
                    .to_string(),
            )],
            "tr(A) takes a square matrix, and this one is n × 2",
        ),
        // Aᵀ of an n × m matrix is m × n.
        case(
            "a transpose equated with a matrix of its own size",
            vec![edit(
                FILE,
                Some(
                    "  let B be an m × n matrix over ℝ                                     (H4)\n  assume B = Aᵀ"
                        .to_string(),
                ),
                "  let B be an n × m matrix over ℝ                                     (H4)\n  assume B = Aᵀ"
                    .to_string(),
            )],
            "equates a n × m matrix and a m × n matrix",
        ),
        // A size is in ℕ (`SYNTAX.md`): a minor of an n × n matrix is
        // (n − 1) × (n − 1), which asks n ≥ 2 of each line writing it.
        case(
            "a minor where no line says the matrix has two rows",
            vec![edit(
                FILE,
                Some("    algebra, from H6\n    requires n ≥ 2: from H5".to_string()),
                "    algebra, from H6".to_string(),
            )],
            "step 1 writes A with row i and column j removed, which asks i ∈ {1, …, n} and j ∈ {1, …, n} and n ≥ 2, and nothing it cites or requires says so",
        ),
        // A letter size is put in ℕ by its own `let` line; ℕ₀ holds 0.
        case(
            "a size whose letter is in ℕ₀",
            vec![edit(
                FILE,
                Some(
                    "  let n ∈ ℕ                                                           (H1)\n  let m ∈ ℕ                                                           (H2)\n  let A be an n + 1 × m + 1 matrix over ℝ"
                        .to_string(),
                ),
                "  let n ∈ ℕ₀                                                          (H1)\n  let m ∈ ℕ                                                           (H2)\n  let A be an n + 1 × m + 1 matrix over ℝ"
                    .to_string(),
            )],
            "the n × m matrices over ℝ has a size of n, and no `let` line puts n in ℕ; a size is at least 1, so its letter is introduced with `let n ∈ ℕ`",
        ),
        // A size written as a term on a `let` line is one the membership
        // rule puts in ℕ, n + 1, and not n − 1, which nothing above shows.
        case(
            "a size on a let line that nothing puts in ℕ",
            vec![edit(
                FILE,
                Some("  let B be an n × m matrix over ℝ                                     (H4)\n  let i ∈ {1, …, n + 1}".to_string()),
                "  let B be an n − 1 × m matrix over ℝ                                 (H4)\n  let i ∈ {1, …, n + 1}".to_string(),
            )],
            "the n − 1 × m matrices over ℝ has a size of n − 1, and a `let` line's sizes are letters in ℕ and numerals, or built from them by + and ·: a size is at least 1",
        ),
        // A size written as a term in a claim is the condition of the set
        // of matrices writing it, shown per line as a minor's n ≥ 2 is.
        case(
            "a size in a claim that nothing puts in ℕ",
            vec![edit(
                MEMBERSHIP,
                Some("    membership, from 1, 2\n".to_string()),
                "    membership\n".to_string(),
            )],
            "step 3 writes the n − 1 × m − 1 matrices over ℝ, which asks n − 1 ∈ ℕ and m − 1 ∈ ℕ, and nothing it cites or requires says so",
        ),
        // A record's statement is held to the condition of each size it
        // writes, as a page's line is.
        case(
            "a record writing a minor with no line saying n ≥ 2",
            vec![edit(
                "corpus/stdlib/matrices.records",
                Some(
                    "  assume n ≥ 2                                                        (H7)\n  then        (c·X − Y)"
                        .to_string(),
                ),
                "  then        (c·X − Y)".to_string(),
            )],
            "mundane theorem minor-of-a-combination: it writes X with row i and column j removed, which asks n ≥ 2, and no `assume` line of the record or \"if\" of the line says so",
        ),
        // The dot product is of real vectors, for now (`SYNTAX.md`).
        case(
            "a dot product of complex vectors",
            vec![edit(
                VECTORS,
                Some(
                    "  let x be a vector of n real numbers                                 (H2)\n  let y be a vector of n real numbers                                 (H3)\n  assume x·y = 2"
                        .to_string(),
                ),
                "  let x be a vector of n complex numbers                              (H2)\n  let y be a vector of n complex numbers                              (H3)\n  assume x·y = 2"
                    .to_string(),
            )],
            "x · y takes the dot product of complex vectors; the dot product is of real vectors",
        ),
        case(
            "a dot product of vectors of two lengths",
            vec![edit(
                VECTORS,
                Some(
                    "  let y be a vector of n real numbers                                 (H3)\n  assume x·y = 2"
                        .to_string(),
                ),
                "  let y be a vector of n + 1 real numbers                             (H3)\n  assume x·y = 2"
                    .to_string(),
            )],
            "x · y takes the dot product of a vector of n numbers and a vector of n + 1 numbers; a dot product is of two vectors of one length",
        ),
        // No reading of the dot fits a vector times a square matrix: the
        // textbook's xA is xᵀ·A.
        case(
            "a vector times a square matrix",
            vec![edit(
                VECTORS,
                Some(
                    "  let A be an n × m matrix over ℝ                                     (H3)\n  let x be a vector of n real numbers                                 (H4)\n  let R be a 1 × m matrix over ℝ                                      (H5)\n  assume R = xᵀ·A "
                        .to_string(),
                ),
                "  let A be an n × n matrix over ℝ                                     (H3)\n  let x be a vector of n real numbers                                 (H4)\n  let R be a 1 × m matrix over ℝ                                      (H5)\n  assume R = x·A "
                    .to_string(),
            )],
            "'R = x·A' has no reading: `_ · _` of a vector and a matrix is none of dot-product, matrix-product",
        ),
        // Nothing is divided by a matrix or a vector, and a number is not
        // divided by one: the inverse is A⁻¹.
        case(
            "a matrix divided by a matrix",
            vec![edit(
                VECTOR_ALGEBRA,
                Some("  then A/c = (1/c)·A\n\n1.  A/c = (1/c)·A".to_string()),
                "  then A/A = (1/c)·A\n\n1.  A/A = (1/c)·A".to_string(),
            )],
            "'A/A = (1/c)·A': A is a matrix, and `_ / _` wants a number",
        ),
        case(
            "a number divided by a vector",
            vec![edit(
                VECTOR_ALGEBRA,
                Some("  then c·(x/c) = x\n\n1.  c·(x/c) = x".to_string()),
                "  then c·(c/x) = x\n\n1.  c·(c/x) = x".to_string(),
            )],
            "'c·(c/x) = x': x is a vector, and `_ / _` wants a number",
        ),
        // A/c is (1/c)·A, and like any quotient it shows c ≠ 0.
        case(
            "a matrix divided by a number no line says is not 0",
            vec![edit(
                VECTOR_ALGEBRA,
                Some("1.  A/c = (1/c)·A\n    algebra, from H5".to_string()),
                "1.  A/c = (1/c)·A\n    algebra".to_string(),
            )],
            "step 1 writes A / c, which asks c ≠ 0, and nothing it cites or requires says so",
        ),
        // One `algebra` step multiplies at most one cited equation by a
        // term, so two equations of vectors taken into numbers are two
        // steps.
        case(
            "two equations of vectors taken into numbers in one step",
            vec![edit(
                VECTOR_ALGEBRA,
                Some(
                    "1.  xᵀ·x = xᵀ·y\n    algebra, from H6\n\n2.  uᵀ·u = uᵀ·v\n    algebra, from H7\n\n3.  xᵀ·x + uᵀ·u = xᵀ·y + uᵀ·v\n    algebra, from 1, 2"
                        .to_string(),
                ),
                "1.  xᵀ·x + uᵀ·u = xᵀ·y + uᵀ·v\n    algebra, from H6, H7".to_string(),
            )],
            "xᵀ·x + uᵀ·u = xᵀ·y + uᵀ·v is not an identity, nor does it follow from what step 1 cites, added and subtracted with at most one equation multiplied by a term",
        ),
        // A claim of numbers that follows from the cited equations of
        // numbers alone uses nothing an equation of vectors it cites says.
        case(
            "an equation of vectors cited by a step that does not need it",
            vec![edit(
                VECTOR_ALGEBRA,
                Some(
                    "  then xᵀ·x + c = xᵀ·y + 2\n\n1.  xᵀ·x + c = xᵀ·y + 2\n    algebra, from H5, H6"
                        .to_string(),
                ),
                "  then xᵀ·x + c = xᵀ·x + 2\n\n1.  xᵀ·x + c = xᵀ·x + 2\n    algebra, from H5, H6"
                    .to_string(),
            )],
            "step 1 cites H5 and uses nothing it says",
        ),
        // A 1 × 1 matrix and a vector of one number are numbers, and
        // declared as numbers.
        case(
            "a let line declaring a 1 × 1 matrix",
            vec![edit(
                FILE,
                Some("  let A be a 2 × 3 matrix over ℝ".to_string()),
                "  let A be a 1 × 1 matrix over ℝ".to_string(),
            )],
            "A ∈ the 1 × 1 matrices over ℝ declares a 1 × 1 matrix, which is a number: write `let A ∈ ℝ`",
        ),
        case(
            "a let line declaring a vector of one number",
            vec![edit(
                VECTORS,
                Some(
                    "  let w be a vector of n real numbers                                 (H3)\n  assume w = −x"
                        .to_string(),
                ),
                "  let w be a vector of 1 real number                                  (H3)\n  assume w = −x"
                    .to_string(),
            )],
            "w ∈ the vectors of 1 real numbers declares a vector of 1 number, which is a number: write `let w ∈ ℝ`",
        ),
        // A matrix has at least one row and one column.
        case(
            "a matrix of no rows",
            vec![edit(
                VECTORS,
                Some(
                    "  let R be a 1 × n matrix over ℝ                                      (H3)"
                        .to_string(),
                ),
                "  let R be a 0 × n matrix over ℝ                                      (H3)"
                    .to_string(),
            )],
            "the 0 × n matrices over ℝ has a size of 0; a matrix has at least one row and one column",
        ),
        case(
            "a sum of a vector and a matrix of another size",
            vec![edit(
                VECTOR_ALGEBRA,
                Some("  then A·x = A·y\n\n1.  A·x = A·y".to_string()),
                "  then A·x = A + y\n\n1.  A·x = A + y".to_string(),
            )],
            "A + y joins a n × m matrix and a m × 1 one; a sum or difference of matrices needs one size",
        ),
        // g(j) + 0 ∈ ℤ puts g(j) in F's domain for the matrix membership
        // rule only with + 0 dropped, which asks that g(j) be a number.
        case(
            "a matrix membership met by a line with an identity element dropped, of a value in no number system",
            vec![edit(
                "proofs/wiedijk/a-matrix-rule-drops-zero.proof",
                None,
                "import mundane theorem    stdlib/matrices/matrix-sum-last\n\ntheorem a-matrix-rule-drops-zero\n  let n ∈ ℕ                                                           (H1)\n  let A be an n × n matrix over ℂ                                     (H2)\n  let B be a set                                                      (H3)\n  let g : ℤ → B                                                       (H4)\n  let j ∈ ℤ                                                           (H5)\n  assume g(j) + 0 ∈ ℤ                                                 (H6)\n  let F(k) = k·A, for k ∈ ℤ                                           (D1)\n         reads k times A\n  then Σ(k = 0 to n) k·F(g(j)) = Σ(k = 0 to n − 1) k·F(g(j)) + n·F(g(j))\n\n1.  For all m ∈ ℤ, F(m) ∈ the n × n matrices over ℂ.\n    proof\n    let m ∈ ℤ                                                         (K1)\n\n    1.1.  F(m) ∈ the n × n matrices over ℂ\n          membership, from D1\n\n2.  Σ(k = 0 to n) k·F(g(j)) = Σ(k = 0 to n − 1) k·F(g(j)) + n·F(g(j))\n    mun:matrix-sum-last d := n, from H6, 1\n".to_string(),
            )],
            "step 2 drops an identity element, and nothing says g(j) is a number; a requires line says it",
        ),
    ]
}
