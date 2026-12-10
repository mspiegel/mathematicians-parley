module

public import Lean.Parser.Command
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-!
# Matrices

A matrix is a Mathlib `Matrix` whose rows and columns are the page's own
numbers, `Finset.Icc 1 n` and `Finset.Icc 1 m`, and a vector a function on
`Finset.Icc 1 n`. Mathlib's matrix takes each index with a proof that it is
in range; the page writes A(i, j) with i and j alone. `entry A i j` is that
entry, and 0 off the matrix, as `x / 0` is 0: that i and j are in range is
the entry's condition, which the checker asks wherever an entry is written.
The same holds of a vector's `vectorEntry` and of `withColumn`, a column
replaced.
-/

public section

namespace LeanBridges.Matrices

variable {R : Type*}

/-- The entry of `A` in row `i` and column `j`; 0 off the matrix. -/
def entry [Zero R] {n m : ℤ} (A : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) R)
    (i j : ℤ) : R :=
  if h : i ∈ Finset.Icc 1 n ∧ j ∈ Finset.Icc 1 m then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- The entry of `b` numbered `i`; 0 off the vector. -/
def vectorEntry [Zero R] {n : ℤ} (b : ↥(Finset.Icc 1 n) → R) (i : ℤ) : R :=
  if h : i ∈ Finset.Icc 1 n then b ⟨i, h⟩ else 0

/-- `A` with its column `j` replaced by `b`; `A` itself for a `j` off the
matrix. -/
def withColumn {n m : ℤ} (A : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) R) (j : ℤ)
    (b : ↥(Finset.Icc 1 n) → R) : Matrix (Finset.Icc 1 n) (Finset.Icc 1 m) R :=
  if h : j ∈ Finset.Icc 1 m then A.updateCol ⟨j, h⟩ b else A

/-- `thm:stdlib/matrices/determinant-of-the-identity-with-a-column-replaced`:
the Cramer map of the identity is the identity (`Matrix.cramer_one`), and
its value at i is this determinant (`Matrix.cramer_apply`). -/
theorem determinant_of_the_identity_with_a_column_replaced (n : ℤ) (_h1 : 0 < n)
    (x : ↥(Finset.Icc (1 : ℤ) n) → ℝ) (i : ℤ) (h2 : i ∈ Finset.Icc (1 : ℤ) n) :
    Matrix.det (withColumn (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) i x)
      = vectorEntry x i := by
  unfold withColumn vectorEntry
  rw [dite_eq_left h2, dite_eq_left h2, ← Matrix.cramer_apply, Matrix.cramer_one]
  rfl

/-- `thm:stdlib/matrices/product-with-a-column-of-the-identity-replaced`:
column i of A times the identity with column i replaced by x is A·x, which
is b (`Matrix.mul_updateCol`). -/
theorem product_with_a_column_of_the_identity_replaced (n : ℤ) (_h1 : 0 < n)
    (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ)
    (x : ↥(Finset.Icc (1 : ℤ) n) → ℝ) (b : ↥(Finset.Icc (1 : ℤ) n) → ℝ) (i : ℤ)
    (h2 : i ∈ Finset.Icc (1 : ℤ) n) (h3 : Matrix.mulVec A x = b) :
    A * withColumn (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) i x
      = withColumn A i b := by
  unfold withColumn
  rw [dite_eq_left h2, dite_eq_left h2, Matrix.mul_updateCol, Matrix.mul_one, h3]

/-- The normalizer of an `algebra` step between matrices: products
distributed over sums and differences, numbers moved out of products,
products associated, the identity and the zero matrix dropped and a
numeral power written out, all by Mathlib's laws of the matrix product,
which hold at every size; then `module` settles the sum of products that
is left, its numbers as coefficients. -/
macro "matrix_expand" : tactic =>
  `(tactic| (simp -failIfUnchanged only [Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mul, pow_zero, pow_succ]; module))

end LeanBridges.Matrices
