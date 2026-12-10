module

public import Matrices
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Matrices

/-! Written from proofs/wiedijk/cramer.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Cramer.Cramer

theorem cramer (n : ℤ) (hH1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (x : ↥(Finset.Icc (1 : ℤ) n) → ℝ) (b : ↥(Finset.Icc (1 : ℤ) n) → ℝ) (hH5 : Matrix.det A ≠ 0) (hH6 : Matrix.mulVec A x = b) (i : ℤ) (hH7 : i ∈ Finset.Icc (1 : ℤ) n) :
    LeanBridges.Matrices.vectorEntry x i = Matrix.det (LeanBridges.Matrices.withColumn A i b) / Matrix.det A := by
  -- 1. thm:product-with-a-column-of-the-identity-replaced, from H6, H7
  have s1 : A * LeanBridges.Matrices.withColumn (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) i x = LeanBridges.Matrices.withColumn A i b := by exact (Parley.Items.Stdlib.Matrices.thm_product_with_a_column_of_the_identity_replaced (n := n) hH1 (A := A) (x := x) (b := b) (i := i) hH7 hH6)
  -- 2. thm:determinant-of-the-identity-with-a-column-replaced, from H7
  have s2 : Matrix.det (LeanBridges.Matrices.withColumn (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) i x) = LeanBridges.Matrices.vectorEntry x i := by exact (Parley.Items.Stdlib.Matrices.thm_determinant_of_the_identity_with_a_column_replaced (n := n) hH1 (x := x) (i := i) hH7)
  -- 3. calculation
  have s3 : Matrix.det (LeanBridges.Matrices.withColumn A i b) = Matrix.det A * LeanBridges.Matrices.vectorEntry x i := by
    calc Matrix.det (LeanBridges.Matrices.withColumn A i b) = Matrix.det (A * LeanBridges.Matrices.withColumn (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) i x) := congrArg (fun t : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ => Matrix.det t) s1.symm
      _ = Matrix.det A * Matrix.det (LeanBridges.Matrices.withColumn (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) i x) := by exact (Parley.Items.Stdlib.Matrices.thm_determinant_of_a_product (n := n) hH1 (A := A) (B := LeanBridges.Matrices.withColumn (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) i x))
      _ = Matrix.det A * LeanBridges.Matrices.vectorEntry x i := congrArg (fun t : ℝ => Matrix.det A * t) s2
  -- 4. algebra, from H5, 3
  have hz1 : Matrix.det A ≠ 0 := hH5; linear_combination (norm := (field)) ((-1) / ((Matrix.det A))) * s3

end Parley.Proofs.Wiedijk.Cramer.Cramer
