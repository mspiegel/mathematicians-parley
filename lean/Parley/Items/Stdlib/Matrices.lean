module

public import Matrices
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity.Basic

/-! Written from corpus/stdlib/matrices.records by parley build lean. -/

public section

namespace Parley.Items.Stdlib.Matrices

theorem thm_determinant_of_a_product (n : ℤ) (h1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (B : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) :
    Matrix.det (A * B) = Matrix.det A * Matrix.det B :=
  Matrix.det_mul A B

theorem thm_determinant_of_the_identity_with_a_column_replaced (n : ℤ) (h1 : 0 < n) (x : ↥(Finset.Icc (1 : ℤ) n) → ℝ) (i : ℤ) (h2 : i ∈ Finset.Icc (1 : ℤ) n) :
    Matrix.det (LeanBridges.Matrices.withColumn (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) i x) = LeanBridges.Matrices.vectorEntry x i :=
  LeanBridges.Matrices.determinant_of_the_identity_with_a_column_replaced n h1 x i h2

theorem thm_product_with_a_column_of_the_identity_replaced (n : ℤ) (h1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) (x : ↥(Finset.Icc (1 : ℤ) n) → ℝ) (b : ↥(Finset.Icc (1 : ℤ) n) → ℝ) (i : ℤ) (h2 : i ∈ Finset.Icc (1 : ℤ) n) (h3 : Matrix.mulVec A x = b) :
    A * LeanBridges.Matrices.withColumn (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) i x = LeanBridges.Matrices.withColumn A i b :=
  LeanBridges.Matrices.product_with_a_column_of_the_identity_replaced n h1 A x b i h2 h3

theorem thm_product_with_the_adjugate (n : ℤ) (h1 : 0 < n) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) :
    A * Matrix.adjugate A = Matrix.det A • (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℂ) :=
  Matrix.mul_adjugate A

end Parley.Items.Stdlib.Matrices
