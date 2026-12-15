module

public import Matrices
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Matrices

/-! Written from tests/stdlib/matrices.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Matrices.ADeterminantOfTheIdentityWithAColumnReplaced

theorem a_determinant_of_the_identity_with_a_column_replaced (n : ℤ) (hH1 : 0 < n) (x : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) 1) ℝ) (i : ℤ) (hH3 : i ∈ Finset.Icc (1 : ℤ) n) :
    Matrix.det (LeanBridges.Matrices.withColumn (1 : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) n) ℝ) i x) = LeanBridges.Matrices.entry x i 1 := by
  -- 1. thm:determinant-of-the-identity-with-a-column-replaced, from H3
  exact (Parley.Items.Stdlib.Matrices.thm_determinant_of_the_identity_with_a_column_replaced (n := n) hH1 (x := x) (i := i) hH3)

end Parley.Tests.Stdlib.Matrices.ADeterminantOfTheIdentityWithAColumnReplaced
