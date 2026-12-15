module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Stdlib.Matrices.DeterminantOfALinearMatrix

/-! Written from tests/stdlib/matrices.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Matrices.ARealDeterminantOfALinearMatrix

theorem a_real_determinant_of_a_linear_matrix (m : ℤ) (hH1 : 0 < m) (P : Matrix (Finset.Icc (1 : ℤ) m) (Finset.Icc (1 : ℤ) m) ℝ) (Q : Matrix (Finset.Icc (1 : ℤ) m) (Finset.Icc (1 : ℤ) m) ℝ) :
    (∃ c : ℤ → ℝ, Set.MapsTo c (Set.Icc (0 : ℤ) m : Set ℤ) (Set.univ : Set ℝ) ∧ (∀ t : ℝ, Matrix.det (t • P - Q) = (∑ k ∈ Finset.Icc (0 : ℤ) m, (c k * t ^ k.toNat : ℝ)))) := by
  -- 1. thm:determinant-of-a-linear-matrix
  exact (Parley.Stdlib.Matrices.DeterminantOfALinearMatrix.determinant_of_a_linear_matrix (m := m) hH1 (P := P) (Q := Q))

end Parley.Tests.Stdlib.Matrices.ARealDeterminantOfALinearMatrix
