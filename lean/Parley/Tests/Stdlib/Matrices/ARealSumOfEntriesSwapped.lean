module

public import Matrices
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Matrices

/-! Written from tests/stdlib/matrices.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Matrices.ARealSumOfEntriesSwapped

theorem a_real_sum_of_entries_swapped (n : ℤ) (hH1 : 0 < n) (m : ℤ) (hH2 : 0 < m) (A : Matrix (Finset.Icc (1 : ℤ) n) (Finset.Icc (1 : ℤ) m) ℝ) :
    (∑ i ∈ Finset.Icc (1 : ℤ) n, (∑ j ∈ Finset.Icc (1 : ℤ) m, (LeanBridges.Matrices.entry A i j : ℝ) : ℝ)) = (∑ j ∈ Finset.Icc (1 : ℤ) m, (∑ i ∈ Finset.Icc (1 : ℤ) n, (LeanBridges.Matrices.entry A i j : ℝ) : ℝ)) := by
  -- 1. mun:sum-of-entries-swapped
  exact (Parley.Items.Stdlib.Matrices.mun_sum_of_entries_swapped (n := n) hH1 (m := m) hH2 (A := A))

end Parley.Tests.Stdlib.Matrices.ARealSumOfEntriesSwapped
