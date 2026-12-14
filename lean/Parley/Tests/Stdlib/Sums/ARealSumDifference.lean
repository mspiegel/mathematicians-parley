module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Sums

/-! Written from tests/stdlib/sums.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Sums.ARealSumDifference

theorem a_real_sum_difference (a : ℤ) (b : ℤ) (t : ℤ → ℝ) (u : ℤ → ℝ) :
    (∑ k ∈ Finset.Icc a b, (t k - u k : ℝ)) = (∑ k ∈ Finset.Icc a b, (t k : ℝ)) - (∑ k ∈ Finset.Icc a b, (u k : ℝ)) := by
  -- 1. mun:sum-difference
  exact (Parley.Items.Stdlib.Sums.mun_sum_difference (t := t) (u := u) (a := a) (b := b))

end Parley.Tests.Stdlib.Sums.ARealSumDifference
