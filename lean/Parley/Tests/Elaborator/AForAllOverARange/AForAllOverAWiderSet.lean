module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Sums

/-! Written from tests/elaborator/a-for-all-over-a-range.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AForAllOverARange.AForAllOverAWiderSet

theorem a_for_all_over_a_wider_set (k : ℤ) (hH1 : 0 < k) (x : ℝ) (hH4 : x ≠ 0) :
    (∑ j ∈ Finset.Icc (1 : ℤ) (k + 1), ((j : ℝ) / x : ℝ)) = (∑ j ∈ Finset.Icc (1 : ℤ) k, ((j : ℝ) / x : ℝ)) + ((k : ℝ) + 1) / x := by
  -- 1. mun:sum-extended a := 1, n := k, from H3
  have r32_1 : k ≥ 1 := by linarith only [hH1]
  have r32_2 : x ≠ 0 := by exact hH4
  have hI : (∑ b ∈ Finset.Icc (1 : ℤ) (k + 1), ((b : ℝ) / x : ℝ)) = (∑ b ∈ Finset.Icc (1 : ℤ) k, ((b : ℝ) / x : ℝ)) + ((k : ℝ) + 1) / x := by (have h := ((Parley.Items.Stdlib.Sums.mun_sum_extended (t := (fun j : ℤ => (j : ℝ) / x)) (a := (1 : ℤ)) (n := k) r32_1)); push_cast at h ⊢; exact h)
  exact hI

end Parley.Tests.Elaborator.AForAllOverARange.AForAllOverAWiderSet
