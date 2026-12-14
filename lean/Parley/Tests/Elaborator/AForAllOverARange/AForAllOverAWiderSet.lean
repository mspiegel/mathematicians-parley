module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Sums

/-! Written from tests/elaborator/a-for-all-over-a-range.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AForAllOverARange.AForAllOverAWiderSet

theorem a_for_all_over_a_wider_set (k : ℤ) (hH1 : 0 < k) (F : ℤ → ℤ) (hD1 : F 0 = (0 : ℤ) ∧ (∀ i : ℤ, 0 ≤ i → F (i + 1) = F i + 1)) :
    (∑ j ∈ Finset.Icc (1 : ℤ) (k + 1), (F j ^ 2 : ℤ)) = (∑ j ∈ Finset.Icc (1 : ℤ) k, (F j ^ 2 : ℤ)) + F (k + 1) ^ 2 := by
  -- 1. mun:sum-extended a := 1, n := k, from H2
  have r34_1 : k ≥ 1 := by linarith only [hH1]
  exact (Parley.Items.Stdlib.Sums.mun_sum_extended (t := (fun j : ℤ => F j ^ 2)) (a := (1 : ℤ)) (n := k) r34_1)

end Parley.Tests.Elaborator.AForAllOverARange.AForAllOverAWiderSet
