module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Stdlib.Sequences.LimitDifference

/-! Written from tests/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Sequences.ADifferenceOfLimits

theorem a_difference_of_limits (u : ℤ → ℝ) (v : ℤ → ℝ) (P : ℝ) (hH4 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u n - P) < ε))) (hH5 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (v n - 2) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (u n - v n - (P - 2)) < ε))) := by
  -- 1. thm:limit-difference a := u, b := v, L := P, M := 2, from H4, H5
  exact (Parley.Stdlib.Sequences.LimitDifference.limit_difference (a := u) (b := v) (L := P) (M := (2 : ℝ)) hH4 hH5)

end Parley.Tests.Stdlib.Sequences.ADifferenceOfLimits
