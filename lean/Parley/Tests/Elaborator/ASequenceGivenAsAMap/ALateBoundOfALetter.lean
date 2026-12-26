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
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Stdlib.Sequences.LimitAtMost

/-! Written from tests/elaborator/a-sequence-given-as-a-map.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASequenceGivenAsAMap.ALateBoundOfALetter

theorem a_late_bound_of_a_letter (y : ℤ → ℝ) (L : ℝ) (hH3 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (y n - L) < ε))) (hH4 : ∀ i : ℤ, 0 < i → i ≥ 1 → y i ≤ 1) :
    L ≤ 1 := by
  -- 1. thm:limit-at-most x := y, B := 1, N := 1, from H3, H4
  exact (Parley.Stdlib.Sequences.LimitAtMost.limit_at_most (x := y) (L := L) hH3 (B := (1 : ℝ)) (N := (1 : ℤ)) (by norm_num) hH4)

end Parley.Tests.Elaborator.ASequenceGivenAsAMap.ALateBoundOfALetter
