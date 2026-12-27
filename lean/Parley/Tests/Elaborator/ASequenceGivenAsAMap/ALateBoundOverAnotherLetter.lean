module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Init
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
public import Parley.Items.Stdlib.Functions
public import Parley.Stdlib.Sequences.LimitAtMost

/-! Written from tests/elaborator/a-sequence-given-as-a-map.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASequenceGivenAsAMap.ALateBoundOverAnotherLetter

theorem a_late_bound_over_another_letter (L : ℝ) (hH2 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (1 / (a : ℝ) - L) < ε))) (hH3 : ∀ i : ℤ, 0 < i → i ≥ 1 → 1 / (i : ℚ) ≤ 1) :
    L ≤ 1 := by
  -- 1. thm:limit-at-most x := (n ∈ ℕ ↦ u(n)), B := 1, N := 1, from H2, H3
  exact (Parley.Stdlib.Sequences.LimitAtMost.limit_at_most (x := (fun n : ℤ => 1 / (n : ℝ))) (L := L) hH2 (B := (1 : ℝ)) (N := (1 : ℤ)) (by norm_num) (by intro n h_n h_3; exact by have hyp := (Rat.cast_le (K := ℝ)).mpr (hH3 n h_n h_3); simp only [Rat.cast_div, Rat.cast_one, Rat.cast_intCast] at hyp; push_cast at hyp ⊢; exact hyp))

end Parley.Tests.Elaborator.ASequenceGivenAsAMap.ALateBoundOverAnotherLetter
