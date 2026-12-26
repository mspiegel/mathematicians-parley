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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Functions
public import Parley.Stdlib.Sequences.MonotoneLimit

/-! Written from tests/elaborator/a-limit-obtained-of-a-map.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALimitObtainedOfAMap.ALimitObtainedOfAMap

theorem a_limit_obtained_of_a_map (hH1 : ∀ n : ℤ, 0 < n → 1 / (n : ℚ) ≤ 1 / ((n : ℚ) + 1)) (hH2 : ∀ n : ℤ, 0 < n → 1 / (n : ℚ) ≤ 1) :
    (∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (1 / (a : ℝ) - L) < ε))) := by
  -- 1. thm:monotone-limit x := (n ∈ ℕ ↦ u(n)), B := 1, from H1, H2
  have s1 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (1 / (a : ℝ) - L) < ε)) := by exact (Parley.Stdlib.Sequences.MonotoneLimit.monotone_limit (x := (fun n : ℤ => 1 / (n : ℝ))) (by intro n h_n; exact by have hyp := (Rat.cast_le (K := ℝ)).mpr (hH1 n h_n); simp only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_intCast] at hyp; push_cast at hyp ⊢; exact hyp) (B := (1 : ℝ)) (by intro n h_n; exact by have hyp := (Rat.cast_le (K := ℝ)).mpr (hH2 n h_n); simp only [Rat.cast_div, Rat.cast_one, Rat.cast_intCast] at hyp; push_cast at hyp ⊢; exact hyp))
  -- 2. obtain L from line 1
  obtain ⟨L, s2⟩ := s1
  -- 3. exhibit, from 2
  exact ⟨L, s2⟩

end Parley.Tests.Elaborator.ALimitObtainedOfAMap.ALimitObtainedOfAMap
