module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/an-interval-between-bound-letters.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnIntervalBetweenBoundLetters.EndsBoundAround

theorem ends_bound_around (f : ℝ → ℝ) (hH2 : ∀ u : ℝ, ∀ v : ℝ, u ≤ v ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ 1) → f v ≤ f u) (a : ℝ) (hH4 : ∀ w ∈ (Set.Icc a (a + 1) : Set ℝ), f w ≤ 1) :
    f (a + 1) ≤ f a := by
  -- 1. instantiate u := a, v := a + 1 in H2, from H4
  have r10_1 : a ≤ a + 1 := by linarith
  exact (hH2 a (a + 1) ⟨r10_1, hH4⟩)

end Parley.Tests.Elaborator.AnIntervalBetweenBoundLetters.EndsBoundAround
