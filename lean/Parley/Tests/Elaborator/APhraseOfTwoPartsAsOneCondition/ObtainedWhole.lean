module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-phrase-of-two-parts-as-one-condition.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.APhraseOfTwoPartsAsOneCondition.ObtainedWhole

theorem obtained_whole (v : ℝ) (hH2 : ∃ h : ℝ → ℝ, Set.MapsTo h (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((h 0 = 0 ∧ h 1 = v) ∧ (∀ s : ℝ, h s ≤ v))) (hH3 : ∀ g : ℝ → ℝ, Set.MapsTo g (Set.univ : Set ℝ) (Set.univ : Set ℝ) → (g 0 = 0 ∧ g 1 = v) ∧ (∀ s : ℝ, g s ≤ v) → g 1 * g 1 < 3) :
    (∃ h : ℝ → ℝ, Set.MapsTo h (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ h 1 * h 1 < 3) := by
  -- 1. obtain h from H2
  obtain ⟨h, _, s1⟩ := hH2
  -- 2. instantiate g := h in H3, from 1
  have s2 : h 1 * h 1 < 3 := by exact (hH3 h (Set.mapsTo_univ _ _) s1)
  -- 3. exhibit, from 1, 2
  exact ⟨h, Set.mapsTo_univ _ _, s2⟩

end Parley.Tests.Elaborator.APhraseOfTwoPartsAsOneCondition.ObtainedWhole
