module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus

/-! Written from tests/elaborator/a-least-upper-bound-of-a-set-builder.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALeastUpperBoundOfASetBuilder.AConditionBindingTheBoundsLetter

theorem a_condition_binding_the_bounds_letter (g : ℝ → ℝ) (x : ℝ) (hH3 : ∃ s ∈ {y : ℝ | ∃ k : ℝ, g k = y ∧ (∀ u : ℝ, u < x)}, True) (hH4 : ∃ u : ℝ, ∀ s ∈ {y : ℝ | ∃ k : ℝ, g k = y ∧ (∀ u : ℝ, u < x)}, s ≤ u) (hH5 : {y : ℝ | ∃ k : ℝ, g k = y ∧ (∀ u : ℝ, u < x)} ⊆ (Set.univ : Set ℝ)) :
    (∃ c : ℝ, (∀ s ∈ {y : ℝ | ∃ k : ℝ, g k = y ∧ (∀ u : ℝ, u < x)}, s ≤ c) ∧ (∀ u : ℝ, (∀ s ∈ {y : ℝ | ∃ k : ℝ, g k = y ∧ (∀ u : ℝ, u < x)}, s ≤ u) → c ≤ u)) := by
  -- 1. axi:completeness, from H3, H4, H5
  exact (Parley.Items.Stdlib.Calculus.axi_completeness (S := {y : ℝ | ∃ k : ℝ, g k = y ∧ (∀ u : ℝ, u < x)}) hH5 hH3 hH4)

end Parley.Tests.Elaborator.ALeastUpperBoundOfASetBuilder.AConditionBindingTheBoundsLetter
