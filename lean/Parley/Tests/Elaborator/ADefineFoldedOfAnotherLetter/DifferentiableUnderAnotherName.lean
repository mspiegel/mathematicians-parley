module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Derivatives

/-! Written from tests/elaborator/a-define-folded-of-another-letter.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADefineFoldedOfAnotherLetter.DifferentiableUnderAnotherName

theorem differentiable_under_another_name (f : ℝ → ℝ) (F : ℝ → ℝ) (x : ℝ) (hH4 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((F a - F x) / (a - x) - f x) < ε))) :
    (∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((F a - F x) / (a - x) - L) < ε))) := by
  -- 1. def:differentiable-at f := F, c := x, from H4
  exact ⟨f x, hH4⟩

end Parley.Tests.Elaborator.ADefineFoldedOfAnotherLetter.DifferentiableUnderAnotherName
