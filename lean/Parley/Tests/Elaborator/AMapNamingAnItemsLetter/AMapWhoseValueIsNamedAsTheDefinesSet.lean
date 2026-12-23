module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Continuity

/-! Written from tests/elaborator/a-map-naming-an-items-letter.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AMapNamingAnItemsLetter.AMapWhoseValueIsNamedAsTheDefinesSet

theorem a_map_whose_value_is_named_as_the_defines_set (C : Set ℝ) (hH1 : C ⊆ (Set.univ : Set ℝ)) (D : ℝ) (hH3 : C ⊆ C) (hH4 : ∀ c ∈ C, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ C, abs (x - c) < δ → abs ((fun x : ℝ => D) x - (fun x : ℝ => D) c) < ε))) :
    (C ⊆ C ∧ (∀ c ∈ C, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ a ∈ C, abs (a - c) < δ → abs ((fun x : ℝ => D) a - (fun x : ℝ => D) c) < ε)))) := by
  -- 1. def:continuous-on f := (the function h on C with h(x) = D), from H3, H4
  exact ⟨hH3, hH4⟩

end Parley.Tests.Elaborator.AMapNamingAnItemsLetter.AMapWhoseValueIsNamedAsTheDefinesSet
