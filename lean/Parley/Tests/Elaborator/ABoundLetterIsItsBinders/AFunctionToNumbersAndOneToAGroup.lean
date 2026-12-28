module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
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
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/a-bound-letter-is-its-binders.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ABoundLetterIsItsBinders.AFunctionToNumbersAndOneToAGroup

theorem a_function_to_numbers_and_one_to_a_group {G : Type*} [Group G] (X : Set ℝ) (hH2 : X ⊆ (Set.univ : Set ℝ)) (hH3 : ∀ f : ℝ → ℝ, Set.MapsTo f X (Set.univ : Set ℝ) → (∀ y ∈ X, f y * f y ≥ 0)) (f : ℝ → G) (hH4 : Set.MapsTo f X (Set.univ : Set G)) (hH5 : ∀ y ∈ X, f y * f y = (1 : G)) (y : ℝ) (hH6 : y ∈ X) :
    f y * f y = (1 : G) := by
  -- 1. instantiate y := y in H5, from H6
  exact (hH5 y hH6)

end Parley.Tests.Elaborator.ABoundLetterIsItsBinders.AFunctionToNumbersAndOneToAGroup
