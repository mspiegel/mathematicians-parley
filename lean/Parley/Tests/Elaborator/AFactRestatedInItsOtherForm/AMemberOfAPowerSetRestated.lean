module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/a-fact-restated-in-its-other-form.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AFactRestatedInItsOtherForm.AMemberOfAPowerSetRestated

theorem a_member_of_a_power_set_restated {α : Type*} [Nonempty α] (A : Set α) (X : Set α) (hH3 : X ⊆ A) :
    X ∈ 𝒫 A := by
  -- 1. restate H3
  exact hH3

end Parley.Tests.Elaborator.AFactRestatedInItsOtherForm.AMemberOfAPowerSetRestated
