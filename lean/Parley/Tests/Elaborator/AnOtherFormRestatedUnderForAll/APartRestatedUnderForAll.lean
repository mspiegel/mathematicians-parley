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

/-! Written from tests/elaborator/an-other-form-restated-under-for-all.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnOtherFormRestatedUnderForAll.APartRestatedUnderForAll

theorem a_part_restated_under_for_all {α : Type*} [Nonempty α] (A : Set α) (B : Set α) (hH3 : ∀ X ∈ 𝒫 A, X ⊆ B) :
    (∀ X ∈ 𝒫 A, X ∈ 𝒫 B) := by
  -- 1. restate H3
  exact hH3

end Parley.Tests.Elaborator.AnOtherFormRestatedUnderForAll.APartRestatedUnderForAll
