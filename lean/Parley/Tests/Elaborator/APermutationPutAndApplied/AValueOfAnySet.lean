module

public import Functions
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/a-permutation-put-and-applied.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.APermutationPutAndApplied.AValueOfAnySet

theorem a_value_of_any_set {α : Type*} [Nonempty α] (X : Set α) (σ : α → α) (hH2 : σ ∈ LeanBridges.Functions.permutations X) (f : α → α) (hH3 : Set.MapsTo f X X) (hH4 : σ = LeanBridges.Functions.heldTo f X) (hH5 : Set.MapsTo σ X X) (x : α) (hH6 : x ∈ X) :
    σ x = f x := by
  -- 1. substitute H4
  simp only [(LeanBridges.Functions.SameFunction.of_eq_heldTo (hH4)).value (hH6)]

end Parley.Tests.Elaborator.APermutationPutAndApplied.AValueOfAnySet
