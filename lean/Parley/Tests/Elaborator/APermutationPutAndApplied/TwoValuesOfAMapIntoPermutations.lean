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

namespace Parley.Tests.Elaborator.APermutationPutAndApplied.TwoValuesOfAMapIntoPermutations

theorem two_values_of_a_map_into_permutations {α β : Type*} [Nonempty α] [Nonempty β] (S : Set α) (X : Set β) (j : α → β → β) (hH3 : Set.MapsTo j S (LeanBridges.Functions.permutations X)) (s : α) (hH4 : s ∈ S) (σ : β → β) (hH5 : σ ∈ LeanBridges.Functions.permutations X) (hH6 : j s = σ) (x : β) (hH7 : x ∈ X) :
    (j s) x = σ x := by
  -- 1. substitute H6
  exact congrArg (fun t : β → β => t x) hH6

end Parley.Tests.Elaborator.APermutationPutAndApplied.TwoValuesOfAMapIntoPermutations
