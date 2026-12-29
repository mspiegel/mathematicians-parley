module

public import Functions
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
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

namespace Parley.Tests.Elaborator.APermutationPutAndApplied.TwoPermutations

theorem two_permutations {α : Type*} [Nonempty α] (X : Set α) (σ : α → α) (hH2 : σ ∈ LeanBridges.Functions.permutations X) (τ : α → α) (hH3 : τ ∈ LeanBridges.Functions.permutations X) (hH4 : σ = τ) (x : α) (hH5 : x ∈ X) :
    σ x = τ x := by
  -- 1. substitute H4
  exact congrArg (fun t : α → α => t x) hH4

end Parley.Tests.Elaborator.APermutationPutAndApplied.TwoPermutations
