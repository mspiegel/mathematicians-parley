module

public import Functions
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-permutation-put-and-applied.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.APermutationPutAndApplied.AValuePutTheOtherWay

theorem a_value_put_the_other_way (σ : ℤ → ℤ) (hH1 : σ ∈ LeanBridges.Functions.permutations (Set.univ : Set ℤ)) (f : ℤ → ℤ) (hH3 : LeanBridges.Functions.heldTo f (Set.univ : Set ℤ) = σ) (x : ℤ) (hH5 : f x = x + 1) :
    σ x = x + 1 := by
  -- 1. substitute f = σ (H3) into H5
  exact Eq.subst (motive := (fun t : ℤ → ℤ => t x = x + 1)) (funext (fun t => (LeanBridges.Functions.SameFunction.of_heldTo_eq (hH3)).2 (Set.mem_univ t))) hH5

end Parley.Tests.Elaborator.APermutationPutAndApplied.AValuePutTheOtherWay
