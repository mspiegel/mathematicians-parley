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
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/a-permutation-put-and-applied.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.APermutationPutAndApplied.AValueOfTheIntegers

theorem a_value_of_the_integers {α : Type*} [Nonempty α] (S : Set α) (j : α → ℤ → ℤ) (hH2 : Set.MapsTo j S (LeanBridges.Functions.permutations (Set.univ : Set ℤ))) (s : α) (hH3 : s ∈ S) (f : ℤ → ℤ) (hH5 : j s = LeanBridges.Functions.heldTo f (Set.univ : Set ℤ)) (hH6 : Set.MapsTo (j s) (Set.univ : Set ℤ) (Set.univ : Set ℤ)) (x : ℤ) :
    (j s) x = f x := by
  -- 1. substitute H5
  exact congrArg (fun t : ℤ → ℤ => t x) (funext (fun t => (LeanBridges.Functions.SameFunction.of_eq_heldTo (hH5)).2 (Set.mem_univ t)))

end Parley.Tests.Elaborator.APermutationPutAndApplied.AValueOfTheIntegers
