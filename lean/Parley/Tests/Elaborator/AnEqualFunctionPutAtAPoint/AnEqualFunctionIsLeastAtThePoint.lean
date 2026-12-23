module

public import Functions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/an-equal-function-put-at-a-point.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnEqualFunctionPutAtAPoint.AnEqualFunctionIsLeastAtThePoint

theorem an_equal_function_is_least_at_the_point (a : ℝ) (b : ℝ) (f : ℝ → ℝ) (hH3 : Set.MapsTo f (Set.Ioo a b : Set ℝ) (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH4 : Set.MapsTo g (Set.Ioo a b : Set ℝ) (Set.univ : Set ℝ)) (c : ℝ) (hH5 : c ∈ (Set.Ioo a b : Set ℝ)) (hH6 : LeanBridges.Functions.SameFunction f g (Set.Ioo a b : Set ℝ) (Set.Ioo a b : Set ℝ)) (hH7 : ∀ x ∈ (Set.Ioo a b : Set ℝ), f c ≤ f x) :
    (∀ x ∈ (Set.Ioo a b : Set ℝ), g c ≤ g x) := by
  -- 1. substitute f = g (H6) into H7
  refine Iff.mp ?_ hH7; simp only [(hH6).value (hH5)]; agrees_at_members ((hH6).value)

end Parley.Tests.Elaborator.AnEqualFunctionPutAtAPoint.AnEqualFunctionIsLeastAtThePoint
