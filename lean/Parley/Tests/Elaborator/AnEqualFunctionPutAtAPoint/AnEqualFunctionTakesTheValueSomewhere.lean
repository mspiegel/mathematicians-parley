module

public import Functions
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
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder

/-! Written from tests/elaborator/an-equal-function-put-at-a-point.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnEqualFunctionPutAtAPoint.AnEqualFunctionTakesTheValueSomewhere

theorem an_equal_function_takes_the_value_somewhere (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH3 : Set.MapsTo g D (Set.univ : Set ℝ)) (hH4 : LeanBridges.Functions.SameFunction g f D D) (hH5 : ∃ x ∈ D, f x = 0) :
    (∃ x ∈ D, g x = 0) := by
  -- 1. substitute f = g (H4) into H5
  refine Iff.mp ?_ hH5; agrees_at_members ((hH4.symm).value)

end Parley.Tests.Elaborator.AnEqualFunctionPutAtAPoint.AnEqualFunctionTakesTheValueSomewhere
