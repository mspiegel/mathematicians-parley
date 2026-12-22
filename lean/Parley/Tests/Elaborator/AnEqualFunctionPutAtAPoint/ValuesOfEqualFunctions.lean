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
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder

/-! Written from tests/elaborator/an-equal-function-put-at-a-point.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnEqualFunctionPutAtAPoint.ValuesOfEqualFunctions

theorem values_of_equal_functions (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH3 : Set.MapsTo g D (Set.univ : Set ℝ)) (c : ℝ) (hH4 : c ∈ D) (hH5 : LeanBridges.Functions.SameFunction f g D D) :
    f c + 1 = g c + 1 := by
  -- 1. substitute f = g (H5)
  simp only [(hH5).value (hH4)]

end Parley.Tests.Elaborator.AnEqualFunctionPutAtAPoint.ValuesOfEqualFunctions
