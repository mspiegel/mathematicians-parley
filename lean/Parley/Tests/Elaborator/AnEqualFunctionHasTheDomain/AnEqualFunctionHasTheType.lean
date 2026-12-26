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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder

/-! Written from tests/elaborator/an-equal-function-has-the-domain.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnEqualFunctionHasTheDomain.AnEqualFunctionHasTheType

theorem an_equal_function_has_the_type (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (E : Set ℝ) (hH2 : E ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH3 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH4 : Set.MapsTo g E (Set.univ : Set ℝ)) (hH5 : LeanBridges.Functions.SameFunction f g D E) :
    Set.MapsTo g D (Set.univ : Set ℝ) := by
  -- 1. substitute f = g (H5) into H3
  simpa only [(hH5).mapsTo] using hH3

end Parley.Tests.Elaborator.AnEqualFunctionHasTheDomain.AnEqualFunctionHasTheType
