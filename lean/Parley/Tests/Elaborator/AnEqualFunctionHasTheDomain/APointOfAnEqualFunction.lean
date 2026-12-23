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

namespace Parley.Tests.Elaborator.AnEqualFunctionHasTheDomain.APointOfAnEqualFunction

theorem a_point_of_an_equal_function (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (E : Set ℝ) (hH2 : E ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH3 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH4 : Set.MapsTo g E (Set.univ : Set ℝ)) (c : ℝ) (hH5 : c ∈ D) (hH6 : LeanBridges.Functions.SameFunction f g D E) :
    c ∈ E := by
  -- 1. substitute f = g (H6) into H5
  simpa only [(hH6).1] using hH5

end Parley.Tests.Elaborator.AnEqualFunctionHasTheDomain.APointOfAnEqualFunction
