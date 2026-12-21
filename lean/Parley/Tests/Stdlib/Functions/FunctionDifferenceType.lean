module

public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Stdlib.Functions.FunctionDifferenceType

/-! Written from tests/stdlib/functions.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Functions.FunctionDifferenceType

theorem function_difference_type (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (E : Set ℝ) (hH2 : E ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH3 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH4 : Set.MapsTo g E (Set.univ : Set ℝ)) :
    Set.MapsTo (f - g) (D ∩ E) (Set.univ : Set ℝ) := by
  -- 1. mun:functions-function-difference-type, from H1, H2
  exact (Parley.Stdlib.Functions.FunctionDifferenceType.function_difference_type (X := D) hH1 (Y := E) hH2 (f := f) (Set.mapsTo_univ _ _) (g := g) (Set.mapsTo_univ _ _))

end Parley.Tests.Stdlib.Functions.FunctionDifferenceType
