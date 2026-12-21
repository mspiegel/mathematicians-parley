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
public import Parley.Stdlib.Functions.NumberMinusFunctionType

/-! Written from tests/stdlib/functions.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Functions.NumberMinusFunctionType

theorem number_minus_function_type (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (c : ℝ) :
    Set.MapsTo ((fun _ : ℝ => (c : ℝ)) - f) D (Set.univ : Set ℝ) := by
  -- 1. mun:functions-number-minus-function-type, from H1
  exact (Parley.Stdlib.Functions.NumberMinusFunctionType.number_minus_function_type (X := D) hH1 (f := f) (Set.mapsTo_univ _ _) (c := c))

end Parley.Tests.Stdlib.Functions.NumberMinusFunctionType
