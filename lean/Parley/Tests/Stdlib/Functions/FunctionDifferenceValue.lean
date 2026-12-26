module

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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Functions

/-! Written from tests/stdlib/functions.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Functions.FunctionDifferenceValue

theorem function_difference_value {α : Type*} [Nonempty α] (A : Set α) (B : Set α) (f : α → ℝ) (hH3 : Set.MapsTo f A (Set.univ : Set ℝ)) (g : α → ℝ) (hH4 : Set.MapsTo g B (Set.univ : Set ℝ)) (x : α) (hH5 : x ∈ A) (hH6 : x ∈ B) :
    (f - g) x = f x - g x := by
  -- 1. mun:functions-function-difference-value, from H5, H6
  exact (Parley.Items.Stdlib.Functions.mun_function_difference_value (f := f) (g := g) (X := A) (Y := B) (x := x) hH5 hH6)

end Parley.Tests.Stdlib.Functions.FunctionDifferenceValue
