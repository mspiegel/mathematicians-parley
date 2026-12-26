module

public import Mathlib.Algebra.Notation.Pi.Defs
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
public import Parley.Items.Stdlib.Functions

/-! Written from tests/notations/combined-functions.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.CombinedFunctions.ASumOfFunctions

theorem a_sum_of_functions (I : Set ℝ) (hH1 : I ⊆ (Set.univ : Set ℝ)) (J : Set ℝ) (hH2 : J ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH3 : Set.MapsTo f I (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH4 : Set.MapsTo g J (Set.univ : Set ℝ)) (x : ℝ) (hH5 : x ∈ I) (hH6 : x ∈ J) :
    (f + g) x = f x + g x := by
  -- 1. mun:function-sum-value, from H5, H6
  exact (Parley.Items.Stdlib.Functions.mun_function_sum_value (f := f) (g := g) (X := I) (Y := J) (x := x) hH5 hH6)

end Parley.Tests.Notations.CombinedFunctions.ASumOfFunctions
