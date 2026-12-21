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
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Functions

/-! Written from tests/notations/combined-functions.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.CombinedFunctions.ANumberPlusOrMinusAFunction

theorem a_number_plus_or_minus_a_function (I : Set ℝ) (hH1 : I ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f I (Set.univ : Set ℝ)) (x : ℝ) (hH3 : x ∈ I) :
    ((fun _ : ℝ => (1 : ℝ)) + f) x + (f - (fun _ : ℝ => (3 : ℝ))) x + ((fun _ : ℝ => (3 : ℝ)) - f) x = f x + 1 := by
  -- 1. mun:number-plus-function-value, from H3
  have s1 : ((fun _ : ℝ => (1 : ℝ)) + f) x = 1 + f x := by exact (Parley.Items.Stdlib.Functions.mun_number_plus_function_value (f := f) (X := I) (x := x) (c := (1 : ℝ)) hH3)
  -- 2. mun:function-minus-number-value, from H3
  have s2 : (f - (fun _ : ℝ => (3 : ℝ))) x = f x - 3 := by exact (Parley.Items.Stdlib.Functions.mun_function_minus_number_value (f := f) (X := I) (x := x) (c := (3 : ℝ)) hH3)
  -- 3. mun:number-minus-function-value, from H3
  have s3 : ((fun _ : ℝ => (3 : ℝ)) - f) x = 3 - f x := by exact (Parley.Items.Stdlib.Functions.mun_number_minus_function_value (f := f) (X := I) (x := x) (c := (3 : ℝ)) hH3)
  -- 4. calculation
  calc ((fun _ : ℝ => (1 : ℝ)) + f) x + (f - (fun _ : ℝ => (3 : ℝ))) x + ((fun _ : ℝ => (3 : ℝ)) - f) x = 1 + f x + (f - (fun _ : ℝ => (3 : ℝ))) x + ((fun _ : ℝ => (3 : ℝ)) - f) x := congrArg (fun t : ℝ => t + (f - (fun _ : ℝ => (3 : ℝ))) x + ((fun _ : ℝ => (3 : ℝ)) - f) x) s1
    _ = 1 + f x + (f x - 3) + ((fun _ : ℝ => (3 : ℝ)) - f) x := congrArg (fun t : ℝ => 1 + f x + t + ((fun _ : ℝ => (3 : ℝ)) - f) x) s2
    _ = 1 + f x + (f x - 3) + (3 - f x) := congrArg (fun t : ℝ => 1 + f x + (f x - 3) + t) s3
    _ = f x + 1 := by ring1

end Parley.Tests.Notations.CombinedFunctions.ANumberPlusOrMinusAFunction
