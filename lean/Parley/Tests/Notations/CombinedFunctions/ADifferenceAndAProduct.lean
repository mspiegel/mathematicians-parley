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

namespace Parley.Tests.Notations.CombinedFunctions.ADifferenceAndAProduct

theorem a_difference_and_a_product (I : Set ℝ) (hH1 : I ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f I (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH3 : Set.MapsTo g I (Set.univ : Set ℝ)) (x : ℝ) (hH4 : x ∈ I) :
    (f * g) x - (f - g) x = f x * g x - f x + g x := by
  -- 1. mun:function-product-value, from H4
  have s1 : (f * g) x = f x * g x := by exact (Parley.Items.Stdlib.Functions.mun_function_product_value (f := f) (g := g) (X := I) (Y := I) (x := x) hH4 hH4)
  -- 2. mun:function-difference-value, from H4
  have s2 : (f - g) x = f x - g x := by exact (Parley.Items.Stdlib.Functions.mun_function_difference_value (f := f) (g := g) (X := I) (Y := I) (x := x) hH4 hH4)
  -- 3. calculation
  calc (f * g) x - (f - g) x = f x * g x - (f - g) x := congrArg (fun t : ℝ => t - (f - g) x) s1
    _ = f x * g x - (f x - g x) := congrArg (fun t : ℝ => f x * g x - t) s2
    _ = f x * g x - f x + g x := by ring1

end Parley.Tests.Notations.CombinedFunctions.ADifferenceAndAProduct
