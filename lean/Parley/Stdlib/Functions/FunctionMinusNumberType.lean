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

/-! Written from corpus/stdlib/functions.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Functions.FunctionMinusNumberType

theorem function_minus_number_type (X : Set ℝ) (hH1 : X ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f X (Set.univ : Set ℝ)) (c : ℝ) :
    Set.MapsTo (f - (fun _ : ℝ => (c : ℝ))) X (Set.univ : Set ℝ) := by
  -- 1. proof
  have s1 : ∀ x ∈ X, True := by
    intro x hK1
    -- 1.1. mun:function-minus-number-value, from H2, K1
    have s1_1 : (f - (fun _ : ℝ => (c : ℝ))) x = f x - c := by exact (Parley.Items.Stdlib.Functions.mun_function_minus_number_value (f := f) (X := X) (x := x) (c := c) hK1)
    -- 1.2. membership, from H2, K1, 1.1
    exact trivial
  -- 2. mun:function-into, from 1
  exact (Parley.Items.Stdlib.Functions.mun_function_into (E := (f - (fun _ : ℝ => (c : ℝ)))) (X := X) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))

end Parley.Stdlib.Functions.FunctionMinusNumberType
