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
public import Parley.Items.Stdlib.Sets

/-! Written from corpus/stdlib/functions.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Functions.FunctionDifferenceType

theorem function_difference_type (X : Set ℝ) (hH1 : X ⊆ (Set.univ : Set ℝ)) (Y : Set ℝ) (hH2 : Y ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH3 : Set.MapsTo f X (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH4 : Set.MapsTo g Y (Set.univ : Set ℝ)) :
    Set.MapsTo (f - g) (X ∩ Y) (Set.univ : Set ℝ) := by
  -- 1. proof
  have s1 : ∀ x ∈ X ∩ Y, True := by
    intro x hK1
    -- 1.1. def:intersection u := x, from K1
    have s1_1a : x ∈ X := by exact (((Parley.Items.Stdlib.Sets.def_intersection (Y := X) (Z := Y) (u := x))).mp hK1).1
    have s1_1b : x ∈ Y := by exact (((Parley.Items.Stdlib.Sets.def_intersection (Y := X) (Z := Y) (u := x))).mp hK1).2
    -- 1.2. mun:function-difference-value, from H3, H4, 1.1
    have s1_2 : (f - g) x = f x - g x := by exact (Parley.Items.Stdlib.Functions.mun_function_difference_value (f := f) (g := g) (X := X) (Y := Y) (x := x) s1_1a s1_1b)
    -- 1.3. membership, from H3, H4, 1.1, 1.2
    exact trivial
  -- 2. mun:function-into, from 1
  exact (Parley.Items.Stdlib.Functions.mun_function_into (E := (f - g)) (X := X ∩ Y) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))

end Parley.Stdlib.Functions.FunctionDifferenceType
