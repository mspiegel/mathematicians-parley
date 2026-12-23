module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.DerivativePlusLinear
public import Parley.Stdlib.Functions.FunctionSumType

/-! Written from tests/elaborator/a-sum-of-functions-on-one-set.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASumOfFunctionsOnOneSet.ASumOfFunctionsOnOneSetWithDerivativeZero

theorem a_sum_of_functions_on_one_set_with_derivative_zero (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (h : ℝ → ℝ) (hH3 : Set.MapsTo h D (Set.univ : Set ℝ)) (c : ℝ) (hH4 : c ∈ D) (m : ℝ) (hH6 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D ∩ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((f + h) x - (f + h) c) / (x - c) - 0) < ε))) (hH7 : ∀ x ∈ D, f x = (f + h) x + m * x) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - (0 + m)) < ε))) := by
  -- 1. mun:function-sum-type X := D, Y := D, g := h, from H1, H2, H3
  have s1 : Set.MapsTo (f + h) (D ∩ D) (Set.univ : Set ℝ) := by exact (Parley.Stdlib.Functions.FunctionSumType.function_sum_type (X := D) hH1 (Y := D) hH1 (f := f) (Set.mapsTo_univ _ _) (g := h) (Set.mapsTo_univ _ _))
  -- 2. substitute
  have s2 : Set.MapsTo (f + h) D (Set.univ : Set ℝ) := by
    have c1 : D ∩ D = D := by exact (Parley.Items.Stdlib.Sets.mun_intersection_self (Y := D))
    have row1 : Set.MapsTo (f + h) D (Set.univ : Set ℝ) := Eq.subst (motive := (fun t : Set ℝ => Set.MapsTo (f + h) t (Set.univ : Set ℝ))) c1 s1
    exact row1
  -- 3. mun:derivative-plus-linear f := f + h, g := f, K := 0, from H1, H2, H4, H6, H7, 2
  exact (Parley.Stdlib.Derivatives.DerivativePlusLinear.derivative_plus_linear (D := D) hH1 (f := (f + h)) (Set.mapsTo_univ _ _) (g := f) (Set.mapsTo_univ _ _) (c := c) hH4 (K := (0 : ℝ)) (m := m) hH7 (by simpa only [Set.inter_self] using hH6))

end Parley.Tests.Elaborator.ASumOfFunctionsOnOneSet.ASumOfFunctionsOnOneSetWithDerivativeZero
