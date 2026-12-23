module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Parley.Items.Stdlib.Derivatives
public import Parley.Stdlib.Derivatives.ValueInDomain

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.NthDerivativeValue

theorem nth_derivative_value (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (k : ℤ) (hH3 : 0 ≤ k) (c : ℝ) (hH4 : c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).2) :
    True := by
  -- 1. mun:nth-derivative-function, from H1
  have s1a : (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).2 ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Derivatives.mun_nth_derivative_function_1 (f := f) (D := D) hH1 (k := k) hH3)
  have s1b : Set.MapsTo (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).2 (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Derivatives.mun_nth_derivative_function_2 (f := f) (D := D) hH1 (k := k) hH3)
  -- 2. mun:value-in-domain D := the domain of f⁽ᵏ⁾, f := f⁽ᵏ⁾, from H4, 1
  exact trivial

end Parley.Stdlib.Derivatives.NthDerivativeValue
