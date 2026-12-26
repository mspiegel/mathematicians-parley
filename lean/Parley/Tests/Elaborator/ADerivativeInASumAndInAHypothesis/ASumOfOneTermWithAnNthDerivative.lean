module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Sums

/-! Written from tests/elaborator/a-derivative-in-a-sum-and-in-a-hypothesis.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADerivativeInASumAndInAHypothesis.ASumOfOneTermWithAnNthDerivative

theorem a_sum_of_one_term_with_an_nth_derivative (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (c : ℝ) :
    (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c * (k : ℝ) : ℝ)) = (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 c * 0 := by
  -- 1. mun:sum-single, from H4
  have hI : (∑ b ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((Parley.Items.Stdlib.Derivatives.nthDerivative f D b).1 c * (b : ℝ) : ℝ)) = (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 c * 0 := by (have hyp := ((Parley.Items.Stdlib.Sums.mun_sum_single (t := (fun k : ℤ => (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c * (k : ℝ))) (a := (0 : ℤ)))); push_cast at hyp ⊢; exact hyp)
  exact hI

end Parley.Tests.Elaborator.ADerivativeInASumAndInAHypothesis.ASumOfOneTermWithAnNthDerivative
