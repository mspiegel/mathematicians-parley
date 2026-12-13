module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Polynomials

/-! Written from tests/stdlib/polynomials.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Polynomials.ARealCoefficientsOfEqualPolynomials

theorem a_real_coefficients_of_equal_polynomials (d : ℤ) (hH1 : 0 ≤ d) (a : ℤ → ℝ) (b : ℤ → ℝ) (hH4 : ∀ t : ℝ, (∑ j ∈ Finset.Icc (0 : ℤ) d, (a j * t ^ j.toNat : ℝ)) = (∑ j ∈ Finset.Icc (0 : ℤ) d, (b j * t ^ j.toNat : ℝ))) (k : ℤ) (hH5 : k ∈ Finset.Icc (0 : ℤ) d) :
    a k = b k := by
  -- 1. thm:coefficients-of-equal-polynomials, from H4, H5
  exact (Parley.Items.Stdlib.Polynomials.thm_coefficients_of_equal_polynomials (a := a) (b := b) (d := d) hH1 hH4 (k := k) hH5)

end Parley.Tests.Stdlib.Polynomials.ARealCoefficientsOfEqualPolynomials
