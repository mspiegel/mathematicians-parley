module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Stdlib.Polynomials.DifferenceOfPolynomialValues

/-! Written from tests/stdlib/polynomials.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Polynomials.APolynomialLessItsValueAtAPoint

theorem a_polynomial_less_its_value_at_a_point (a : ℤ → ℝ) (t : ℝ) (u : ℝ) :
    (∑ j ∈ Finset.Icc (0 : ℤ) (2 + 1 : ℤ), (a j * t ^ (2 + 1 - j) : ℝ)) - (∑ j ∈ Finset.Icc (0 : ℤ) (2 + 1 : ℤ), (a j * u ^ (2 + 1 - j) : ℝ)) = (t - u) * (∑ j ∈ Finset.Icc (0 : ℤ) (2 : ℤ), ((∑ l ∈ Finset.Icc (0 : ℤ) j, (a l * u ^ (j - l) : ℝ)) * t ^ (2 - j) : ℝ)) := by
  -- 1. thm:difference-of-polynomial-values m := 2, from H1
  exact (Parley.Stdlib.Polynomials.DifferenceOfPolynomialValues.difference_of_polynomial_values (a := a) (t := t) (u := u) (m := (2 : ℤ)) (by norm_num))

end Parley.Tests.Stdlib.Polynomials.APolynomialLessItsValueAtAPoint
