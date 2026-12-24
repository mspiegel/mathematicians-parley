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
public import Parley.Stdlib.Polynomials.DescendingPowersStep

/-! Written from tests/stdlib/polynomials.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Polynomials.OneMorePower

theorem one_more_power (a : ℤ → ℝ) (t : ℝ) :
    (∑ j ∈ Finset.Icc (0 : ℤ) (3 + 1 : ℤ), (a j * t ^ (3 + 1 - j) : ℝ)) = t * (∑ j ∈ Finset.Icc (0 : ℤ) (3 : ℤ), (a j * t ^ (3 - j) : ℝ)) + a (3 + 1) := by
  -- 1. mun:descending-powers-step m := 3, from H1
  exact (Parley.Stdlib.Polynomials.DescendingPowersStep.descending_powers_step (m := (3 : ℤ)) (by norm_num) (a := a) (t := t))

end Parley.Tests.Stdlib.Polynomials.OneMorePower
