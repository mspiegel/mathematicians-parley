module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Stdlib.Exponential.ExpNearZero

/-! Written from tests/stdlib/exponential.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Exponential.ExpNearZeroAtATenth

theorem exp_near_zero_at_a_tenth (y : ℝ) (hH2 : abs (y / 5) ≤ 1 / 2) :
    abs (Real.exp (y / 5) - 1 - y / 5) ≤ 2 * (y / 5) ^ 2 := by
  -- 1. mun:exp-near-zero t := y/5, from H2
  exact (Parley.Stdlib.Exponential.ExpNearZero.exp_near_zero (t := y / 5) hH2)

end Parley.Tests.Stdlib.Exponential.ExpNearZeroAtATenth
