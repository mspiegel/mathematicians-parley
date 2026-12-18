module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/elaborator/raised-exponents.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RaisedExponents.ARaisedExponentCited

theorem a_raised_exponent_cited (x : ℝ) (c : ℝ) (n : ℤ) (hH3 : 0 ≤ n) :
    (x - c) ^ (n + 1).toNat = (x - c) ^ n.toNat * (x - c) := by
  -- 1. mun:exponent-step a := x − c, m := n
  exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := x - c) (m := n) hH3)

end Parley.Tests.Elaborator.RaisedExponents.ARaisedExponentCited
