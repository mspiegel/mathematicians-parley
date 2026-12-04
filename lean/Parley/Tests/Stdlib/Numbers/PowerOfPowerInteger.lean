module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/stdlib/numbers.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Numbers.PowerOfPowerInteger

theorem power_of_power_integer (z : ℂ) (hH2 : z ≠ 0) (j : ℤ) (k : ℤ) :
    z ^ (j * k) = (z ^ j) ^ k := by
  -- 1. mun:numbers-power-of-power-integer a := z, m := j, n := k, from H2
  have r487_1 : z ^ j ≠ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_power_nonzero (a := z) hH2 (m := j))
  exact (Parley.Items.Stdlib.Numbers.mun_power_of_power_integer (a := z) hH2 (m := j) (n := k))

end Parley.Tests.Stdlib.Numbers.PowerOfPowerInteger
