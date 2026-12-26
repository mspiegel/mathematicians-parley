module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/elaborator/an-integer-a-line-makes-natural.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnIntegerALineMakesNatural.AnIntegerALineMakesNatural

theorem an_integer_a_line_makes_natural (n : ℤ) (hH2 : n > 0) (b : ℤ) (hH3 : 0 < b) :
    0 < b ^ n.toNat * b := by
  -- 1. mun:pos-int-nat, from H2
  have s1 : 0 < n := by exact (Parley.Items.Stdlib.Numbers.mun_pos_int_nat (m := n) hH2)
  -- 2. membership, from 1
  exact mul_pos (pow_pos (hH3) _) (hH3)

end Parley.Tests.Elaborator.AnIntegerALineMakesNatural.AnIntegerALineMakesNatural
