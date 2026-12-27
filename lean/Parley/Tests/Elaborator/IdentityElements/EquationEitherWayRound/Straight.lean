module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Tests.Elaborator.IdentityElements.EquationEitherWayRound.CongruentByMultiple

/-! Written from tests/elaborator/identity-elements/equation-either-way-round.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.IdentityElements.EquationEitherWayRound.Straight

theorem straight (m : ℤ) (hH1 : 0 < m) (n : ℤ) (hH2 : 0 < n) (hH3 : n + 1 = 2 ^ 2 * m) :
    2 ^ 2 * m ≡ (1 : ℤ) [ZMOD n] := by
  -- 1. lem:congruent-by-multiple a := 2²·m, b := 1, t := 1
  have r27_1 : 2 ^ 2 * m - 1 = n * 1 := by
    refine (show 2 ^ 2 * m - 1 = n * 1 ↔ 2 ^ 2 * m - 1 = n by simp only [mul_one]).mpr ?_
    linear_combination (-1) * hH3
  exact (Parley.Tests.Elaborator.IdentityElements.EquationEitherWayRound.CongruentByMultiple.congruent_by_multiple (a := 2 ^ 2 * m) (b := (1 : ℤ)) (n := n) hH2 (t := (1 : ℤ)) r27_1)

end Parley.Tests.Elaborator.IdentityElements.EquationEitherWayRound.Straight
