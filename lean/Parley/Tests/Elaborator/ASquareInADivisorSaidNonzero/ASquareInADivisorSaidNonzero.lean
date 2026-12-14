module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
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
public import Parley.Tests.Elaborator.ASquareInADivisorSaidNonzero.OnePlusSquarePositive

/-! Written from tests/elaborator/a-square-in-a-divisor-said-nonzero.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASquareInADivisorSaidNonzero.ASquareInADivisorSaidNonzero

theorem a_square_in_a_divisor_said_nonzero (x : ℝ) (y : ℝ) (hH3 : y = 1 / (1 + x ^ 2)) (hH4 : 1 / (1 + x ^ 2) ≥ 0) :
    y ≥ 0 := by
  have r17_1 : 1 + x ^ 2 > 0 := by exact (Parley.Tests.Elaborator.ASquareInADivisorSaidNonzero.OnePlusSquarePositive.one_plus_square_positive (x := x))
  have r19_1 : 1 + x ^ 2 > 0 := by exact (Parley.Tests.Elaborator.ASquareInADivisorSaidNonzero.OnePlusSquarePositive.one_plus_square_positive (x := x))
  -- 1. mun:square-nonneg
  have s1 : x ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := x))
  -- 2. inequalities, from 1
  have s2 : 1 + x ^ 2 > 0 := by linarith only [s1]
  -- 3. transitivity, from H3, H4
  have r29_1 : 1 + x ^ 2 ≠ 0 := ne_of_gt (by linarith only [s2])
  exact LE.le.trans_eq hH4 hH3.symm

end Parley.Tests.Elaborator.ASquareInADivisorSaidNonzero.ASquareInADivisorSaidNonzero
