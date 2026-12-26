module

public import Mathlib.Algebra.Group.Basic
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
public import Mathlib.Tactic.Ring.Basic

/-! Written from tests/elaborator/a-calculation-row-that-drops-a-zero.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ACalculationRowThatDropsAZero.TwoRowsThatDropAZero

theorem two_rows_that_drop_a_zero (x : ℝ) (k : ℤ) (hH2 : 0 ≤ k) :
    2 * (x - 0) ^ k.toNat + (1 * x) ^ k.toNat = 3 * x ^ k.toNat := by
  -- 1. calculation
  calc 2 * (x - 0) ^ k.toNat + (1 * x) ^ k.toNat = (1 * x) ^ k.toNat + 2 * (x - 0) ^ k.toNat := by
        refine (show 2 * (x - 0) ^ k.toNat + (1 * x) ^ k.toNat = (1 * x) ^ k.toNat + 2 * (x - 0) ^ k.toNat ↔ 2 * x ^ k.toNat + x ^ k.toNat = x ^ k.toNat + 2 * x ^ k.toNat by simp only [sub_zero, one_mul]).mpr ?_
        ring1
    _ = 3 * x ^ k.toNat := by
        refine (show (1 * x) ^ k.toNat + 2 * (x - 0) ^ k.toNat = 3 * x ^ k.toNat ↔ x ^ k.toNat + 2 * x ^ k.toNat = 3 * x ^ k.toNat by simp only [one_mul, sub_zero]).mpr ?_
        ring1

end Parley.Tests.Elaborator.ACalculationRowThatDropsAZero.TwoRowsThatDropAZero
