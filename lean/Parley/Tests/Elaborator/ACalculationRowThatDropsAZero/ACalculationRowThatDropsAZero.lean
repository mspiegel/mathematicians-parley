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

namespace Parley.Tests.Elaborator.ACalculationRowThatDropsAZero.ACalculationRowThatDropsAZero

theorem a_calculation_row_that_drops_a_zero (x : ℝ) (c : ℝ) (k : ℤ) (hH3 : 0 ≤ k) (hH4 : c = 3) :
    c * (x - 0) ^ k.toNat = x ^ k.toNat * 3 := by
  -- 1. calculation
  calc c * (x - 0) ^ k.toNat = 3 * (x - 0) ^ k.toNat := congrArg (fun t : ℝ => t * (x - 0) ^ k.toNat) hH4
    _ = x ^ k.toNat * 3 := by
        refine (show 3 * (x - 0) ^ k.toNat = x ^ k.toNat * 3 ↔ 3 * x ^ k.toNat = x ^ k.toNat * 3 by simp only [sub_zero]).mpr ?_
        ring1

end Parley.Tests.Elaborator.ACalculationRowThatDropsAZero.ACalculationRowThatDropsAZero
