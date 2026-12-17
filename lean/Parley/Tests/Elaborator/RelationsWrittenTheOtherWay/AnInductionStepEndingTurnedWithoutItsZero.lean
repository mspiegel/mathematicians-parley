module

public import Functions
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic

/-! Written from tests/elaborator/relations-written-the-other-way.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RelationsWrittenTheOtherWay.AnInductionStepEndingTurnedWithoutItsZero

theorem an_induction_step_ending_turned_without_its_zero (hH1 : ∀ m : ℤ, 0 ≤ m → m ≥ 0) :
    (∀ m : ℤ, 0 ≤ m → m + 0 = m) := by
  -- 1. induction on m starting at 0
  intro m h_m
  replace h_m : 0 ≤ m := by omega
  induction m, h_m using LeanBridges.Functions.le_induction with
  | base =>
    -- 1.1. arithmetic
    have s1_1 : (0 : ℤ) = 0 + 0 := by norm_num
    simpa only [zero_add, Int.cast_zero] using s1_1
  | succ m hK hIH =>
    -- 1.2. algebra
    have s1_2 : m + 1 = m + 1 + 0 := by
      refine (show m + 1 = m + 1 + 0 ↔ m + 1 = m + 1 by simp only [add_zero]).mpr ?_
      ring1
    simpa only [add_zero] using s1_2

end Parley.Tests.Elaborator.RelationsWrittenTheOtherWay.AnInductionStepEndingTurnedWithoutItsZero
