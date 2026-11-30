module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Basic.Real.Basic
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

/-! Written from tests/elaborator/relations-written-the-other-way.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RelationsWrittenTheOtherWay.AnInstanceTurnedWithoutItsZero

theorem an_instance_turned_without_its_zero (a : ℤ → ℝ) (hH2 : ∀ k : ℤ, 0 ≤ k → a (k + 1) = a k + 2) :
    a 0 + 2 = a 1 := by
  -- 1. instantiate k := 0 in H2
  simpa only [zero_add, Int.cast_zero] using (hH2 (0 : ℤ) (by norm_num)).symm

end Parley.Tests.Elaborator.RelationsWrittenTheOtherWay.AnInstanceTurnedWithoutItsZero
