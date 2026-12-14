module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-negative-power-by-arithmetic.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ANegativePowerByArithmetic.ANegativePowerInASystem

theorem a_negative_power_in_a_system :
    (∃ m : ℤ, 0 < m ∧ (m : ℚ) = 1 ^ (-1 : ℤ)) := by
  -- 1. arithmetic
  have whole1 : (1 ^ (-1 : ℤ) : ℚ) = (1 : ℚ) := by norm_num
  refine ⟨(((1 : ℤ)) : ℤ), ?_, by (push_cast; simp only [whole1])⟩
  (norm_num)

end Parley.Tests.Elaborator.ANegativePowerByArithmetic.ANegativePowerInASystem
