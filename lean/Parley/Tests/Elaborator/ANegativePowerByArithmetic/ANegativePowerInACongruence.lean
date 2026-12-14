module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-negative-power-by-arithmetic.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ANegativePowerByArithmetic.ANegativePowerInACongruence

theorem a_negative_power_in_a_congruence :
    (∃ m : ℤ, (m : ℚ) = (368 - 1 ^ (-2 : ℤ) : ℚ) ∧ m ≡ (6 - -(1 ^ 2) : ℤ) [ZMOD (4 : ℤ)]) := by
  -- 1. arithmetic
  have whole1 : (368 - 1 ^ (-2 : ℤ) : ℚ) = (367 : ℚ) := by norm_num
  refine ⟨(((367 : ℤ)) : ℤ), by (push_cast; simp only [whole1]), ?_⟩
  (norm_num)

end Parley.Tests.Elaborator.ANegativePowerByArithmetic.ANegativePowerInACongruence
