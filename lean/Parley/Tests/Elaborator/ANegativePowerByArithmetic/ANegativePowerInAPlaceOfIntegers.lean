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
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-negative-power-by-arithmetic.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ANegativePowerByArithmetic.ANegativePowerInAPlaceOfIntegers

theorem a_negative_power_in_a_place_of_integers :
    ¬ (∃ m : ℤ, (m : ℚ) = (1 ^ (-2 : ℤ) : ℚ) ∧ (6 : ℤ) ∣ m) := by
  -- 1. arithmetic
  rintro ⟨m, hyp, _⟩; field_simp at hyp; norm_cast at hyp; omega

end Parley.Tests.Elaborator.ANegativePowerByArithmetic.ANegativePowerInAPlaceOfIntegers
