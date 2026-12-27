module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/notations/powers.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Powers.ARealPowerOfARealPower

theorem a_real_power_of_a_real_power (x : ℝ) (hH2 : x > 0) (a : ℝ) (b : ℝ) :
    x ^ (a * b) = (x ^ a) ^ b := by
  -- 1. mun:real-power-of-power, from H2
  have r151_1 : x ^ a > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_real_power_positive (x := x) hH2 (y := a))
  (have hyp := (Parley.Items.Stdlib.Numbers.mun_real_power_of_power (x := x) hH2 (a := a) (b := (b : ℂ))); simp (disch := positivity) only [← Complex.ofReal_cpow, ← Complex.ofReal_mul] at hyp; exact_mod_cast hyp)

end Parley.Tests.Notations.Powers.ARealPowerOfARealPower
