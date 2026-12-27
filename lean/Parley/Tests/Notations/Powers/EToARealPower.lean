module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Logarithms

/-! Written from tests/notations/powers.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Powers.EToARealPower

theorem e_to_a_real_power (y : ℝ) :
    Real.exp 1 ^ y = Real.exp y := by
  -- 1. mun:e-power
  have r56_1 : Real.exp 1 > 0 := by
    have hf1 : 2 < Real.exp 1 := Real.exp_one_gt_two
    have hf2 : Real.exp 1 < 3 := Real.exp_one_lt_three
    linarith only [hf1, hf2]
  (have hyp := (Parley.Items.Stdlib.Logarithms.mun_e_power (y := (y : ℂ))); simp (disch := positivity) only [← Complex.ofReal_cpow, ← Complex.ofReal_exp] at hyp; exact_mod_cast hyp)

end Parley.Tests.Notations.Powers.EToARealPower
