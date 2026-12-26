module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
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
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/notations/powers.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Powers.RealPowersAdded

theorem real_powers_added (x : ℝ) (hH2 : x > 0) (a : ℝ) (b : ℝ) :
    x ^ (a + b) = x ^ a * x ^ b := by
  -- 1. mun:real-power-sum, from H2
  have r140_1 : x ≠ 0 := ne_of_gt (by linarith only [hH2])
  (have hyp := (Parley.Items.Stdlib.Numbers.mun_real_power_sum (x := (x : ℂ)) (by exact_mod_cast r140_1) (a := (a : ℂ)) (b := (b : ℂ))); simp (disch := positivity) only [← Complex.ofReal_cpow, ← Complex.ofReal_mul, ← Complex.ofReal_add] at hyp; exact_mod_cast hyp)

end Parley.Tests.Notations.Powers.RealPowersAdded
