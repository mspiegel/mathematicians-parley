module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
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
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/notations/powers.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Powers.AHalfPower

theorem a_half_power (x : ℝ) (hH2 : x ≥ 0) :
    x ^ (1 / 2 : ℝ) = Real.sqrt x := by
  -- 1. mun:half-power
  have r48_1 : x ≥ 0 := by exact hH2
  (have h := (Parley.Items.Stdlib.Numbers.mun_half_power (x := (x : ℂ))); rw [show (x : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) by rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_trans (by norm_num) hH2)]; norm_num] at h; rw [← Real.sqrt_eq_rpow])

end Parley.Tests.Notations.Powers.AHalfPower
