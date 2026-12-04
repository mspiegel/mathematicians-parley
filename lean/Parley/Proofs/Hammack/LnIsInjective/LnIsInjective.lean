module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Logarithms

/-! Written from proofs/hammack/ln-is-injective.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.LnIsInjective.LnIsInjective

theorem ln_is_injective (x : ℝ) (y : ℝ) (hH3 : x > 0) (hH4 : y > 0) (hH5 : Real.log x = Real.log y) :
    x = y := by
  -- 1. calculation
  have r15_1 : x > 0 := by exact hH3
  have r15_2 : y > 0 := by exact hH4
  calc x = Real.exp (Real.log x) := by exact (Parley.Items.Stdlib.Logarithms.mun_exp_ln (x := x) r15_1).symm
    _ = Real.exp (Real.log y) := congrArg (fun t : ℝ => Real.exp t) hH5
    _ = y := by exact (Parley.Items.Stdlib.Logarithms.mun_exp_ln (x := y) r15_2)

end Parley.Proofs.Hammack.LnIsInjective.LnIsInjective
