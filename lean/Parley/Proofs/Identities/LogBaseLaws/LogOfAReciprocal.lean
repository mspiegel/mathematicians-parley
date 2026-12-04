module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Logarithms

/-! Written from proofs/identities/log-base-laws.proof by parley build lean. -/

public section

namespace Parley.Proofs.Identities.LogBaseLaws.LogOfAReciprocal

theorem log_of_a_reciprocal (x : ℝ) (b : ℝ) (hH3 : x > 0) (hH4 : b > 0) (hH5 : b ≠ 1) :
    Real.log (1 / x) / Real.log b = -(Real.log x / Real.log b) := by
  -- 1. mun:ln-quotient x := 1, y := x, from H3
  have r65_1 : (1 : ℤ) > 0 := by norm_num
  have s1 : Real.log (1 / x) = Real.log (1 : ℝ) - Real.log x := by exact (Parley.Items.Stdlib.Logarithms.mun_ln_quotient (x := (1 : ℝ)) (y := x) (by norm_num) hH3)
  -- 2. substitute ln(1) = 0 (real arithmetic) into line 1
  have r69_1 : x > 0 := by exact hH3
  have s2 : Real.log (1 / x) = 0 - Real.log x := by
    have e_real : Real.log (1 : ℝ) = 0 := by
      have hv1 : Real.log (1 : ℝ) = 0 := by rw [Real.log_one]
      linear_combination hv1
    exact Eq.subst (motive := (fun t : ℝ => Real.log (1 / x) = t - Real.log x)) e_real s1
  -- 3. mun:ln-nonzero x := b, from H4, H5
  have s3 : Real.log b ≠ 0 := by exact (Parley.Items.Stdlib.Logarithms.mun_ln_nonzero (x := b) hH4 hH5)
  -- 4. calculation
  have r76_1 : x > 0 := by exact hH3
  have r76_2 : b > 0 := by exact hH4
  have r76_3 : Real.log b ≠ 0 := by exact s3
  calc Real.log (1 / x) / Real.log b = (0 - Real.log x) / Real.log b := congrArg (fun t : ℝ => t / Real.log b) s2
    _ = -(Real.log x / Real.log b) := by have hz1 : Real.log b ≠ 0 := r76_3; field

end Parley.Proofs.Identities.LogBaseLaws.LogOfAReciprocal
