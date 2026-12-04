module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Logarithms

/-! Written from proofs/identities/ln-above-one-is-positive.proof by parley build lean. -/

public section

namespace Parley.Proofs.Identities.LnAboveOneIsPositive.LnAboveOneIsPositive

theorem ln_above_one_is_positive (x : ℝ) (hH2 : x > 1) :
    Real.log x > 0 := by
  -- 1. inequalities, from H2
  have s1 : x > 0 := by linarith only [hH2]
  -- 2. mun:ln-order x := 1, y := x, from H2, 1
  have r13_1 : (1 : ℤ) > 0 := by norm_num
  have s2 : Real.log (1 : ℝ) < Real.log x := by exact ((Parley.Items.Stdlib.Logarithms.mun_ln_order (x := (1 : ℝ)) (y := x) (by norm_num) s1)).mp hH2
  -- 3. real arithmetic
  have s3 : Real.log (1 : ℝ) = 0 := by
    have hv1 : Real.log (1 : ℝ) = 0 := by rw [Real.log_one]
    linear_combination hv1
  -- 4. substitute ln(1) = 0 (line 3) into line 2
  have r20_1 : x > 0 := by exact s1
  (have h := Eq.subst (motive := (fun t : ℝ => t < Real.log x)) s3 s2; push_cast at h ⊢; exact_mod_cast h)

end Parley.Proofs.Identities.LnAboveOneIsPositive.LnAboveOneIsPositive
