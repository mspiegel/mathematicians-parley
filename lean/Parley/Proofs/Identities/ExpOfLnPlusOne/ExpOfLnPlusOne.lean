module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Logarithms

/-! Written from proofs/identities/exp-of-ln-plus-one.proof by parley build lean. -/

public section

namespace Parley.Proofs.Identities.ExpOfLnPlusOne.ExpOfLnPlusOne

theorem exp_of_ln_plus_one (x : ℝ) (hH2 : x > 0) :
    Real.exp (Real.log x + 1) = Real.exp 1 * x := by
  -- 1. mun:exp-sum a := ln(x), b := 1
  have r13_1 : x > 0 := by exact hH2
  have s1 : Real.exp (Real.log x + 1) = Real.exp (Real.log x) * Real.exp (1 : ℝ) := by (have hyp := (Parley.Items.Stdlib.Logarithms.mun_exp_sum (a := (Real.log x : ℂ)) (b := (1 : ℂ))); simp only [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_one] at hyp; exact_mod_cast hyp)
  -- 2. substitute
  have s2 : Real.exp (Real.log x + 1) = x * Real.exp (1 : ℝ) := by
    have c1 : Real.exp (Real.log x) = x := by exact (Parley.Items.Stdlib.Logarithms.mun_exp_ln (x := x) hH2)
    have row1 : Real.exp (Real.log x + 1) = x * Real.exp (1 : ℝ) := Eq.subst (motive := (fun t : ℝ => Real.exp (Real.log x + 1) = t * Real.exp (1 : ℝ))) c1 s1
    exact row1
  -- 3. substitute
  have r23_1 : x > 0 := by exact hH2
  have s3 : Real.exp (Real.log x + 1) = x * Real.exp 1 := by
    have c1 : Real.exp (1 : ℝ) = Real.exp 1 := by
      have hv1 : Real.exp (1 : ℝ) = Real.exp 1 := by rw []
      linear_combination hv1
    have row1 : Real.exp (Real.log x + 1) = x * Real.exp 1 := Eq.subst (motive := (fun t : ℝ => Real.exp (Real.log x + 1) = x * t)) c1 s2
    exact row1
  -- 4. algebra, from 3
  have r29_1 : x > 0 := by exact hH2
  linear_combination s3

end Parley.Proofs.Identities.ExpOfLnPlusOne.ExpOfLnPlusOne
