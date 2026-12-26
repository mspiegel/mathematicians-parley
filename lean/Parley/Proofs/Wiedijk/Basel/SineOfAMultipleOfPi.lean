module

public import Functions
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Trigonometry

/-! Written from proofs/wiedijk/basel.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Basel.SineOfAMultipleOfPi

lemma sine_of_a_multiple_of_pi (k : ℤ) (hH1 : 0 ≤ k) :
    Real.sin ((k : ℝ) * Real.pi) = 0 := by
  -- 1. induction on j starting at 0
  have s1 : ∀ j : ℤ, 0 ≤ j → Real.sin ((j : ℝ) * Real.pi) = 0 := by
    intro j h_j
    replace h_j : 0 ≤ j := by omega
    induction j, h_j using LeanBridges.Functions.le_induction with
    | base =>
      -- 1.1. real arithmetic
      have s1_1 : Real.sin (0 * Real.pi) = 0 := by
        have hv1 : Real.sin (0 * Real.pi) = 0 := by rw [congrArg Real.sin (show 0 * Real.pi = 0 by ring1), Real.sin_zero]
        linear_combination hv1
      (have hyp := s1_1; revert hyp; norm_num)
    | succ j hK1 hIH =>
      -- 1.2. algebra
      have s1_2 : ((j : ℝ) + 1) * Real.pi = (j : ℝ) * Real.pi + Real.pi := by ring1
      -- 1.3. calculation
      have s1_3 : Real.sin (((j : ℝ) + 1) * Real.pi) = 0 := by
        calc Real.sin (((j : ℝ) + 1) * Real.pi) = Real.sin ((j : ℝ) * Real.pi + Real.pi) := congrArg (fun t : ℝ => Real.sin t) s1_2
          _ = Real.sin ((j : ℝ) * Real.pi) * Real.cos Real.pi + Real.cos ((j : ℝ) * Real.pi) * Real.sin Real.pi := by
              have hI : Real.sin ((j : ℝ) * Real.pi + Real.pi) = Real.sin ((j : ℝ) * Real.pi) * Real.cos Real.pi + Real.cos ((j : ℝ) * Real.pi) * Real.sin Real.pi := by (have hyp := ((Parley.Items.Stdlib.Trigonometry.thm_sin_add (a := (j : ℂ) * (Real.pi : ℂ)) (b := (Real.pi : ℂ)))); simp only [← Complex.ofReal_sin, ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_intCast] at hyp; exact_mod_cast hyp)
              exact hI
          _ = 0 * Real.cos Real.pi + Real.cos ((j : ℝ) * Real.pi) * Real.sin Real.pi := congrArg (fun t : ℝ => t * Real.cos Real.pi + Real.cos ((j : ℝ) * Real.pi) * Real.sin Real.pi) hIH
          _ = 0 * Real.cos Real.pi + Real.cos ((j : ℝ) * Real.pi) * 0 := by
              have hv1 : Real.sin Real.pi = -(0) := by rw [congrArg Real.sin (show Real.pi = 0 + Real.pi by ring1), Real.sin_add_pi, Real.sin_zero]
              have hv2 : Real.cos Real.pi = -(1) := by rw [congrArg Real.cos (show Real.pi = 0 + Real.pi by ring1), Real.cos_add_pi, Real.cos_zero]
              linear_combination (Real.cos ((j : ℝ) * Real.pi)) * hv1
          _ = 0 := by ring1
      (have hyp := s1_3; push_cast at hyp ⊢; exact hyp)
  -- 2. instantiate j := k in line 1
  exact (s1 k hH1)

end Parley.Proofs.Wiedijk.Basel.SineOfAMultipleOfPi
