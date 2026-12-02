module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Defs.PartialOrder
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/elaborator/a-root-in-two-forms.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ARootInTwoForms.RootsOneShownReal

theorem roots_one_shown_real (a : ℝ) (b : ℝ) (hH4 : 0 ≤ b) (hH5 : ((a : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = (a : ℂ)) :
    ((a : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt b : ℂ) ↔ a = b) := by
  -- 1. both directions
  constructor
  · skip
    intro hD1
    -- 1.1. substitute √a = √b (D1) into H5
    have s1_1 : Real.sqrt b ^ 2 = a := by (have h := Eq.subst (motive := (fun t : ℂ => t ^ 2 = (a : ℂ))) hD1 hH5; push_cast at h ⊢; exact_mod_cast h)
    -- 1.2. calculation
    have r23_1 : b ≥ 0 := by exact hH4
    calc a = Real.sqrt b ^ 2 := s1_1.symm
      _ = b := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_3 (x := b) r23_1)
  · skip
    intro hD2
    -- 1.3. substitute a = b (D2)
    rw [← show (b : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt b : ℂ) by rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_trans (by norm_num) hH4)]; norm_num]; exact (by
      have e_w : (a : ℂ) = (b : ℂ) := by have h := congrArg (fun x : ℝ => (x : ℂ)) hD2; push_cast at h; linear_combination h
      (have h := congrArg (fun t : ℂ => t ^ (1 / 2 : ℂ)) e_w; push_cast at h ⊢; exact_mod_cast h))

end Parley.Tests.Elaborator.ARootInTwoForms.RootsOneShownReal
