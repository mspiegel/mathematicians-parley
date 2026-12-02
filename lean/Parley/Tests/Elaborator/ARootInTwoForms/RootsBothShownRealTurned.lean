module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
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
public import Parley.Tests.Elaborator.ARootInTwoForms.RootsOneShownReal

/-! Written from tests/elaborator/a-root-in-two-forms.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ARootInTwoForms.RootsBothShownRealTurned

theorem roots_both_shown_real_turned (a : ℝ) (b : ℝ) (hH3 : 0 ≤ a) (hH4 : 0 ≤ b) :
    (Real.sqrt a = Real.sqrt b ↔ a = b) := by
  -- 1. def:sqrt x := a
  have r62_1 : a ≥ 0 := by exact hH3
  have s1 : a = Real.sqrt a ^ 2 := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_3 (x := a) r62_1).symm
  -- 2. thm:roots-one-shown-real, from H4, 1
  (have h := (Parley.Tests.Elaborator.ARootInTwoForms.RootsOneShownReal.roots_one_shown_real (a := a) (b := b) hH4 (by (have h := s1.symm; rw [show (a : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt a : ℂ) by rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_trans (by norm_num) hH3)]; norm_num]; exact_mod_cast h))); rw [show (a : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt a : ℂ) by rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_trans (by norm_num) hH3)]; norm_num] at h; exact_mod_cast h)

end Parley.Tests.Elaborator.ARootInTwoForms.RootsBothShownRealTurned
