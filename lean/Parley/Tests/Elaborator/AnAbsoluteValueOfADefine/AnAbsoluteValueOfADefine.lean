module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/elaborator/an-absolute-value-of-a-define.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnAbsoluteValueOfADefine.AnAbsoluteValueOfADefine

theorem an_absolute_value_of_a_define (c : ℝ) (m : ℝ) :
    (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < m → x ≠ c) := by
  -- 1. proof
  intro x
  intro hA1
  set! w : ℝ := x - c with hD1
  -- 1.1. mun:abs-positive x := w, from A1, D1
  have s1_1 : w ≠ 0 := by
    have hI : w ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (w : ℂ)))).mpr (by exact_mod_cast gt_iff_lt.mpr hA1.1))
    exact hI
  -- 1.2. substitute w = x − c (D1) into line 1.1
  have s1_2 : x - c ≠ 0 := Eq.subst (motive := (fun t : ℝ => t ≠ 0)) hD1 s1_1
  -- 1.3. algebra, from 1.2
  intro hyp; exact s1_2 (by linear_combination hyp)

end Parley.Tests.Elaborator.AnAbsoluteValueOfADefine.AnAbsoluteValueOfADefine
