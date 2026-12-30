module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set

/-! Written from tests/elaborator/a-divisor-on-both-sides-of-a-define.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADivisorOnBothSidesOfADefine.ADivisorOnBothSidesOfADefine

theorem a_divisor_on_both_sides_of_a_define (x : ℝ) (c : ℝ) (u : ℝ) (v : ℝ) (hH5 : u = 3 * v) (hH6 : x - c ≠ 0) :
    u / (x - c) = 3 * (v / (x - c)) := by
  set! w : ℝ := x - c with hD1
  -- 1. substitute w = x − c (D1) into H6
  have s1 : w ≠ 0 := Eq.subst (motive := (fun t : ℝ => t ≠ 0)) hD1.symm hH6
  -- 2. calculation
  have r20_1 : x - c ≠ 0 := by exact hH6
  have r20_2 : w ≠ 0 := by exact s1
  have s2 : u / (x - c) = 3 * (v / w) := by
    calc u / (x - c) = 3 * v / (x - c) := congrArg (fun t : ℝ => t / (x - c)) hH5
      _ = 3 * v / w := by simp (disch := omega) only [hD1]
      _ = 3 * (v / w) := by have hz1 : w ≠ 0 := r20_2; field
  -- 3. substitute w = x − c (D1) into line 2
  have r28_1 : w ≠ 0 := by exact s1
  exact Eq.subst (motive := (fun t : ℝ => u / (x - c) = 3 * (v / t))) hD1 s2

end Parley.Tests.Elaborator.ADivisorOnBothSidesOfADefine.ADivisorOnBothSidesOfADefine
