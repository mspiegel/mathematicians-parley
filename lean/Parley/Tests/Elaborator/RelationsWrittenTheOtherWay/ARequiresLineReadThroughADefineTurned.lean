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

/-! Written from tests/elaborator/relations-written-the-other-way.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RelationsWrittenTheOtherWay.ARequiresLineReadThroughADefineTurned

theorem a_requires_line_read_through_a_define_turned (a : ℝ) (hH2 : 0 ≠ a + 1) :
    1 = (a + 1) / (a + 1) := by
  set! e : ℝ := a + 1 with hD1
  -- 1. substitute e = a + 1 (D1) into H2
  have s1 : 0 ≠ e := Eq.subst (motive := (fun t : ℝ => 0 ≠ t)) hD1.symm hH2
  -- 2. algebra
  have r227_1 : a + 1 ≠ 0 := by exact Ne.symm s1
  have hz1 : a + 1 ≠ 0 := r227_1; clear * - hz1; field

end Parley.Tests.Elaborator.RelationsWrittenTheOtherWay.ARequiresLineReadThroughADefineTurned
