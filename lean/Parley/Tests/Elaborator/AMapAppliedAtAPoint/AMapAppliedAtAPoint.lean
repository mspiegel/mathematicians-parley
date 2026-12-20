module

public import Mathlib.Algebra.Group.Monoid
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
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-map-applied-at-a-point.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AMapAppliedAtAPoint.AMapAppliedAtAPoint

theorem a_map_applied_at_a_point (h : ℝ → ℝ) (g : ℝ → ℝ) (hH3 : g = (fun x : ℝ => h (x + 1))) :
    g 0 = h (0 + 1) := by
  -- 1. substitute H3
  have s1 : g 0 = (fun x : ℝ => h (x + 1)) 0 := congrArg (fun t : ℝ → ℝ => t 0) hH3
  -- 2. restate 1
  refine (show g 0 = h (0 + 1) ↔ g 0 = h 1 by simp only [zero_add]).mpr ?_
  simpa only [zero_add] using s1

end Parley.Tests.Elaborator.AMapAppliedAtAPoint.AMapAppliedAtAPoint
