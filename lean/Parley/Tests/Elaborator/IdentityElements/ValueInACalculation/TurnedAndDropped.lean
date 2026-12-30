module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set

/-! Written from tests/elaborator/identity-elements/value-in-a-calculation.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.IdentityElements.ValueInACalculation.TurnedAndDropped

theorem turned_and_dropped (a : ℝ) (b : ℝ) (x : ℝ) (hH3 : x ∈ (Set.Icc a b : Set ℝ)) :
    1 + (2 * x + 0) = 1 + 2 * x := by
  set! h : ℝ → ℝ := (fun y : ℝ => 2 * y + 0) with hD1
  -- 1. calculation
  have r50_1 : x ∈ (Set.Icc a b : Set ℝ) := by exact hH3
  have s1 : 1 + 2 * x = 1 + h x := by simp (disch := omega) only [hD1]; push_cast; norm_num
  exact s1.symm

end Parley.Tests.Elaborator.IdentityElements.ValueInACalculation.TurnedAndDropped
