module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Trigonometry

/-! Written from tests/stdlib/trigonometry.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Trigonometry.TheSineAndItsAngle

theorem the_sine_and_its_angle (t : ℝ) (hH1 : t ∈ (Set.Ioo (0 : ℝ) (Real.pi / 2) : Set ℝ)) :
    Real.sin t < t ∧ t * Real.cos t < Real.sin t := by
  -- 1. thm:sin-below-angle a := t, from H1
  have s1a : Real.sin t < t := by exact (Parley.Items.Stdlib.Trigonometry.thm_sin_below_angle_1 (a := t) hH1)
  have s1b : t * Real.cos t < Real.sin t := by exact (Parley.Items.Stdlib.Trigonometry.thm_sin_below_angle_2 (a := t) hH1)
  exact ⟨s1a, s1b⟩

end Parley.Tests.Stdlib.Trigonometry.TheSineAndItsAngle
