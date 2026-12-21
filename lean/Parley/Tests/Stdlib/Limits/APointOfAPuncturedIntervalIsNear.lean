module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Stdlib.Limits.PuncturedIntervalDistance

/-! Written from tests/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Limits.APointOfAPuncturedIntervalIsNear

theorem a_point_of_a_punctured_interval_is_near (c : ℝ) (y : ℝ) (hH2 : y ∈ (Set.Ioo (c - 2) (c + 2) : Set ℝ) \ ({c} : Set ℝ)) :
    (0 < abs (y - c) ∧ abs (y - c) < 2) := by
  -- 1. mun:punctured-interval-distance x := y, a := c, δ := 2, from H2
  exact ⟨by exact ((Parley.Stdlib.Limits.PuncturedIntervalDistance.punctured_interval_distance (a := c) (δ := (2 : ℝ)) (x := y) hH2)).1, by exact ((Parley.Stdlib.Limits.PuncturedIntervalDistance.punctured_interval_distance (a := c) (δ := (2 : ℝ)) (x := y) hH2)).2⟩

end Parley.Tests.Stdlib.Limits.APointOfAPuncturedIntervalIsNear
