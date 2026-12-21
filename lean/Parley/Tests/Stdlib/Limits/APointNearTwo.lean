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
public import Parley.Stdlib.Limits.PuncturedIntervalMember

/-! Written from tests/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Limits.APointNearTwo

theorem a_point_near_two (y : ℝ) (hH2 : 0 < abs (y - 2) ∧ abs (y - 2) < 1) :
    y ∈ (Set.Ioo (2 - 1 : ℝ) (2 + 1 : ℝ) : Set ℝ) \ ({(2 : ℝ)} : Set ℝ) := by
  -- 1. mun:punctured-interval-member x := y, a := 2, δ := 1, from H2
  exact (Parley.Stdlib.Limits.PuncturedIntervalMember.punctured_interval_member (x := y) (a := (2 : ℝ)) (δ := (1 : ℝ)) hH2)

end Parley.Tests.Stdlib.Limits.APointNearTwo
