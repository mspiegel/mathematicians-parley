module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Stdlib.Limits.PuncturedIntervalPoint

/-! Written from tests/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Limits.APointBesideTwo

theorem a_point_beside_two :
    ((0 : ℚ) < abs (2 + 1 / 2 - 2) ∧ (abs (2 + 1 / 2 - 2) : ℚ) < 1) := by
  -- 1. mun:punctured-interval-point a := 2, m := 1
  exact ⟨by
    have hI : (0 : ℚ) < abs (2 + 1 / 2 - 2) := by (have hyp := (((Parley.Stdlib.Limits.PuncturedIntervalPoint.punctured_interval_point (a := (2 : ℝ)) (m := (1 : ℝ)) (by norm_num))).1); rify; exact_mod_cast hyp)
    exact hI, by
    have hI : (abs (2 + 1 / 2 - 2) : ℚ) < 1 := by (have hyp := (((Parley.Stdlib.Limits.PuncturedIntervalPoint.punctured_interval_point (a := (2 : ℝ)) (m := (1 : ℝ)) (by norm_num))).2); rify; exact_mod_cast hyp)
    exact hI⟩

end Parley.Tests.Stdlib.Limits.APointBesideTwo
