module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Numbers

/-! Written from corpus/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Limits.PuncturedIntervalPoint

theorem punctured_interval_point (a : ℝ) (m : ℝ) (hH3 : m > 0) :
    (0 < abs (a + m / 2 - a) ∧ abs (a + m / 2 - a) < m) := by
  -- 1. inequalities
  have s1 : 0 < m / 2 := by linarith only [hH3]
  -- 2. inequalities
  have s2 : m / 2 < m := by linarith only [s1]
  -- 3. algebra
  have s3 : a + m / 2 - a = m / 2 := by ring1
  -- 4. calculation
  have r181_1 : 0 ≤ m / 2 := by linarith only [s1]
  have s4 : abs (a + m / 2 - a) = m / 2 := by
    calc abs (a + m / 2 - a) = abs (m / 2) := congrArg (fun t : ℝ => abs t) s3
      _ = m / 2 := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := m / 2)) r181_1
  -- 5. transitivity, from 1, 4
  have s5 : 0 < abs (a + m / 2 - a) := by exact LT.lt.trans_eq s1 s4.symm
  -- 6. transitivity, from 4, 2
  have s6 : abs (a + m / 2 - a) < m := by exact Eq.trans_lt s4 s2
  -- 7. join 5, 6
  exact ⟨s5, s6⟩

end Parley.Stdlib.Limits.PuncturedIntervalPoint
