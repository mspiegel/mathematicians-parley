module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from proofs/setmm/no-least-positive.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.NoLeastPositive.NoLeastPositive

theorem no_least_positive :
    ¬ (∃ x : ℝ, 0 < x ∧ ¬ (∃ y : ℝ, 0 < y ∧ y < x)) := by
  -- the theorem. contradiction
  intro hS
  -- 1. obtain x from S
  obtain ⟨x, ⟨s1a, s1b⟩⟩ := hS
  -- 2. inequalities
  have s2 : 0 < x / 2 := by linarith only [s1a]
  -- 3. inequalities
  have s3 : x / 2 < x := by linarith only [s2]
  -- 4. exhibit, from 2, 3
  have s4 : ∃ y : ℝ, 0 < y ∧ y < x := ⟨x / 2, ⟨s2, s3⟩⟩
  exact s1b s4

end Parley.Proofs.Setmm.NoLeastPositive.NoLeastPositive
