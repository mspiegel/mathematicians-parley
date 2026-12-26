module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Defs.PartialOrder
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
public import Parley.Items.Stdlib.Calculus

/-! Written from proofs/wiedijk/taylor.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Taylor.BetweenApart

theorem between_apart (c : ℝ) (z : ℝ) (w : ℝ) (hH4 : c < w ∧ w < z ∨ z < w ∧ w < c) :
    w ≠ c := by
  -- 1. def:between-numbers, from H4
  have s1 : c < w ∧ w < z ∨ z < w ∧ w < c := hH4
  -- 2. cases, from 1
  rcases s1 with hC1 | hC2
  · skip
    -- 2.1. restate C1
    have s2_1 : c < w := by exact hC1.1
    -- 2.2. inequalities
    exact ne_of_gt (by linarith only [s2_1])
  · skip
    -- 2.3. restate C2
    have s2_3 : w < c := by exact hC2.2
    -- 2.4. inequalities
    exact ne_of_lt (by linarith only [s2_3])

end Parley.Proofs.Wiedijk.Taylor.BetweenApart
