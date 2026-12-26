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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Calculus

/-! Written from tests/elaborator/an-interval-between-bound-letters.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnIntervalBetweenBoundLetters.EndsOfTheBlock

theorem ends_of_the_block (f : ℝ → ℝ) :
    (∀ u : ℝ, ∀ v : ℝ, u ≤ v ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ 1) → f u + f v ≤ 2) := by
  -- 1. proof
  intro u
  intro v
  intro hK3
  -- 1.1. def:interval a := u, b := v, x := u, from K3
  have r24_1 : u ≤ u := by linarith
  have s1_1 : u ∈ (Set.Icc u v : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := u) (a := u) (b := v))).mpr ⟨⟨by trivial, r24_1⟩, hK3.1⟩
  -- 1.2. def:interval a := u, b := v, x := v, from K3
  have r28_1 : v ≤ v := by linarith
  have s1_2 : v ∈ (Set.Icc u v : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := v) (a := u) (b := v))).mpr ⟨⟨by trivial, hK3.1⟩, r28_1⟩
  -- 1.3. instantiate w := u in K3, from 1.1
  have s1_3 : f u ≤ 1 := by exact (hK3.2 u s1_1)
  -- 1.4. instantiate w := v in K3, from 1.2
  have s1_4 : f v ≤ 1 := by exact (hK3.2 v s1_2)
  -- 1.5. inequalities, from 1.3, 1.4
  linarith only [s1_3, s1_4]

end Parley.Tests.Elaborator.AnIntervalBetweenBoundLetters.EndsOfTheBlock
