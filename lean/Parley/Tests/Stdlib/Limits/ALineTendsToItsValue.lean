module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Limits
public import Parley.Items.Stdlib.Numbers
public import Parley.Stdlib.Limits.PuncturedIntervalReal

/-! Written from tests/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Limits.ALineTendsToItsValue

theorem a_line_tends_to_its_value (g : ℝ → ℝ) (hH2 : ∀ x : ℝ, g x = 2 * x + 1) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (1 - δ) (1 + δ) : Set ℝ) \ ({(1 : ℝ)} : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - 1) ∧ abs (x - 1) < δ → abs (g x - 3) < ε))) := by
  -- 1. proof
  have s1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (1 - δ) (1 + δ) : Set ℝ) \ ({(1 : ℝ)} : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - 1) ∧ abs (x - 1) < δ → abs (g x - 3) < ε)) := by
    intro ε
    intro hA1
    -- 1.1. inequalities
    have s1_1 : ε / 2 > 0 := by linarith only [hA1]
    -- 1.2. proof
    have s1_2 : ∀ x : ℝ, 0 < abs (x - 1) ∧ abs (x - 1) < ε / 2 → abs (g x - 3) < ε := by
      intro x
      intro hA2
      -- 1.2.1. instantiate x := x in H2
      have s1_2_1 : g x = 2 * x + 1 := by exact (hH2 x)
      -- 1.2.2. mun:abs-difference-lt c := 1, δ := ε/2, from A2
      have s1_2_2 : 1 - ε / 2 < x ∧ x < 1 + ε / 2 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := (1 : ℝ)) (δ := ε / 2))).mp hA2.2).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := (1 : ℝ)) (δ := ε / 2))).mp hA2.2).2⟩
      -- 1.2.3. inequalities
      have s1_2_3 : 3 - ε < 2 * x + 1 := by linarith only [s1_2_2.1]
      -- 1.2.4. transitivity, from 1.2.3, 1.2.1
      have s1_2_4 : 3 - ε < g x := by exact LT.lt.trans_eq s1_2_3 s1_2_1.symm
      -- 1.2.5. inequalities
      have s1_2_5 : 2 * x + 1 < 3 + ε := by linarith only [s1_2_2.2]
      -- 1.2.6. transitivity, from 1.2.1, 1.2.5
      have s1_2_6 : g x < 3 + ε := by exact Eq.trans_lt s1_2_1 s1_2_5
      -- 1.2.7. join 1.2.4, 1.2.6
      have s1_2_7 : 3 - ε < g x ∧ g x < 3 + ε := ⟨s1_2_4, s1_2_6⟩
      -- 1.2.8. mun:abs-difference-lt x := g(x), c := 3, δ := ε, from 1.2.7
      exact ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := g x) (c := (3 : ℝ)) (δ := ε))).mpr ⟨s1_2_7.1, s1_2_7.2⟩
    -- 1.3. mun:punctured-interval-real f := g, a := 1, δ := ε/2
    have s1_3 : (Set.Ioo (1 - ε / 2) (1 + ε / 2) : Set ℝ) \ ({(1 : ℝ)} : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Stdlib.Limits.PuncturedIntervalReal.punctured_interval_real (f := g) (a := (1 : ℝ)) (δ := ε / 2))
    -- 1.4. exhibit, from 1.1, 1.2, 1.3
    exact ⟨ε / 2, ⟨⟨s1_1, s1_3⟩, s1_2⟩⟩
  -- 2. def:limit f := g, a := 1, L := 3, from 1
  exact s1

end Parley.Tests.Stdlib.Limits.ALineTendsToItsValue
