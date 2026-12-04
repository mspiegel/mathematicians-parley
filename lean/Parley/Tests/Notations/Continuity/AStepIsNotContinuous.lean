module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/notations/continuity.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Continuity.AStepIsNotContinuous

theorem a_step_is_not_continuous (f : ℝ → ℝ) (hD1 : ∀ x : ℝ, x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) → f x = (@ite _ (x < 1 / 2) (Classical.propDecidable (x < 1 / 2)) 0 1 : ℝ)) :
    ¬ ContinuousOn f (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := by
  -- 1. def:interval a := 0, b := 1, x := 1/2
  have r22_1 : (0 : ℚ) ≤ 1 / 2 := by norm_num
  have r22_2 : (1 / 2 : ℚ) ≤ 1 := by norm_num
  have s1 : (1 / 2 : ℝ) ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := (1 / 2 : ℝ)) (a := (0 : ℝ)) (b := (1 : ℝ)))).mpr ⟨⟨by trivial, by norm_num⟩, by norm_num⟩
  -- 2. arithmetic
  have s2 : ¬ (1 / 2 : ℚ) < 1 / 2 := by norm_num
  -- 3. D1, from 1, 2
  have s3 : f (1 / 2) = 1 := by simp (disch := omega) only [hD1 _ s1, ite_eq_right (by norm_num : ¬ (1 / 2 : ℝ) < 1 / 2)]
  -- 4. contradiction
  intro hS
  -- 4.1. membership, from D1
  have s4_1 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), True := by intro x h_x; exact by trivial
  -- 4.2. D1
  -- 4.3. def:continuous-on D := [0, 1], from S
  have r43_1 : (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := (0 : ℝ)) (b := (1 : ℝ)))
  have r43_2 : Set.MapsTo f (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := f) (X := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  have s4_3 : ∀ c ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε)) := by exact ((Parley.Items.Stdlib.Calculus.def_continuous_on (f := f) (D := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) r43_1)).mp hS
  -- 4.4. instantiate c := 1/2, ε := 1/2 in line 4.3, from 1
  have r49_1 : (0 : ℚ) < 1 / 2 := by norm_num
  have s4_4 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), abs (x - 1 / 2) < δ → abs (f x - f (1 / 2)) < 1 / 2) := by exact (s4_3 (1 / 2 : ℝ) s1 (1 / 2 : ℝ) (by norm_num))
  -- 4.5. obtain δ from line 4.4
  obtain ⟨δ, ⟨s4_5a, s4_5b⟩⟩ := s4_4
  set m : ℝ := min δ (1 / 2) with hD2
  set x₁ : ℝ := 1 / 2 - m / 2 with hD3
  -- 4.6. mun:lt-min z := 0, x := δ, y := 1/2, from 4.5
  have r66_1 : (0 : ℚ) < 1 / 2 := by norm_num
  have s4_6 : 0 < min δ (1 / 2) := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := δ) (y := (1 / 2 : ℝ)))).mpr ⟨s4_5a, by norm_num⟩
  -- 4.7. mun:min-le x := δ, y := 1/2
  have s4_7a : min δ (1 / 2) ≤ δ := by exact (Parley.Items.Stdlib.Numbers.mun_min_le_1 (x := δ) (y := (1 / 2 : ℝ)))
  have s4_7b : min δ (1 / 2) ≤ 1 / 2 := by exact (Parley.Items.Stdlib.Numbers.mun_min_le_2 (x := δ) (y := (1 / 2 : ℝ)))
  -- 4.8. inequalities
  have s4_8 : 0 < min δ (1 / 2) / 2 := by linarith only [s4_6]
  -- 4.9. inequalities
  have s4_9 : 1 / 2 - min δ (1 / 2) / 2 < 1 / 2 := by linarith only [s4_8]
  -- 4.10. inequalities, from D2, D3, 4.9
  have s4_10 : x₁ < 1 / 2 := by linarith only [s4_9, hD2, hD3]
  -- 4.11. inequalities
  have s4_11 : 1 / 2 - min δ (1 / 2) / 2 ≥ 1 / 4 := by linarith only [s4_7b]
  -- 4.12. inequalities, from 4.10
  have s4_12 : x₁ < 1 := by linarith only [s4_10]
  -- 4.13. def:interval a := 0, b := 1, x := x₁, from D3
  have r98_1 : 0 ≤ x₁ := by linarith only [s4_11, hD2, hD3]
  have r98_2 : x₁ ≤ 1 := by linarith only [s4_12]
  have s4_13 : x₁ ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := x₁) (a := (0 : ℝ)) (b := (1 : ℝ)))).mpr ⟨⟨by trivial, r98_1⟩, r98_2⟩
  -- 4.14. inequalities
  have s4_14 : -δ ≤ -min δ (1 / 2) := by linarith only [s4_7a]
  -- 4.15. mun:abs-difference-lt x := x₁, c := 1/2, from D3
  have r110_1 : 1 / 2 - δ < x₁ := by linarith only [s4_8, s4_14, hD2, hD3]
  have r110_2 : x₁ < 1 / 2 + δ := by linarith only [s4_5a, s4_10]
  have s4_15 : abs (x₁ - 1 / 2) < δ := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x₁) (c := (1 / 2 : ℝ)) (δ := δ))).mpr ⟨r110_1, r110_2⟩
  -- 4.16. instantiate x := x₁ in line 4.5, from 4.13, 4.15
  have s4_16 : abs (f x₁ - f (1 / 2)) < 1 / 2 := by exact (s4_5b x₁ s4_13 s4_15)
  -- 4.17. D1, from 4.10, 4.13
  have s4_17 : f x₁ = 0 := by simp (disch := omega) only [hD1 _ s4_13, ite_eq_left s4_10]
  -- 4.18. substitute f(x₁) = 0 (line 4.17) into line 4.16
  have s4_18 : abs (0 - f (1 / 2)) < 1 / 2 := Eq.subst (motive := (fun t : ℝ => abs (t - f (1 / 2)) < 1 / 2)) s4_17 s4_16
  -- 4.19. substitute f(1/2) = 1 (line 3) into line 4.18
  have s4_19 : (abs (0 - 1) : ℝ) < 1 / 2 := by (have h := Eq.subst (motive := (fun t : ℝ => abs (0 - t) < 1 / 2)) s3 s4_18; revert h; norm_num)
  -- 4.20. arithmetic
  have s4_20 : (0 - 1 : ℤ) < 0 := by norm_num
  -- 4.21. def:abs x := 0 − 1, from 4.20
  have s4_21 : (abs (0 - 1) : ℤ) = -(0 - 1) := by exact (Parley.Items.Stdlib.Numbers.def_abs_2 (x := (0 - 1 : ℤ))) (by norm_num)
  -- 4.22. calculation
  have s4_22 : (-(0 - 1) : ℚ) < 1 / 2 := by
    calc (-(0 - 1) : ℚ) = abs (0 - 1) := by (have h := s4_21.symm; revert h; norm_num)
      _ < 1 / 2 := by (have h := s4_19; revert h; norm_num)
  exact absurd s4_22 (by norm_num)

end Parley.Tests.Notations.Continuity.AStepIsNotContinuous
