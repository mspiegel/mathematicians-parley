module

public import Batteries.Tactic.Init
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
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
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Continuity
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Numbers.AbsBounds

/-! Written from corpus/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Continuity.ContinuousBounded

theorem continuous_bounded (a : ℝ) (b : ℝ) (hH3 : a ≤ b) (f : ℝ → ℝ) (hH4 : Set.MapsTo f (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (hH5 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε)))) :
    (∃ B : ℝ, ∀ x ∈ (Set.Icc a b : Set ℝ), f x ≤ B) := by
  set S : Set ℝ := {t ∈ (Set.Icc a b : Set ℝ) | ∃ B : ℝ, ∀ x ∈ (Set.Icc a b : Set ℝ), x ≤ t → f x ≤ B} with hD3
  -- 1. mun:interval-real
  have s1 : (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := a) (b := b))
  -- 2. def:interval x := a, from H3
  have r1837_1 : a ≤ a := by linarith
  have s2 : a ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := a) (a := a) (b := b))).mpr ⟨⟨by trivial, r1837_1⟩, hH3⟩
  -- 3. proof
  have s3 : ∀ x ∈ (Set.Icc a b : Set ℝ), x ≤ a → f x ≤ f a := by
    intro x hK1
    intro hK2
    -- 3.1. def:interval, from K1
    have s3_1 : a ≤ x := by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := x) (a := a) (b := b))).mp hK1).1.2
    -- 3.2. antisymmetry, from K2, 3.1
    have s3_2 : x = a := le_antisymm hK2 s3_1
    -- 3.3. inequalities
    have s3_3 : f a ≤ f a := by linarith
    -- 3.4. substitute x = a (line 3.2) into line 3.3
    exact Eq.subst (motive := (fun t : ℝ => f t ≤ f a)) s3_2.symm s3_3
  -- 4. exhibit, from 3
  have s4 : ∃ B : ℝ, ∀ x ∈ (Set.Icc a b : Set ℝ), x ≤ a → f x ≤ B := ⟨f a, s3⟩
  -- 5. def:set-builder u := a, from D3, 2, 4
  have s5 : a ∈ S := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun t : ℝ => ∃ B : ℝ, ∀ x ∈ (Set.Icc a b : Set ℝ), x ≤ t → f x ≤ B)) (X := (Set.Icc a b : Set ℝ)) (u := a))).mpr ⟨s2, s4⟩
  -- 6. mun:set-builder-subset, from D3
  have s6 : S ⊆ (Set.Icc a b : Set ℝ) := by
    simp only [hD3] at ⊢
    push_cast at ⊢
    (have h := (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun t : ℝ => ∃ B : ℝ, ∀ x ∈ (Set.Icc a b : Set ℝ), x ≤ t → f x ≤ B)) (X := (Set.Icc a b : Set ℝ))); push_cast at h; exact h)
  -- 7. mun:subset-transitive X := S, Y := [a, b], Z := ℝ, from 1, 6
  have s7 : S ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := S) (Y := (Set.Icc a b : Set ℝ)) (Z := (Set.univ : Set ℝ)) s6 s1)
  -- 8. proof
  have s8 : ∀ s ∈ S, s ≤ b := by
    intro s hK3
    -- 8.1. def:set-builder, from D3, K3
    have s8_1 : s ∈ (Set.Icc a b : Set ℝ) := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun t : ℝ => ∃ B : ℝ, ∀ x ∈ (Set.Icc a b : Set ℝ), x ≤ t → f x ≤ B)) (X := (Set.Icc a b : Set ℝ)) (u := s))).mp hK3).1
    -- 8.2. def:interval, from 8.1
    exact (((Parley.Items.Stdlib.Calculus.def_interval (x := s) (a := a) (b := b))).mp s8_1).2
  -- 9. def:upper-bound, from 8
  have s9 : ∀ s ∈ S, s ≤ b := s8
  -- 10. obtain c: axi:completeness, from 5, 7, 9
  obtain ⟨c, s10⟩ := (Parley.Items.Stdlib.Calculus.axi_completeness (S := S) s7 ⟨a, s5, trivial⟩ ⟨b, s9⟩)
  -- 11. def:least-upper-bound, from 10
  have s11a : ∀ s ∈ S, s ≤ c := s10.1
  have s11b : ∀ u : ℝ, (∀ s ∈ S, s ≤ u) → c ≤ u := s10.2
  -- 12. def:upper-bound, from 11
  have s12 : ∀ s ∈ S, s ≤ c := s11a
  -- 13. instantiate s := a in line 12, from 5
  have s13 : a ≤ c := by exact (s12 a s5)
  -- 14. instantiate u := b in line 11, from 9
  have s14 : c ≤ b := by exact (s11b b s9)
  -- 15. def:interval x := c, from 13, 14
  have s15 : c ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := c) (a := a) (b := b))).mpr ⟨⟨by trivial, s13⟩, s14⟩
  -- 16. D2 D := [a, b], from H5
  have s16 : ∀ y ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - y) < δ → abs (f x - f y) < ε)) := hH5.2
  -- 17. instantiate y := c, ε := 1 in line 16, from 15
  have r1907_1 : (1 : ℤ) > 0 := by norm_num
  have s17 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < 1) := by exact (s16 c s15 (1 : ℝ) (by norm_num))
  -- 18. obtain d from line 17
  obtain ⟨d, ⟨s18a, s18b⟩⟩ := s17
  -- 19. inequalities
  have s19 : c - d < c := by linarith only [s18a]
  -- 20. contradiction
  have s20 : ∃ s ∈ S, c - d < s := by
    by_contra hS1
    -- 20.1. proof
    have s20_1 : ∀ s ∈ S, s ≤ c - d := by
      intro s hK4
      by_contra hS2
      -- 20.1.1. mun:in-subset, from K4, 7
      -- 20.1.2. inequalities, from S2, 20.1.1
      have s20_1_2 : c - d < s := by linarith only [hS2]
      -- 20.1.3. exhibit, from K4, 20.1.2
      have s20_1_3 : ∃ s ∈ S, c - d < s := ⟨s, hK4, s20_1_2⟩
      exact hS1 s20_1_3
    -- 20.2. def:upper-bound, from 20.1
    have s20_2 : ∀ s ∈ S, s ≤ c - d := s20_1
    -- 20.3. instantiate u := c − d in line 11, from 20.2
    have s20_3 : c ≤ c - d := by exact (s11b (c - d) s20_2)
    -- 20.4. inequalities, from 19
    have s20_4 : ¬ c ≤ c - d := by linarith only [s19]
    exact s20_4 s20_3
  -- 21. obtain s from line 20
  obtain ⟨s, s21a, s21b⟩ := s20
  -- 22. def:set-builder, from D3, 21
  have s22 : ∃ B : ℝ, ∀ x ∈ (Set.Icc a b : Set ℝ), x ≤ s → f x ≤ B := by
    have hI : ∃ B : ℝ, ∀ x ∈ (Set.Icc a b : Set ℝ), x ≤ s → f x ≤ B := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun t : ℝ => ∃ B : ℝ, ∀ x ∈ (Set.Icc a b : Set ℝ), x ≤ t → f x ≤ B)) (X := (Set.Icc a b : Set ℝ)) (u := s))).mp s21a).2)
    exact hI
  -- 23. obtain e from line 22
  obtain ⟨e, s23⟩ := s22
  -- 24. membership, from H4, 15
  set M : ℝ := max e (f c + 1) with hD4
  -- 25. mun:le-max x := e, y := f(c) + 1, from D4, 24
  have s25a : e ≤ M := by
    simp only [hD4] at ⊢
    exact (Parley.Items.Stdlib.Numbers.mun_le_max_1 (x := e) (y := f c + 1))
  have s25b : f c + 1 ≤ M := by
    simp only [hD4] at ⊢
    exact (Parley.Items.Stdlib.Numbers.mun_le_max_2 (x := e) (y := f c + 1))
  -- 26. mun:quotient-positive x := d, y := 2, from 18
  have s26 : d / 2 > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := d) (y := (2 : ℝ)) s18a (by norm_num))
  -- 27. inequalities
  have s27 : c < c + d / 2 := by linarith only [s26]
  -- 28. inequalities
  have s28 : c + d / 2 < c + d := by linarith only [s26]
  -- 29. proof
  have s29 : ∀ x ∈ (Set.Icc a b : Set ℝ), x ≤ c + d / 2 → f x ≤ M := by
    intro x hK5
    intro hK6
    -- 29.1. axi:excluded-middle
    have s29_1 : x ≤ s ∨ ¬ x ≤ s := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := x ≤ s))
    -- 29.2. cases, from 29.1
    rcases s29_1 with hC1 | hC2
    · skip
      -- 29.2.1. instantiate x := x in line 23, from C1, K5
      have s29_2_1 : f x ≤ e := by exact (s23 x hK5 hC1)
      -- 29.2.2. transitivity, from 29.2.1, 25
      exact le_trans s29_2_1 s25a
    · skip
      -- 29.2.3. inequalities, from C2
      have s29_2_3 : s < x := by linarith only [hC2]
      -- 29.2.4. transitivity, from 21, 29.2.3
      have s29_2_4 : c - d < x := by exact lt_trans s21b s29_2_3
      -- 29.2.5. transitivity, from K6, 28
      have s29_2_5 : x < c + d := by exact lt_of_le_of_lt hK6 s28
      -- 29.2.6. mun:abs-difference-lt δ := d, from 29.2.4, 29.2.5
      have s29_2_6 : abs (x - c) < d := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := c) (δ := d))).mpr ⟨s29_2_4, s29_2_5⟩
      -- 29.2.7. instantiate x := x in line 18, from K5, 29.2.6
      have s29_2_7 : abs (f x - f c) < 1 := by exact (s18b x hK5 s29_2_6)
      -- 29.2.8. mun:abs-bounds x := f(x) − f(c)
      have s29_2_8 : f x - f c ≤ abs (f x - f c) := by exact (Parley.Stdlib.Numbers.AbsBounds.abs_bounds (x := f x - f c)).1
      -- 29.2.9. transitivity, from 29.2.7, 29.2.8
      have s29_2_9 : f x - f c < 1 := by exact lt_of_le_of_lt s29_2_8 s29_2_7
      -- 29.2.10. inequalities
      have s29_2_10 : f x < f c + 1 := by linarith only [s29_2_9]
      -- 29.2.11. transitivity, from 25, 29.2.10
      have s29_2_11 : f x < M := by exact lt_of_lt_of_le s29_2_10 s25b
      -- 29.2.12. inequalities
      linarith only [s29_2_11]
  -- 30. contradiction
  have s30 : b < c + d / 2 := by
    by_contra hS3
    -- 30.1. inequalities, from S3
    have s30_1 : c + d / 2 ≤ b := by linarith only [hS3]
    -- 30.2. transitivity, from 13, 27
    have s30_2 : a < c + d / 2 := by exact lt_of_le_of_lt s13 s27
    -- 30.3. inequalities
    have s30_3 : a ≤ c + d / 2 := by linarith only [s30_2]
    -- 30.4. def:interval x := c + d/2, from 30.1, 30.3
    have s30_4 : c + d / 2 ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := c + d / 2) (a := a) (b := b))).mpr ⟨⟨by trivial, s30_3⟩, s30_1⟩
    -- 30.5. exhibit, from 29
    have s30_5 : ∃ B : ℝ, ∀ x ∈ (Set.Icc a b : Set ℝ), x ≤ c + d / 2 → f x ≤ B := ⟨M, s29⟩
    -- 30.6. def:set-builder u := c + d/2, from D3, 30.4, 30.5
    have s30_6 : c + d / 2 ∈ S := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun t : ℝ => ∃ B : ℝ, ∀ x ∈ (Set.Icc a b : Set ℝ), x ≤ t → f x ≤ B)) (X := (Set.Icc a b : Set ℝ)) (u := c + d / 2))).mpr ⟨s30_4, s30_5⟩
    -- 30.7. instantiate s := c + d/2 in line 12, from 30.6
    have s30_7 : c + d / 2 ≤ c := by exact (s12 (c + d / 2) s30_6)
    -- 30.8. inequalities, from 27
    have s30_8 : ¬ c + d / 2 ≤ c := by linarith only [s27]
    exact s30_8 s30_7
  -- 31. proof
  have s31 : ∀ x ∈ (Set.Icc a b : Set ℝ), f x ≤ M := by
    intro x hK7
    -- 31.1. def:interval, from K7
    have s31_1 : x ≤ b := by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := x) (a := a) (b := b))).mp hK7).2
    -- 31.2. transitivity, from 31.1, 30
    have s31_2 : x < c + d / 2 := by exact lt_of_le_of_lt s31_1 s30
    -- 31.3. inequalities
    have s31_3 : x ≤ c + d / 2 := by linarith only [s31_2]
    -- 31.4. instantiate x := x in line 29, from K7, 31.3
    exact (s29 x hK7 s31_3)
  -- 32. exhibit, from 31
  exact ⟨M, s31⟩

end Parley.Stdlib.Continuity.ContinuousBounded
