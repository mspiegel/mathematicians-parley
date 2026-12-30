module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Continuity.ExtremeValue
public import Parley.Stdlib.Continuity.ExtremeValueMinimum
public import Parley.Stdlib.Derivatives.ContinuousRestricted
public import Parley.Stdlib.Derivatives.DerivativeZeroWhereConstant
public import Parley.Stdlib.Derivatives.Fermat
public import Parley.Stdlib.Derivatives.FermatMinimum
public import Parley.Stdlib.Derivatives.InsideIntervalNeighbourhood
public import Parley.Stdlib.Derivatives.IntervalEndOrInside
public import Parley.Stdlib.Derivatives.OpenWithinClosed

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.RolleOnPart

theorem rolle_on_part (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (a : ℝ) (b : ℝ) (hH4 : a < b) (hH5 : (Set.Icc a b : Set ℝ) ⊆ D) (f : ℝ → ℝ) (hH6 : Set.MapsTo f D (Set.univ : Set ℝ)) (hH7 : (Set.Icc a b : Set ℝ) ⊆ D ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε)))) (hH8 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) (hH9 : f a = f b) :
    (∃ ξ ∈ (Set.Ioo a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((f x - f ξ) / (x - ξ) - 0) < ε))) := by
  -- 1. inequalities
  have s1 : a ≤ b := by linarith only [hH4]
  -- 2. def:interval x := a
  have r3680_1 : a ≤ a := by linarith
  have r3680_2 : a ≤ b := by exact s1
  have s2 : a ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := a) (a := a) (b := b))).mpr ⟨⟨by trivial, r3680_1⟩, r3680_2⟩
  -- 3. mun:open-within-closed
  have s3 : (Set.Ioo a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by exact (Parley.Stdlib.Derivatives.OpenWithinClosed.open_within_closed (a := a) (b := b))
  -- 4. mun:subset-transitive X := (a, b), Y := [a, b], Z := D, from H5, 3
  have s4 : (Set.Ioo a b : Set ℝ) ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (Z := D) s3 hH5)
  set! g : ℝ → ℝ := fun x : ℝ => f x with hD6
  -- 5. proof
  have s5 : ∀ x ∈ (Set.Icc a b : Set ℝ), True := by
    intro x hK1
    -- 5.1. mun:in-subset, from H5, K1
    have s5_1 : x ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc a b : Set ℝ)) (Y := D) (u := x) hH5 hK1)
    -- 5.2. membership, from D6, K1
    exact trivial
  -- 6. mun:function-into, from 5
  have s6 : Set.MapsTo g (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := g) (X := (Set.Icc a b : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 7. D6
  have s7 : ∀ x ∈ (Set.Icc a b : Set ℝ), g x = f x := by simp (disch := omega) only [hD6, implies_true]
  -- 8. mun:continuous-restricted E := [a, b], from H1, H5, H7, 6, 7
  have s8 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (g x - g c) < ε))) := by exact (Parley.Stdlib.Derivatives.ContinuousRestricted.continuous_restricted (D := D) hH1 (E := (Set.Icc a b : Set ℝ)) hH5 (f := f) (Set.mapsTo_univ _ _) (g := g) (Set.mapsTo_univ _ _) s7 hH7)
  -- 9. obtain c₁: thm:extreme-value f := g, from 1, 8
  have r3715_1 : Set.MapsTo g (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact s6
  obtain ⟨c₁, s9a, s9b⟩ := (Parley.Stdlib.Continuity.ExtremeValue.extreme_value (a := a) (b := b) s1 (f := g) (Set.mapsTo_univ _ _) s8)
  -- 10. obtain c₂: thm:extreme-value-minimum f := g, from 1, 8
  have r3719_1 : Set.MapsTo g (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) := by exact s6
  obtain ⟨c₂, s10a, s10b⟩ := (Parley.Stdlib.Continuity.ExtremeValueMinimum.extreme_value_minimum (a := a) (b := b) s1 (f := g) (Set.mapsTo_univ _ _) s8)
  -- 11. proof
  have s11 : ∀ x ∈ (Set.Icc a b : Set ℝ), f x ≤ f c₁ := by
    intro x hK2
    -- 11.1. instantiate x := x in line 9, from K2
    have s11_1 : g x ≤ g c₁ := by exact (s9b x hK2)
    -- 11.2. D6, from 9
    have s11_2 : g c₁ = f c₁ := by simp (disch := omega) only [hD6]
    -- 11.3. calculation
    calc f x = g x := (s7 x hK2).symm
      _ ≤ g c₁ := s11_1
      _ = f c₁ := s11_2
  -- 12. proof
  have s12 : ∀ x ∈ (Set.Icc a b : Set ℝ), f c₂ ≤ f x := by
    intro x hK3
    -- 12.1. instantiate x := x in line 10, from K3
    have s12_1 : g c₂ ≤ g x := by exact (s10b x hK3)
    -- 12.2. D6, from 10
    have s12_2 : g c₂ = f c₂ := by simp (disch := omega) only [hD6]
    -- 12.3. calculation
    calc f c₂ = g c₂ := s12_2.symm
      _ ≤ g x := s12_1
      _ = f x := (s7 x hK3)
  -- 13. mun:in-subset, from H5, 9
  have s13 : c₁ ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc a b : Set ℝ)) (Y := D) (u := c₁) hH5 s9a)
  -- 14. mun:in-subset, from H5, 10
  have s14 : c₂ ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc a b : Set ℝ)) (Y := D) (u := c₂) hH5 s10a)
  -- 15. mun:interval-end-or-inside c := c₁, from H1, H5, H9, 1, 9
  have s15 : c₁ ∈ (Set.Ioo a b : Set ℝ) ∨ f c₁ = f a := by exact (Parley.Stdlib.Derivatives.IntervalEndOrInside.interval_end_or_inside (D := D) hH1 (a := a) (b := b) s1 hH5 (f := f) (Set.mapsTo_univ _ _) hH9 (c := c₁) s9a)
  -- 16. mun:interval-end-or-inside c := c₂, from H1, H5, H9, 1, 10
  have s16 : c₂ ∈ (Set.Ioo a b : Set ℝ) ∨ f c₂ = f a := by exact (Parley.Stdlib.Derivatives.IntervalEndOrInside.interval_end_or_inside (D := D) hH1 (a := a) (b := b) s1 hH5 (f := f) (Set.mapsTo_univ _ _) hH9 (c := c₂) s10a)
  -- 17. D3 U := (a, b), from H8
  have s17 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := hH8
  -- 18. cases, from 15
  rcases s15 with hC1 | hC2
  · skip
    -- 18.1. instantiate c := c₁ in line 17, from C1
    have s18_1 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c₁ - δ) (c₁ + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c₁) ∧ abs (x - c₁) < δ → abs ((f x - f c₁) / (x - c₁) - L) < ε)) := by exact (s17 c₁ hC1)
    -- 18.2. D2 c := c₁, from 18.1
    have s18_2 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c₁ - δ) (c₁ + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c₁) ∧ abs (x - c₁) < δ → abs ((f x - f c₁) / (x - c₁) - L) < ε)) := s18_1
    -- 18.3. obtain L from line 18.2
    obtain ⟨L, s18_3⟩ := s18_2
    -- 18.4. obtain r: mun:inside-interval-neighbourhood c := c₁, from C1
    obtain ⟨r, ⟨s18_4a, s18_4b⟩⟩ := (Parley.Stdlib.Derivatives.InsideIntervalNeighbourhood.inside_interval_neighbourhood (a := a) (b := b) (c := c₁) hC1)
    -- 18.5. proof
    have s18_5 : ∀ x ∈ D, abs (x - c₁) < r → f x ≤ f c₁ := by
      intro x hK4
      intro hK5
      -- 18.5.1. mun:in-subset, from H1, K4
      -- 18.5.2. mun:abs-difference-lt c := c₁, δ := r, from K5, 18.5.1
      have s18_5_2 : c₁ - r < x ∧ x < c₁ + r := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := c₁) (δ := r))).mp hK5).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := c₁) (δ := r))).mp hK5).2⟩
      -- 18.5.3. def:open-interval a := c₁ − r, b := c₁ + r, from 18.5.1, 18.5.2
      have s18_5_3 : x ∈ (Set.Ioo (c₁ - r) (c₁ + r) : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := c₁ - r) (b := c₁ + r))).mpr ⟨⟨by trivial, s18_5_2.1⟩, s18_5_2.2⟩
      -- 18.5.4. mun:in-subset, from 18.4, 18.5.3
      have s18_5_4 : x ∈ (Set.Ioo a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c₁ - r) (c₁ + r) : Set ℝ)) (Y := (Set.Ioo a b : Set ℝ)) (u := x) s18_4b s18_5_3)
      -- 18.5.5. mun:in-subset, from 3, 18.5.4
      have s18_5_5 : x ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := x) s3 s18_5_4)
      -- 18.5.6. instantiate x := x in line 11, from 18.5.5
      exact (s11 x s18_5_5)
    -- 18.6. thm:fermat c := c₁, from H1, 13, 18.3, 18.4, 18.5
    have s18_6 : L = 0 := by exact (Parley.Stdlib.Derivatives.Fermat.fermat (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (c := c₁) s13 (L := L) (r := r) s18_4a s18_5 s18_3)
    -- 18.7. substitute L = 0 (line 18.6) into line 18.3
    have s18_7 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c₁ - δ) (c₁ + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c₁) ∧ abs (x - c₁) < δ → abs ((f x - f c₁) / (x - c₁) - 0) < ε)) := Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c₁ - δ) (c₁ + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c₁) ∧ abs (x - c₁) < δ → abs ((f x - f c₁) / (x - c₁) - t) < ε)))) s18_6 s18_3
    -- 18.8. exhibit, from C1, 18.7
    exact ⟨c₁, hC1, s18_7⟩
  · skip
    -- 18.9. cases, from 16
    rcases s16 with hC3 | hC4
    · skip
      -- 18.9.1. instantiate c := c₂ in line 17, from C3
      have s18_9_1 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c₂ - δ) (c₂ + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c₂) ∧ abs (x - c₂) < δ → abs ((f x - f c₂) / (x - c₂) - L) < ε)) := by exact (s17 c₂ hC3)
      -- 18.9.2. D2 c := c₂, from 18.9.1
      have s18_9_2 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c₂ - δ) (c₂ + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c₂) ∧ abs (x - c₂) < δ → abs ((f x - f c₂) / (x - c₂) - L) < ε)) := s18_9_1
      -- 18.9.3. obtain M from line 18.9.2
      obtain ⟨M, s18_9_3⟩ := s18_9_2
      -- 18.9.4. obtain r: mun:inside-interval-neighbourhood c := c₂, from C3
      obtain ⟨r, ⟨s18_9_4a, s18_9_4b⟩⟩ := (Parley.Stdlib.Derivatives.InsideIntervalNeighbourhood.inside_interval_neighbourhood (a := a) (b := b) (c := c₂) hC3)
      -- 18.9.5. proof
      have s18_9_5 : ∀ x ∈ D, abs (x - c₂) < r → f c₂ ≤ f x := by
        intro x hK6
        intro hK7
        -- 18.9.5.1. mun:in-subset, from H1, K6
        -- 18.9.5.2. mun:abs-difference-lt c := c₂, δ := r, from K7, 18.9.5.1
        have s18_9_5_2 : c₂ - r < x ∧ x < c₂ + r := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := c₂) (δ := r))).mp hK7).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := c₂) (δ := r))).mp hK7).2⟩
        -- 18.9.5.3. def:open-interval a := c₂ − r, b := c₂ + r, from 18.9.5.1, 18.9.5.2
        have s18_9_5_3 : x ∈ (Set.Ioo (c₂ - r) (c₂ + r) : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := c₂ - r) (b := c₂ + r))).mpr ⟨⟨by trivial, s18_9_5_2.1⟩, s18_9_5_2.2⟩
        -- 18.9.5.4. mun:in-subset, from 18.9.4, 18.9.5.3
        have s18_9_5_4 : x ∈ (Set.Ioo a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c₂ - r) (c₂ + r) : Set ℝ)) (Y := (Set.Ioo a b : Set ℝ)) (u := x) s18_9_4b s18_9_5_3)
        -- 18.9.5.5. mun:in-subset, from 3, 18.9.5.4
        have s18_9_5_5 : x ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := x) s3 s18_9_5_4)
        -- 18.9.5.6. instantiate x := x in line 12, from 18.9.5.5
        exact (s12 x s18_9_5_5)
      -- 18.9.6. thm:fermat-minimum c := c₂, L := M, from H1, 14, 18.9.3, 18.9.4, 18.9.5
      have s18_9_6 : M = 0 := by exact (Parley.Stdlib.Derivatives.FermatMinimum.fermat_minimum (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (c := c₂) s14 (L := M) (r := r) s18_9_4a s18_9_5 s18_9_3)
      -- 18.9.7. substitute M = 0 (line 18.9.6) into line 18.9.3
      have s18_9_7 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c₂ - δ) (c₂ + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c₂) ∧ abs (x - c₂) < δ → abs ((f x - f c₂) / (x - c₂) - 0) < ε)) := Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c₂ - δ) (c₂ + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c₂) ∧ abs (x - c₂) < δ → abs ((f x - f c₂) / (x - c₂) - t) < ε)))) s18_9_6 s18_9_3
      -- 18.9.8. exhibit, from C3, 18.9.7
      exact ⟨c₂, hC3, s18_9_7⟩
    · skip
      -- 18.9.9. mun:in-subset, from H5, 2
      have s18_9_9 : a ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc a b : Set ℝ)) (Y := D) (u := a) hH5 s2)
      -- 18.9.10. proof
      have s18_9_10 : ∀ x ∈ (Set.Icc a b : Set ℝ), f x = f a := by
        intro x hK8
        -- 18.9.10.1. instantiate x := x in line 11, from K8
        have s18_9_10_1 : f x ≤ f c₁ := by exact (s11 x hK8)
        -- 18.9.10.2. instantiate x := x in line 12, from K8
        have s18_9_10_2 : f c₂ ≤ f x := by exact (s12 x hK8)
        -- 18.9.10.3. substitute f(c₁) = f(a) (C2) into line 18.9.10.1
        have s18_9_10_3 : f x ≤ f a := Eq.subst (motive := (fun t : ℝ => f x ≤ t)) hC2 s18_9_10_1
        -- 18.9.10.4. substitute f(c₂) = f(a) (C4) into line 18.9.10.2
        have s18_9_10_4 : f a ≤ f x := Eq.subst (motive := (fun t : ℝ => t ≤ f x)) hC4 s18_9_10_2
        -- 18.9.10.5. mun:in-subset, from H5, K8
        have s18_9_10_5 : x ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc a b : Set ℝ)) (Y := D) (u := x) hH5 hK8)
        -- 18.9.10.6. antisymmetry, from 18.9.10.3, 18.9.10.4
        exact le_antisymm s18_9_10_3 s18_9_10_4
      set! ξ : ℝ := (a + b) / 2 with hD7
      -- 18.9.11. inequalities
      have s18_9_11 : a < (a + b) / 2 := by linarith only [hH4]
      -- 18.9.12. substitute
      have s18_9_12 : a < ξ := by
        have c1 : (a + b) / 2 = ξ := congrArg (fun t : ℝ => t) hD7.symm
        have row1 : a < ξ := Eq.subst (motive := (fun t : ℝ => a < t)) c1 s18_9_11
        exact row1
      -- 18.9.13. inequalities
      have s18_9_13 : (a + b) / 2 < b := by linarith only [hH4]
      -- 18.9.14. substitute
      have s18_9_14 : ξ < b := by
        have c1 : (a + b) / 2 = ξ := congrArg (fun t : ℝ => t) hD7.symm
        have row1 : ξ < b := Eq.subst (motive := (fun t : ℝ => t < b)) c1 s18_9_13
        exact row1
      -- 18.9.15. def:open-interval x := ξ, from 18.9.12, 18.9.14
      have s18_9_15 : ξ ∈ (Set.Ioo a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_open_interval (x := ξ) (a := a) (b := b))).mpr ⟨⟨by trivial, s18_9_12⟩, s18_9_14⟩
      -- 18.9.16. obtain q: mun:inside-interval-neighbourhood c := ξ, from 18.9.15
      obtain ⟨q, ⟨s18_9_16a, s18_9_16b⟩⟩ := (Parley.Stdlib.Derivatives.InsideIntervalNeighbourhood.inside_interval_neighbourhood (a := a) (b := b) (c := ξ) s18_9_15)
      -- 18.9.17. mun:subset-transitive X := (ξ − q, ξ + q), Y := (a, b), Z := D, from 4, 18.9.16
      have s18_9_17 : (Set.Ioo (ξ - q) (ξ + q) : Set ℝ) ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := (Set.Ioo (ξ - q) (ξ + q) : Set ℝ)) (Y := (Set.Ioo a b : Set ℝ)) (Z := D) s18_9_16b s4)
      -- 18.9.18. mun:in-subset, from 4, 18.9.15
      have s18_9_18 : ξ ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := D) (u := ξ) s4 s18_9_15)
      -- 18.9.19. mun:in-subset, from 3, 18.9.15
      have s18_9_19 : ξ ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := ξ) s3 s18_9_15)
      -- 18.9.20. proof
      have s18_9_20 : ∀ x ∈ (Set.Ioo (ξ - q) (ξ + q) : Set ℝ), f x = f ξ := by
        intro x hK9
        -- 18.9.20.1. mun:in-subset, from K9, 18.9.16
        have s18_9_20_1 : x ∈ (Set.Ioo a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (ξ - q) (ξ + q) : Set ℝ)) (Y := (Set.Ioo a b : Set ℝ)) (u := x) s18_9_16b hK9)
        -- 18.9.20.2. mun:in-subset, from 3, 18.9.20.1
        have s18_9_20_2 : x ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := x) s3 s18_9_20_1)
        -- 18.9.20.3. instantiate x := x in line 18.9.10, from 18.9.20.2
        have s18_9_20_3 : f x = f a := by exact (s18_9_10 x s18_9_20_2)
        -- 18.9.20.4. instantiate x := ξ in line 18.9.10, from 18.9.19
        have s18_9_20_4 : f ξ = f a := by exact (s18_9_10 ξ s18_9_19)
        -- 18.9.20.5. transitivity, from 18.9.20.3, 18.9.20.4
        exact Eq.trans s18_9_20_3 s18_9_20_4.symm
      -- 18.9.21. mun:derivative-zero-where-constant c := ξ, r := q, from H1, 18.9.16, 18.9.17, 18.9.18, 18.9.20
      have s18_9_21 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((f x - f ξ) / (x - ξ) - 0) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeZeroWhereConstant.derivative_zero_where_constant (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (c := ξ) s18_9_18 (r := q) s18_9_16a s18_9_17 s18_9_20)
      -- 18.9.22. exhibit, from 18.9.15, 18.9.21
      exact ⟨ξ, s18_9_15, s18_9_21⟩

end Parley.Stdlib.Derivatives.RolleOnPart
