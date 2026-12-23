module

public import Reasoning
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.ContinuousCombination
public import Parley.Stdlib.Derivatives.DerivativeCombination
public import Parley.Stdlib.Derivatives.DerivativeUnique
public import Parley.Stdlib.Derivatives.DerivativeValue
public import Parley.Stdlib.Derivatives.OpenWithinClosed
public import Parley.Stdlib.Derivatives.RolleOnPart

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.CauchyMeanValue

theorem cauchy_mean_value (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (a : ℝ) (b : ℝ) (hH4 : a < b) (hH5 : (Set.Icc a b : Set ℝ) ⊆ D) (f : ℝ → ℝ) (hH6 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH7 : Set.MapsTo g D (Set.univ : Set ℝ)) (hH8 : (Set.Icc a b : Set ℝ) ⊆ D ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (f x - f c) < ε)))) (hH9 : (Set.Icc a b : Set ℝ) ⊆ D ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (g x - g c) < ε)))) (hH10 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) (hH11 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))) :
    (∃ ξ ∈ (Set.Ioo a b : Set ℝ), (f b - f a) * (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) ξ = (g b - g a) * (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) ξ) := by
  -- 1. inequalities
  have s1 : a ≤ b := by linarith only [hH4]
  -- 2. def:interval x := a
  have r4732_1 : a ≤ a := by linarith
  have r4732_2 : a ≤ b := by exact s1
  have s2 : a ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := a) (a := a) (b := b))).mpr ⟨⟨by trivial, r4732_1⟩, r4732_2⟩
  -- 3. def:interval x := b
  have r4737_1 : a ≤ b := by exact s1
  have r4737_2 : b ≤ b := by linarith
  have s3 : b ∈ (Set.Icc a b : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := b) (a := a) (b := b))).mpr ⟨⟨by trivial, r4737_1⟩, r4737_2⟩
  -- 4. mun:in-subset, from H5, 2
  have s4 : a ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc a b : Set ℝ)) (Y := D) (u := a) hH5 s2)
  -- 5. mun:in-subset, from H5, 3
  have s5 : b ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc a b : Set ℝ)) (Y := D) (u := b) hH5 s3)
  -- 6. mun:open-within-closed
  have s6 : (Set.Ioo a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) := by exact (Parley.Stdlib.Derivatives.OpenWithinClosed.open_within_closed (a := a) (b := b))
  set h : ℝ → ℝ := fun x : ℝ => (f b - f a) * g x - (g b - g a) * f x with hD6
  -- 7. membership, from D6
  have s7 : ∀ x ∈ D, True := by intro x h_x; exact by trivial
  -- 8. mun:function-into, from 7
  have s8 : Set.MapsTo h D (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := h) (X := D) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 9. D6
  have s9 : ∀ x ∈ D, h x = (f b - f a) * g x - (g b - g a) * f x := by simp (disch := omega) only [hD6, implies_true]
  -- 10. mun:continuous-combination E := [a, b], f := g, g := f, p := f(b) − f(a), q := g(b) − g(a), from H1, H5, H6, H7, H8, H9, 8, 9
  have s10 : (Set.Icc a b : Set ℝ) ⊆ D ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (h x - h c) < ε))) := by exact (Parley.Stdlib.Derivatives.ContinuousCombination.continuous_combination (D := D) hH1 (f := g) (Set.mapsTo_univ _ _) (g := f) (Set.mapsTo_univ _ _) (h := h) (Set.mapsTo_univ _ _) (p := f b - f a) (q := g b - g a) s9 (E := (Set.Icc a b : Set ℝ)) hH5 hH9 hH8)
  -- 11. D6, from 4
  have s11 : h a = (f b - f a) * g a - (g b - g a) * f a := by simp (disch := omega) only [hD6]
  -- 12. D6, from 5
  have s12 : h b = (f b - f a) * g b - (g b - g a) * f b := by simp (disch := omega) only [hD6]
  -- 13. calculation
  have r4781_5 : a ∈ D := by exact s4
  have r4781_6 : b ∈ D := by exact s5
  have s13 : h a = h b := by
    calc h a = (f b - f a) * g a - (g b - g a) * f a := s11
      _ = (f b - f a) * g b - (g b - g a) * f b := by ring1
      _ = h b := s12.symm
  -- 14. D3 U := (a, b), from H10
  have s14 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := hH10
  -- 15. D3 f := g, U := (a, b), from H11
  have s15 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)) := hH11
  -- 16. proof
  have s16 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - L) < ε)) := by
    intro c hK1
    -- 16.1. mun:in-subset, from K1, 6
    have s16_1 : c ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := c) s6 hK1)
    -- 16.2. mun:in-subset, from H5, 16.1
    have s16_2 : c ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc a b : Set ℝ)) (Y := D) (u := c) hH5 s16_1)
    -- 16.3. instantiate c := c in line 14, from K1
    have s16_3 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := by exact (s14 c hK1)
    -- 16.4. D2, from 16.3
    have s16_4 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := s16_3
    -- 16.5. obtain L from line 16.4
    obtain ⟨L, s16_5⟩ := s16_4
    -- 16.6. instantiate c := c in line 15, from K1
    have s16_6 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)) := by exact (s15 c hK1)
    -- 16.7. D2 f := g, from 16.6
    have s16_7 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)) := s16_6
    -- 16.8. obtain M from line 16.7
    obtain ⟨M, s16_8⟩ := s16_7
    -- 16.9. mun:derivative-combination f := g, g := f, p := f(b) − f(a), q := g(b) − g(a), L := M, M := L, from H1, H6, H7, 8, 9, 16.2, 16.5, 16.8
    have s16_9 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - ((f b - f a) * M - (g b - g a) * L)) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeCombination.derivative_combination (D := D) hH1 (f := g) (Set.mapsTo_univ _ _) (g := f) (Set.mapsTo_univ _ _) (h := h) (Set.mapsTo_univ _ _) (c := c) s16_2 (p := f b - f a) (q := g b - g a) (L := M) (M := L) s9 s16_8 s16_5)
    -- 16.10. D2 f := h, L := (f(b) − f(a))·M − (g(b) − g(a))·L, from 16.9
    exact ⟨(f b - f a) * M - (g b - g a) * L, s16_9⟩
  -- 17. D3 f := h, U := (a, b), from 16
  have s17 : ∀ c ∈ (Set.Ioo a b : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - L) < ε)) := s16
  -- 18. obtain ξ: thm:rolle-on-part f := h, from H1, H4, H5, 8, 10, 13, 17
  obtain ⟨ξ, s18a, s18b⟩ := (Parley.Stdlib.Derivatives.RolleOnPart.rolle_on_part (D := D) hH1 (a := a) (b := b) hH4 hH5 (f := h) (Set.mapsTo_univ _ _) s10 s17 s13)
  -- 19. mun:in-subset, from 6, 18
  have s19 : ξ ∈ (Set.Icc a b : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo a b : Set ℝ)) (Y := (Set.Icc a b : Set ℝ)) (u := ξ) s6 s18a)
  -- 20. mun:in-subset, from H5, 19
  have s20 : ξ ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Icc a b : Set ℝ)) (Y := D) (u := ξ) hH5 s19)
  -- 21. instantiate c := ξ in line 14, from 18
  have s21 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((f x - f ξ) / (x - ξ) - L) < ε)) := by exact (s14 ξ s18a)
  -- 22. D2 c := ξ, from 21
  have s22 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((f x - f ξ) / (x - ξ) - L) < ε)) := s21
  -- 23. obtain L from line 22
  obtain ⟨L, s23⟩ := s22
  -- 24. instantiate c := ξ in line 15, from 18
  have s24 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((g x - g ξ) / (x - ξ) - L) < ε)) := by exact (s15 ξ s18a)
  -- 25. D2 f := g, c := ξ, from 24
  have s25 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((g x - g ξ) / (x - ξ) - L) < ε)) := s24
  -- 26. obtain M from line 25
  obtain ⟨M, s26⟩ := s25
  -- 27. thm:derivative-value c := ξ, from H1, H6, 23
  have s27 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) ξ = L := by exact (Parley.Stdlib.Derivatives.DerivativeValue.derivative_value (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (c := ξ) (L := L) s23).2
  -- 28. thm:derivative-value f := g, c := ξ, L := M, from H1, H7, 26
  have s28 : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) ξ = M := by exact (Parley.Stdlib.Derivatives.DerivativeValue.derivative_value (D := D) hH1 (f := g) (Set.mapsTo_univ _ _) (c := ξ) (L := M) s26).2
  -- 29. mun:derivative-combination f := g, g := f, c := ξ, p := f(b) − f(a), q := g(b) − g(a), L := M, M := L, from H1, H6, H7, 8, 9, 20, 23, 26
  have s29 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (ξ - δ) (ξ + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - ξ) ∧ abs (x - ξ) < δ → abs ((h x - h ξ) / (x - ξ) - ((f b - f a) * M - (g b - g a) * L)) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeCombination.derivative_combination (D := D) hH1 (f := g) (Set.mapsTo_univ _ _) (g := f) (Set.mapsTo_univ _ _) (h := h) (Set.mapsTo_univ _ _) (c := ξ) s20 (p := f b - f a) (q := g b - g a) (L := M) (M := L) s9 s26 s23)
  -- 30. thm:derivative-unique f := h, c := ξ, L := 0, M := (f(b) − f(a))·M − (g(b) − g(a))·L, from H1, 8, 18, 29
  have s30 : 0 = (f b - f a) * M - (g b - g a) * L := by exact (Parley.Stdlib.Derivatives.DerivativeUnique.derivative_unique (D := D) hH1 (f := h) (Set.mapsTo_univ _ _) (c := ξ) (L := (0 : ℝ)) (M := (f b - f a) * M - (g b - g a) * L) s18b s29)
  -- 31. algebra, from 30
  have s31 : (f b - f a) * M = (g b - g a) * L := by linear_combination (-1) * s30
  -- 32. substitute
  have s32 : (f b - f a) * (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) ξ = (g b - g a) * (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) ξ := by
    have c1 : M = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) ξ := congrArg (fun t : ℝ => t) s28.symm
    have row1 : (f b - f a) * (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) ξ = (g b - g a) * L := Eq.subst (motive := (fun t : ℝ => (f b - f a) * t = (g b - g a) * L)) c1 s31
    have c2 : L = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) ξ := congrArg (fun t : ℝ => t) s27.symm
    have row2 : (f b - f a) * (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) ξ = (g b - g a) * (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) ξ := by (have h := Eq.subst (motive := (fun t : ℝ => (f b - f a) * (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun d => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - d) < ε)))) ξ = (g b - g a) * t)) c2 row1; push_cast at h ⊢; exact_mod_cast h)
    exact row2
  -- 33. exhibit, from 18, 32
  exact ⟨ξ, s18a, s32⟩

end Parley.Stdlib.Derivatives.CauchyMeanValue
