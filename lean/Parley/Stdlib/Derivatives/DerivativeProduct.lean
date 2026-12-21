module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Field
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Continuity.ContinuousAtEpsilon
public import Parley.Stdlib.Continuity.ProductClose
public import Parley.Stdlib.Derivatives.DerivativePointInDomain
public import Parley.Stdlib.Derivatives.DifferentiableContinuous
public import Parley.Stdlib.Derivatives.IntervalInBoth
public import Parley.Stdlib.Derivatives.IntervalMember
public import Parley.Stdlib.Derivatives.IntervalShrinks
public import Parley.Stdlib.Limits.BoundedTimesSmall

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.DerivativeProduct

theorem derivative_product (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (E : Set ℝ) (hH2 : E ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH3 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH4 : Set.MapsTo g E (Set.univ : Set ℝ)) (c : ℝ) (L : ℝ) (M : ℝ) (hH8 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) (hH9 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - M) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D ∩ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((f * g) x - (f * g) c) / (x - c) - (L * g c + f c * M)) < ε))) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D ∩ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((f * g) x - (f * g) c) / (x - c) - (L * g c + f c * M)) < ε)) := by
    intro ε
    intro hA1
    -- 1. mun:derivative-point-in-domain, from H1, H8
    have s1 : c ∈ D := by exact (Parley.Stdlib.Derivatives.DerivativePointInDomain.derivative_point_in_domain (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (c := c) (L := L) hH8)
    -- 2. mun:derivative-point-in-domain D := E, f := g, L := M, from H2, H9
    have s2 : c ∈ E := by exact (Parley.Stdlib.Derivatives.DerivativePointInDomain.derivative_point_in_domain (D := E) hH2 (f := g) (Set.mapsTo_univ _ _) (c := c) (L := M) hH9)
    -- 3. mun:abs-nonneg x := f(c), from H3, 1
    have s3 : abs (f c) ≥ 0 := by
      have hI : abs (f c) ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (f c : ℂ))))
      exact hI
    set B : ℝ := abs (f c) + 1 with hD6
    -- 4. inequalities, from D6, 3
    have s4 : B > 0 := by linarith only [s3, hD6]
    -- 5. inequalities, from D6
    have s5 : abs (f c) < B := by linarith only [hD6]
    -- 6. inequalities
    have s6 : ε / 2 > 0 := by linarith only [hA1]
    -- 7. inequalities
    have s7 : 2 * B > 0 := by linarith only [s4]
    -- 8. mun:quotient-positive x := ε, y := 2·B, from A1, 7
    have s8 : ε / (2 * B) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := ε) (y := 2 * B) hA1 s7)
    -- 9. thm:product-close a := L, b := g(c), ε := ε/2, from H4, 2, 6
    have s9 : ∃ η : ℝ, η > 0 ∧ (∀ u : ℝ, ∀ v : ℝ, abs (u - L) < η ∧ abs (v - g c) < η → abs (u * v - L * g c) < ε / 2) := by exact (Parley.Stdlib.Continuity.ProductClose.product_close (a := L) (b := g c) (ε := ε / 2) s6)
    -- 10. obtain t from line 9
    obtain ⟨t, ⟨s10a, s10b⟩⟩ := s9
    -- 11. restate 10
    have s11 : ∀ u : ℝ, ∀ v : ℝ, abs (u - L) < t ∧ abs (v - g c) < t → abs (u * v - L * g c) < ε / 2 := by exact s10b
    -- 12. thm:differentiable-continuous D := E, f := g, L := M, from H2, H9
    have s12 : c ∈ E ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (g x - g c) < ε))) := by exact (Parley.Stdlib.Derivatives.DifferentiableContinuous.differentiable_continuous (D := E) hH2 (f := g) (Set.mapsTo_univ _ _) (c := c) (L := M) hH9)
    -- 13. thm:continuous-at-epsilon D := E, f := g, from H2, 12
    have s13 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ E, abs (x - c) < δ → abs (g x - g c) < ε)) := by exact (Parley.Stdlib.Continuity.ContinuousAtEpsilon.continuous_at_epsilon (D := E) hH2 (f := g) (Set.mapsTo_univ _ _) (c := c) s12)
    -- 14. instantiate ε := t in line 13, from 10
    have s14 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ E, abs (x - c) < δ → abs (g x - g c) < t) := by exact (s13 t s10a)
    -- 15. obtain w from line 14
    obtain ⟨w, ⟨s15a, s15b⟩⟩ := s14
    -- 16. D1, from H8
    have s16 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := hH8
    -- 17. D1 f := g, L := M, from H9
    have s17 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - M) < ε)) := hH9
    -- 18. instantiate ε := t in line 16, from 10
    have s18 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < t) := by exact (s16 t s10a)
    -- 19. instantiate ε := ε/(2·B) in line 17, from 8
    have r1387_1 : 2 * B ≠ 0 := ne_of_gt (by linarith only [s7])
    have s19 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - M) < ε / (2 * B)) := by exact (s17 (ε / (2 * B)) s8)
    -- 20. obtain p from line 18
    obtain ⟨p, ⟨⟨s20a, s20b⟩, s20c⟩⟩ := s18
    -- 21. obtain q from line 19
    obtain ⟨q, ⟨⟨s21a, s21b⟩, s21c⟩⟩ := s19
    -- 22. substitute
    have s22 : (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ D := by
      have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
      have row1 : (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ D := Eq.subst (motive := (fun u : Set ℝ => (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ u)) c1 s20b
      exact row1
    -- 23. substitute
    have s23 : (Set.Ioo (c - q) (c + q) : Set ℝ) ⊆ E := by
      have c1 : E = E := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := E) (f := g) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
      have row1 : (Set.Ioo (c - q) (c + q) : Set ℝ) ⊆ E := Eq.subst (motive := (fun u : Set ℝ => (Set.Ioo (c - q) (c + q) : Set ℝ) ⊆ u)) c1 s21b
      exact row1
    set n : ℝ := min p q with hD7
    -- 24. mun:lt-min z := 0, x := p, y := q, from D7, 20, 21
    have s24 : 0 < n := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := p) (y := q))).mpr ⟨s20a, s21a⟩
    set m : ℝ := min n w with hD8
    -- 25. mun:lt-min z := 0, x := n, y := w, from D8, 15, 24
    have s25 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := n) (y := w))).mpr ⟨s24, s15a⟩
    -- 26. mun:interval-in-both a := c, from D7, 22, 23
    have s26 : (Set.Ioo (c - n) (c + n) : Set ℝ) ⊆ D ∩ E := by
      simp only [hD7] at ⊢
      push_cast at ⊢
      (have h := (Parley.Stdlib.Derivatives.IntervalInBoth.interval_in_both (D := D) (E := E) (a := c) (p := p) (q := q) s22 s23); push_cast at h; exact h)
    -- 27. mun:interval-shrinks D := D ∩ E, p := n, q := w, from D8, 26
    have s27 : (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ D ∩ E := by
      simp only [hD8] at ⊢
      push_cast at ⊢
      (have h := (Parley.Stdlib.Derivatives.IntervalShrinks.interval_shrinks (D := D ∩ E) (a := c) (p := n) (q := w) s26); push_cast at h; exact h)
    -- 28. substitute
    have s28 : (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ D ∩ E := by
      have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row1 : (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ D ∩ E := Eq.subst (motive := (fun u : Set ℝ => (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ u ∩ E)) c1 s27
      have c2 : E = E := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := E) (f := g) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row2 : (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ D ∩ E := Eq.subst (motive := (fun u : Set ℝ => (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ D ∩ u)) c2 row1
      have c3 : D ∩ E = D ∩ E := by exact (Parley.Items.Stdlib.Functions.mun_function_product_domain (X := D) (f := f) (Y := E) (g := g)).symm
      have row3 : (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ D ∩ E := Eq.subst (motive := (fun u : Set ℝ => (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ u)) c3 row2
      exact row3
    -- 29. restate 20
    have s29 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < p → abs ((f x - f c) / (x - c) - L) < t := by exact s20c
    -- 30. restate 21
    have s30 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < q → abs ((g x - g c) / (x - c) - M) < ε / (2 * B) := by exact s21c
    -- 31. restate 15
    have s31 : ∀ x ∈ E, abs (x - c) < w → abs (g x - g c) < t := by exact s15b
    -- 32. proof
    have s32 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < m → abs (((f * g) x - (f * g) c) / (x - c) - (L * g c + f c * M)) < ε := by
      intro x
      intro hA2
      -- 32.1. mun:lt-min z := |x − c|, x := n, y := w, from A2, D8
      have s32_1a : abs (x - c) < n := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := n) (y := w))).mp hA2.2).1
      have s32_1b : abs (x - c) < w := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := n) (y := w))).mp hA2.2).2
      -- 32.2. mun:lt-min z := |x − c|, x := p, y := q, from D7, 32.1
      have s32_2a : abs (x - c) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := p) (y := q))).mp s32_1a).1
      have s32_2b : abs (x - c) < q := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := p) (y := q))).mp s32_1a).2
      -- 32.3. mun:interval-member a := c, δ := m, from A2
      have s32_3 : x ∈ (Set.Ioo (c - m) (c + m) : Set ℝ) := by exact (Parley.Stdlib.Derivatives.IntervalMember.interval_member (x := x) (a := c) (δ := m) hA2.2)
      -- 32.4. mun:in-subset, from 27, 32.3
      have s32_4 : x ∈ D ∩ E := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - m) (c + m) : Set ℝ)) (Y := D ∩ E) (u := x) s27 s32_3)
      -- 32.5. def:intersection, from 32.4
      have s32_5a : x ∈ D := by exact (((Parley.Items.Stdlib.Sets.def_intersection (Y := D) (Z := E) (u := x))).mp s32_4).1
      have s32_5b : x ∈ E := by exact (((Parley.Items.Stdlib.Sets.def_intersection (Y := D) (Z := E) (u := x))).mp s32_4).2
      -- 32.6. mun:abs-positive x := x − c, from A2
      have s32_6 : x - c ≠ 0 := by
        have hI : x - c ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (x : ℂ) - (c : ℂ)))).mpr (by exact_mod_cast gt_iff_lt.mpr hA2.1))
        exact hI
      -- 32.7. instantiate x := x in line 29, from A2, 32.2
      have s32_7 : abs ((f x - f c) / (x - c) - L) < t := by exact (s29 x ⟨hA2.1, s32_2a⟩)
      -- 32.8. instantiate x := x in line 30, from A2, 32.2
      have r1469_1 : 2 * B ≠ 0 := ne_of_gt (by linarith only [s7])
      have s32_8 : abs ((g x - g c) / (x - c) - M) < ε / (2 * B) := by exact (s30 x ⟨hA2.1, s32_2b⟩)
      -- 32.9. instantiate x := x in line 31, from 32.1, 32.5
      have s32_9 : abs (g x - g c) < t := by exact (s31 x s32_5b s32_1b)
      -- 32.10. instantiate u := (f(x) − f(c))/(x − c), v := g(x) in line 11, from H3, H4, 1, 32.5, 32.6, 32.7, 32.9
      have s32_10 : abs ((f x - f c) / (x - c) * g x - L * g c) < ε / 2 := by exact (s11 ((f x - f c) / (x - c)) (g x) ⟨s32_7, s32_9⟩)
      -- 32.11. calculation
      have r1479_3 : x - c ≠ 0 := by exact s32_6
      have r1479_4 : B ≠ 0 := ne_of_gt (by linarith only [s4])
      have s32_11 : abs (f c * ((g x - g c) / (x - c) - M)) < ε / 2 := by
        calc abs (f c * ((g x - g c) / (x - c) - M)) < B * (ε / (2 * B)) := by exact (Parley.Stdlib.Limits.BoundedTimesSmall.bounded_times_small (C := f c) (u := (g x - g c) / (x - c) - M) (K := B) (d := ε / (2 * B)) s4 s5 s32_8)
          _ = ε / 2 := by have hz1 : B ≠ 0 := r1479_4; have hz2 : x - c ≠ 0 := r1479_3; field
      -- 32.12. mun:function-product-value, from H3, H4, 32.5
      have s32_12 : (f * g) x = f x * g x := by exact (Parley.Items.Stdlib.Functions.mun_function_product_value (f := f) (g := g) (X := D) (Y := E) (x := x) s32_5a s32_5b)
      -- 32.13. mun:function-product-value x := c, from H3, H4, 1, 2
      have s32_13 : (f * g) c = f c * g c := by exact (Parley.Items.Stdlib.Functions.mun_function_product_value (f := f) (g := g) (X := D) (Y := E) (x := c) s1 s2)
      -- 32.14. algebra, from 32.6
      have s32_14 : (f x * g x - f c * g c) / (x - c) - (L * g c + f c * M) = (f x - f c) / (x - c) * g x - L * g c + f c * ((g x - g c) / (x - c) - M) := by have hz1 : x - c ≠ 0 := s32_6; field
      -- 32.15. inequalities, from 32.10, 32.11
      have r1501_1 : x - c ≠ 0 := by exact s32_6
      have s32_15 : abs ((f x - f c) / (x - c) * g x - L * g c) + abs (f c * ((g x - g c) / (x - c) - M)) < ε / 2 + ε / 2 := by linarith only [s32_10, s32_11]
      -- 32.16. calculation
      have r1507_1 : x - c ≠ 0 := by exact s32_6
      calc abs (((f * g) x - (f * g) c) / (x - c) - (L * g c + f c * M)) = abs ((f x * g x - (f * g) c) / (x - c) - (L * g c + f c * M)) := congrArg (fun u : ℝ => abs ((u - (f * g) c) / (x - c) - (L * g c + f c * M))) s32_12
        _ = abs ((f x * g x - f c * g c) / (x - c) - (L * g c + f c * M)) := congrArg (fun u : ℝ => abs ((f x * g x - u) / (x - c) - (L * g c + f c * M))) s32_13
        _ = abs ((f x - f c) / (x - c) * g x - L * g c + f c * ((g x - g c) / (x - c) - M)) := congrArg (fun u : ℝ => abs u) s32_14
        _ ≤ abs ((f x - f c) / (x - c) * g x - L * g c) + abs (f c * ((g x - g c) / (x - c) - M)) := by exact (Parley.Items.Stdlib.Numbers.thm_triangle_inequality (a := (f x - f c) / (x - c) * g x - L * g c) (b := f c * ((g x - g c) / (x - c) - M)))
        _ < ε / 2 + ε / 2 := s32_15
        _ = ε := by ring1
    -- 33. exhibit, from 25, 28, 32
    exact ⟨m, ⟨⟨s25, s28⟩, s32⟩⟩
  -- the suffices line. D1 f := f·g, L := L·g(c) + f(c)·M, from G
  exact hG

end Parley.Stdlib.Derivatives.DerivativeProduct
