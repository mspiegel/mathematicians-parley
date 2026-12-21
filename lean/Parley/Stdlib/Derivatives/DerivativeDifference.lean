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
public import Parley.Stdlib.Derivatives.DerivativePointInDomain
public import Parley.Stdlib.Derivatives.IntervalInBoth
public import Parley.Stdlib.Derivatives.IntervalMember

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.DerivativeDifference

theorem derivative_difference (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (E : Set ℝ) (hH2 : E ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH3 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH4 : Set.MapsTo g E (Set.univ : Set ℝ)) (c : ℝ) (L : ℝ) (M : ℝ) (hH8 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) (hH9 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - M) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D ∩ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((f - g) x - (f - g) c) / (x - c) - (L - M)) < ε))) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D ∩ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((f - g) x - (f - g) c) / (x - c) - (L - M)) < ε)) := by
    intro ε
    intro hA1
    -- 1. inequalities
    have s1 : ε / 2 > 0 := by linarith only [hA1]
    -- 2. D1, from H8
    have s2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := hH8
    -- 3. D1 f := g, L := M, from H9
    have s3 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - M) < ε)) := hH9
    -- 4. instantiate ε := ε/2 in line 2, from 1
    have s4 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε / 2) := by exact (s2 (ε / 2) s1)
    -- 5. instantiate ε := ε/2 in line 3, from 1
    have s5 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - M) < ε / 2) := by exact (s3 (ε / 2) s1)
    -- 6. obtain p from line 4
    obtain ⟨p, ⟨⟨s6a, s6b⟩, s6c⟩⟩ := s4
    -- 7. obtain q from line 5
    obtain ⟨q, ⟨⟨s7a, s7b⟩, s7c⟩⟩ := s5
    -- 8. substitute
    have s8 : (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ D := by
      have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
      have row1 : (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ D := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ t)) c1 s6b
      exact row1
    -- 9. substitute
    have s9 : (Set.Ioo (c - q) (c + q) : Set ℝ) ⊆ E := by
      have c1 : E = E := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := E) (f := g) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
      have row1 : (Set.Ioo (c - q) (c + q) : Set ℝ) ⊆ E := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (c - q) (c + q) : Set ℝ) ⊆ t)) c1 s7b
      exact row1
    set m : ℝ := min p q with hD6
    -- 10. mun:lt-min z := 0, x := p, y := q, from D6, 6, 7
    have s10 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := p) (y := q))).mpr ⟨s6a, s7a⟩
    -- 11. mun:interval-in-both a := c, from D6, 8, 9
    have s11 : (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ D ∩ E := by
      simp only [hD6] at ⊢
      push_cast at ⊢
      (have h := (Parley.Stdlib.Derivatives.IntervalInBoth.interval_in_both (D := D) (E := E) (a := c) (p := p) (q := q) s8 s9); push_cast at h; exact h)
    -- 12. substitute
    have s12 : (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ D ∩ E := by
      have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row1 : (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ D ∩ E := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ t ∩ E)) c1 s11
      have c2 : E = E := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := E) (f := g) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row2 : (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ D ∩ E := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ D ∩ t)) c2 row1
      have c3 : D ∩ E = D ∩ E := by exact (Parley.Items.Stdlib.Functions.mun_function_difference_domain (X := D) (f := f) (Y := E) (g := g)).symm
      have row3 : (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ D ∩ E := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ t)) c3 row2
      exact row3
    -- 13. mun:derivative-point-in-domain, from H1, H8
    have s13 : c ∈ D := by exact (Parley.Stdlib.Derivatives.DerivativePointInDomain.derivative_point_in_domain (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (c := c) (L := L) hH8)
    -- 14. mun:derivative-point-in-domain D := E, f := g, L := M, from H2, H9
    have s14 : c ∈ E := by exact (Parley.Stdlib.Derivatives.DerivativePointInDomain.derivative_point_in_domain (D := E) hH2 (f := g) (Set.mapsTo_univ _ _) (c := c) (L := M) hH9)
    -- 15. restate 6
    have s15 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < p → abs ((f x - f c) / (x - c) - L) < ε / 2 := by exact s6c
    -- 16. restate 7
    have s16 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < q → abs ((g x - g c) / (x - c) - M) < ε / 2 := by exact s7c
    -- 17. proof
    have s17 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < m → abs (((f - g) x - (f - g) c) / (x - c) - (L - M)) < ε := by
      intro x
      intro hA2
      -- 17.1. mun:lt-min z := |x − c|, x := p, y := q, from A2, D6
      have s17_1a : abs (x - c) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := p) (y := q))).mp hA2.2).1
      have s17_1b : abs (x - c) < q := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := p) (y := q))).mp hA2.2).2
      -- 17.2. mun:interval-member a := c, δ := m, from A2
      have s17_2 : x ∈ (Set.Ioo (c - m) (c + m) : Set ℝ) := by exact (Parley.Stdlib.Derivatives.IntervalMember.interval_member (x := x) (a := c) (δ := m) hA2.2)
      -- 17.3. mun:in-subset, from 11, 17.2
      have s17_3 : x ∈ D ∩ E := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - m) (c + m) : Set ℝ)) (Y := D ∩ E) (u := x) s11 s17_2)
      -- 17.4. def:intersection, from 17.3
      have s17_4a : x ∈ D := by exact (((Parley.Items.Stdlib.Sets.def_intersection (Y := D) (Z := E) (u := x))).mp s17_3).1
      have s17_4b : x ∈ E := by exact (((Parley.Items.Stdlib.Sets.def_intersection (Y := D) (Z := E) (u := x))).mp s17_3).2
      -- 17.5. mun:abs-positive x := x − c, from A2
      have s17_5 : x - c ≠ 0 := by
        have hI : x - c ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (x : ℂ) - (c : ℂ)))).mpr (by exact_mod_cast gt_iff_lt.mpr hA2.1))
        exact hI
      -- 17.6. instantiate x := x in line 15, from A2, 17.1
      have s17_6 : abs ((f x - f c) / (x - c) - L) < ε / 2 := by exact (s15 x ⟨hA2.1, s17_1a⟩)
      -- 17.7. instantiate x := x in line 16, from A2, 17.1
      have s17_7 : abs ((g x - g c) / (x - c) - M) < ε / 2 := by exact (s16 x ⟨hA2.1, s17_1b⟩)
      -- 17.8. mun:function-difference-value, from H3, H4, 17.4
      have s17_8 : (f - g) x = f x - g x := by exact (Parley.Items.Stdlib.Functions.mun_function_difference_value (f := f) (g := g) (X := D) (Y := E) (x := x) s17_4a s17_4b)
      -- 17.9. mun:function-difference-value x := c, from H3, H4, 13, 14
      have s17_9 : (f - g) c = f c - g c := by exact (Parley.Items.Stdlib.Functions.mun_function_difference_value (f := f) (g := g) (X := D) (Y := E) (x := c) s13 s14)
      -- 17.10. algebra, from 17.5
      have s17_10 : (f x - g x - (f c - g c)) / (x - c) - (L - M) = (f x - f c) / (x - c) - L + -((g x - g c) / (x - c) - M) := by have hz1 : x - c ≠ 0 := s17_5; field
      -- 17.11. inequalities, from 17.6, 17.7
      have r1005_1 : x - c ≠ 0 := by exact s17_5
      have s17_11 : abs ((f x - f c) / (x - c) - L) + abs ((g x - g c) / (x - c) - M) < ε / 2 + ε / 2 := by linarith only [s17_6, s17_7]
      -- 17.12. mun:abs-negative x := (g(x) − g(c))/(x − c) − M
      have r1011_1 : x - c ≠ 0 := by exact s17_5
      have s17_12 : abs (-((g x - g c) / (x - c) - M)) = abs ((g x - g c) / (x - c) - M) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_negative (x := (g x - g c) / (x - c) - M))
      -- 17.13. calculation
      have r1016_3 : x - c ≠ 0 := by exact s17_5
      calc abs (((f - g) x - (f - g) c) / (x - c) - (L - M)) = abs ((f x - g x - (f - g) c) / (x - c) - (L - M)) := congrArg (fun t : ℝ => abs ((t - (f - g) c) / (x - c) - (L - M))) s17_8
        _ = abs ((f x - g x - (f c - g c)) / (x - c) - (L - M)) := congrArg (fun t : ℝ => abs ((f x - g x - t) / (x - c) - (L - M))) s17_9
        _ = abs ((f x - f c) / (x - c) - L + -((g x - g c) / (x - c) - M)) := congrArg (fun t : ℝ => abs t) s17_10
        _ ≤ abs ((f x - f c) / (x - c) - L) + abs (-((g x - g c) / (x - c) - M)) := by exact (Parley.Items.Stdlib.Numbers.thm_triangle_inequality (a := (f x - f c) / (x - c) - L) (b := -((g x - g c) / (x - c) - M)))
        _ = abs ((f x - f c) / (x - c) - L) + abs ((g x - g c) / (x - c) - M) := congrArg (fun t : ℝ => abs ((f x - f c) / (x - c) - L) + t) s17_12
        _ < ε / 2 + ε / 2 := s17_11
        _ = ε := by ring1
    -- 18. exhibit, from 10, 12, 17
    exact ⟨m, ⟨⟨s10, s12⟩, s17⟩⟩
  -- the suffices line. D1 f := f − g, L := L − M, from G
  exact hG

end Parley.Stdlib.Derivatives.DerivativeDifference
