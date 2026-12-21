module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Continuity
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Limits
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.DerivativePointInDomain
public import Parley.Stdlib.Derivatives.IntervalMember
public import Parley.Stdlib.Derivatives.IntervalShrinks
public import Parley.Stdlib.Limits.BoundedTimesSmall

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.DifferentiableContinuous

theorem differentiable_continuous (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (c : ℝ) (L : ℝ) (hH5 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) :
    (c ∈ D ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - f c) < ε)))) := by
  -- 1. mun:derivative-point-in-domain, from H1, H5
  have s1 : c ∈ D := by exact (Parley.Stdlib.Derivatives.DerivativePointInDomain.derivative_point_in_domain (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (c := c) (L := L) hH5)
  -- 2. substitute
  have s2 : c ∈ D := by
    have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
    have row1 : c ∈ D := Eq.subst (motive := (fun t : Set ℝ => c ∈ t)) c1 s1
    exact row1
  -- 3. D1, from H5
  have s3 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := hH5
  -- 4. instantiate ε := 1 in line 3
  have r1167_1 : (1 : ℤ) > 0 := by norm_num
  have s4 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < 1) := by exact (s3 (1 : ℝ) (by norm_num))
  -- 5. obtain p from line 4
  obtain ⟨p, ⟨⟨s5a, s5b⟩, s5c⟩⟩ := s4
  -- 6. substitute
  have s6 : (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ D := by
    have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
    have row1 : (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ D := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ t)) c1 s5b
    exact row1
  -- 7. restate 5
  have s7 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < p → abs ((f x - f c) / (x - c) - L) < 1 := by exact s5c
  -- 8. mun:abs-nonneg x := L
  have s8 : abs L ≥ 0 := by
    have hI : abs L ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (L : ℂ))))
    exact hI
  set B : ℝ := abs L + 1 with hD6
  -- 9. inequalities, from D6, 8
  have s9 : B > 0 := by linarith only [s8, hD6]
  -- 10. proof
  have s10 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - f c) < ε)) := by
    intro ε
    intro hA1
    -- 10.1. mun:quotient-positive x := ε, y := B, from A1, 9
    have s10_1 : ε / B > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := ε) (y := B) hA1 s9)
    have r1200_1 : B ≠ 0 := ne_of_gt (by linarith only [s9])
    set s : ℝ := min p (ε / B) with hD7
    -- 10.2. mun:lt-min z := 0, x := p, y := ε/B, from D7, 5, 10.1
    have r1205_1 : B ≠ 0 := ne_of_gt (by linarith only [s9])
    have s10_2 : 0 < s := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := p) (y := ε / B))).mpr ⟨s5a, s10_1⟩
    -- 10.3. mun:interval-shrinks q := ε/B, from D7, 6
    have r1209_1 : B ≠ 0 := ne_of_gt (by linarith only [s9])
    have s10_3 : (Set.Ioo (c - s) (c + s) : Set ℝ) ⊆ D := by
      simp only [hD7] at ⊢
      push_cast at ⊢
      (have h := (Parley.Stdlib.Derivatives.IntervalShrinks.interval_shrinks (D := D) (a := c) (p := p) (q := ε / B) s6); push_cast at h; exact h)
    -- 10.4. mun:difference-subset
    have s10_4 : (Set.Ioo (c - s) (c + s) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.Ioo (c - s) (c + s) : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := (Set.Ioo (c - s) (c + s) : Set ℝ)) (Y := ({c} : Set ℝ)))
    -- 10.5. mun:subset-transitive, from 10.3, 10.4
    have s10_5 : (Set.Ioo (c - s) (c + s) : Set ℝ) \ ({c} : Set ℝ) ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := (Set.Ioo (c - s) (c + s) : Set ℝ) \ ({c} : Set ℝ)) (Y := (Set.Ioo (c - s) (c + s) : Set ℝ)) (Z := D) s10_4 s10_3)
    -- 10.6. substitute
    have s10_6 : (Set.Ioo (c - s) (c + s) : Set ℝ) \ ({c} : Set ℝ) ⊆ D := by
      have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row1 : (Set.Ioo (c - s) (c + s) : Set ℝ) \ ({c} : Set ℝ) ⊆ D := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (c - s) (c + s) : Set ℝ) \ ({c} : Set ℝ) ⊆ t)) c1 s10_5
      exact row1
    -- 10.7. proof
    have s10_7 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < s → abs (f x - f c) < ε := by
      intro x
      intro hA2
      -- 10.7.1. mun:lt-min z := |x − c|, x := p, y := ε/B, from A2, D7
      have r1229_1 : B ≠ 0 := ne_of_gt (by linarith only [s9])
      have s10_7_1a : abs (x - c) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := p) (y := ε / B))).mp hA2.2).1
      have s10_7_1b : abs (x - c) < ε / B := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := p) (y := ε / B))).mp hA2.2).2
      -- 10.7.2. mun:interval-member a := c, δ := s, from A2
      have s10_7_2 : x ∈ (Set.Ioo (c - s) (c + s) : Set ℝ) := by exact (Parley.Stdlib.Derivatives.IntervalMember.interval_member (x := x) (a := c) (δ := s) hA2.2)
      -- 10.7.3. mun:in-subset, from 10.3, 10.7.2
      have s10_7_3 : x ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - s) (c + s) : Set ℝ)) (Y := D) (u := x) s10_3 s10_7_2)
      -- 10.7.4. mun:abs-positive x := x − c, from A2
      have s10_7_4 : x - c ≠ 0 := by
        have hI : x - c ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (x : ℂ) - (c : ℂ)))).mpr (by exact_mod_cast gt_iff_lt.mpr hA2.1))
        exact hI
      -- 10.7.5. instantiate x := x in line 7, from A2, 10.7.1
      have s10_7_5 : abs ((f x - f c) / (x - c) - L) < 1 := by exact (s7 x ⟨hA2.1, s10_7_1a⟩)
      -- 10.7.6. algebra, from 10.7.4
      have s10_7_6 : (f x - f c) / (x - c) - L + L = (f x - f c) / (x - c) := by have hz1 : x - c ≠ 0 := s10_7_4; field
      -- 10.7.7. calculation
      have r1250_1 : x - c ≠ 0 := by exact s10_7_4
      have s10_7_7 : abs ((f x - f c) / (x - c)) ≤ abs ((f x - f c) / (x - c) - L) + abs L := by
        calc abs ((f x - f c) / (x - c)) = abs ((f x - f c) / (x - c) - L + L) := congrArg (fun t : ℝ => abs t) s10_7_6.symm
          _ ≤ abs ((f x - f c) / (x - c) - L) + abs L := by exact (Parley.Items.Stdlib.Numbers.thm_triangle_inequality (a := (f x - f c) / (x - c) - L) (b := L))
      -- 10.7.8. inequalities
      have r1257_1 : x - c ≠ 0 := by exact s10_7_4
      have s10_7_8 : abs ((f x - f c) / (x - c) - L) + abs L < abs L + 1 := by linarith only [s10_7_5]
      -- 10.7.9. calculation
      have r1264_1 : x - c ≠ 0 := by exact s10_7_4
      have s10_7_9 : abs ((f x - f c) / (x - c)) < B := by
        calc abs ((f x - f c) / (x - c)) ≤ abs ((f x - f c) / (x - c) - L) + abs L := s10_7_7
          _ < abs L + 1 := s10_7_8
          _ = B := by simp (disch := omega) only [hD6]
      -- 10.7.10. mun:bounded-times-small C := (f(x) − f(c))/(x − c), u := x − c, K := B, d := ε/B, from 9, 10.7.1, 10.7.9
      have r1271_1 : x - c ≠ 0 := by exact s10_7_4
      have s10_7_10 : abs ((f x - f c) / (x - c) * (x - c)) < B * (ε / B) := by exact (Parley.Stdlib.Limits.BoundedTimesSmall.bounded_times_small (C := (f x - f c) / (x - c)) (u := x - c) (K := B) (d := ε / B) s9 s10_7_9 s10_7_1b)
      -- 10.7.11. algebra, from 10.7.4
      have s10_7_11 : (f x - f c) / (x - c) * (x - c) = f x - f c := by have hz1 : x - c ≠ 0 := s10_7_4; field
      -- 10.7.12. calculation
      have r1281_1 : x - c ≠ 0 := by exact s10_7_4
      have r1281_2 : B ≠ 0 := ne_of_gt (by linarith only [s9])
      calc abs (f x - f c) = abs ((f x - f c) / (x - c) * (x - c)) := congrArg (fun t : ℝ => abs t) s10_7_11.symm
        _ < B * (ε / B) := s10_7_10
        _ = ε := by have hz1 : B ≠ 0 := r1281_2; field
    -- 10.8. exhibit, from 10.2, 10.6, 10.7
    exact ⟨s, ⟨⟨s10_2, s10_6⟩, s10_7⟩⟩
  -- 11. def:limit a := c, L := f(c), from 10
  have s11 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - f c) < ε)) := s10
  -- 12. def:continuous-at, from 2, 11
  exact ⟨s2, s11⟩

end Parley.Stdlib.Derivatives.DifferentiableContinuous
