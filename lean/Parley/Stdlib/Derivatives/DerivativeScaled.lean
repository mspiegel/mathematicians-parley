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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.DerivativePointInDomain
public import Parley.Stdlib.Derivatives.IntervalMember
public import Parley.Stdlib.Limits.BoundedTimesSmall

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.DerivativeScaled

theorem derivative_scaled (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (c : ℝ) (L : ℝ) (k : ℝ) (hH6 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((((fun _ : ℝ => (k : ℝ)) * f) x - ((fun _ : ℝ => (k : ℝ)) * f) c) / (x - c) - k * L) < ε))) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((((fun _ : ℝ => (k : ℝ)) * f) x - ((fun _ : ℝ => (k : ℝ)) * f) c) / (x - c) - k * L) < ε)) := by
    intro ε
    intro hA1
    -- 1. mun:abs-nonneg x := k
    have s1 : abs k ≥ 0 := by
      have hI : abs k ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (k : ℂ))))
      exact hI
    set d : ℝ := abs k + 1 with hD6
    -- 2. inequalities, from D6, 1
    have s2 : d > 0 := by linarith only [s1, hD6]
    -- 3. inequalities, from D6
    have s3 : abs k < d := by linarith only [hD6]
    -- 4. mun:quotient-positive x := ε, y := d, from A1, 2
    have s4 : ε / d > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := ε) (y := d) hA1 s2)
    -- 5. D1, from H6
    have s5 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := hH6
    -- 6. instantiate ε := ε/d in line 5, from 4
    have r1070_1 : d ≠ 0 := ne_of_gt (by linarith only [s2])
    have s6 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε / d) := by exact (s5 (ε / d) s4)
    -- 7. obtain p from line 6
    obtain ⟨p, ⟨⟨s7a, s7b⟩, s7c⟩⟩ := s6
    -- 8. mun:number-times-function-domain c := k
    have s8 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_number_times_function_domain (X := D) (f := f) (c := k))
    -- 9. restate 7
    have s9 : (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ D := by exact s7b
    -- 10. substitute the domain of k·f = the domain of f (line 8) into line 9
    have s10 : (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ D := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ t)) s8.symm s9
    -- 11. substitute
    have s11 : (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ D := by
      have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
      have row1 : (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ D := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ t)) c1 s9
      exact row1
    -- 12. mun:derivative-point-in-domain, from H1, H6
    have s12 : c ∈ D := by exact (Parley.Stdlib.Derivatives.DerivativePointInDomain.derivative_point_in_domain (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (c := c) (L := L) hH6)
    -- 13. restate 7
    have s13 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < p → abs ((f x - f c) / (x - c) - L) < ε / d := by exact s7c
    -- 14. proof
    have s14 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < p → abs ((((fun _ : ℝ => (k : ℝ)) * f) x - ((fun _ : ℝ => (k : ℝ)) * f) c) / (x - c) - k * L) < ε := by
      intro x
      intro hA2
      -- 14.1. mun:interval-member a := c, δ := p, from A2
      have s14_1 : x ∈ (Set.Ioo (c - p) (c + p) : Set ℝ) := by exact (Parley.Stdlib.Derivatives.IntervalMember.interval_member (x := x) (a := c) (δ := p) hA2.2)
      -- 14.2. mun:in-subset, from 11, 14.1
      have s14_2 : x ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - p) (c + p) : Set ℝ)) (Y := D) (u := x) s11 s14_1)
      -- 14.3. mun:abs-positive x := x − c, from A2
      have s14_3 : x - c ≠ 0 := by
        have hI : x - c ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (x : ℂ) - (c : ℂ)))).mpr (by exact_mod_cast gt_iff_lt.mpr hA2.1))
        exact hI
      -- 14.4. instantiate x := x in line 13, from A2
      have r1111_1 : d ≠ 0 := ne_of_gt (by linarith only [s2])
      have s14_4 : abs ((f x - f c) / (x - c) - L) < ε / d := by exact (s13 x hA2)
      -- 14.5. mun:bounded-times-small C := k, u := (f(x) − f(c))/(x − c) − L, K := d, d := ε/d, from 2, 3, 14.4
      have r1115_1 : x - c ≠ 0 := by exact s14_3
      have s14_5 : abs (k * ((f x - f c) / (x - c) - L)) < d * (ε / d) := by exact (Parley.Stdlib.Limits.BoundedTimesSmall.bounded_times_small (C := k) (u := (f x - f c) / (x - c) - L) (K := d) (d := ε / d) s2 s3 s14_4)
      -- 14.6. mun:number-times-function-value c := k, from 14.2
      have s14_6 : ((fun _ : ℝ => (k : ℝ)) * f) x = k * f x := by exact (Parley.Items.Stdlib.Functions.mun_number_times_function_value (f := f) (X := D) (x := x) (c := k) s14_2)
      -- 14.7. mun:number-times-function-value c := k, x := c, from 12
      have s14_7 : ((fun _ : ℝ => (k : ℝ)) * f) c = k * f c := by exact (Parley.Items.Stdlib.Functions.mun_number_times_function_value (f := f) (X := D) (x := c) (c := k) s12)
      -- 14.8. algebra, from 14.3
      have s14_8 : (k * f x - k * f c) / (x - c) - k * L = k * ((f x - f c) / (x - c) - L) := by have hz1 : x - c ≠ 0 := s14_3; field
      -- 14.9. calculation
      have r1131_1 : x - c ≠ 0 := by exact s14_3
      have r1131_2 : d ≠ 0 := ne_of_gt (by linarith only [s2])
      calc abs ((((fun _ : ℝ => (k : ℝ)) * f) x - ((fun _ : ℝ => (k : ℝ)) * f) c) / (x - c) - k * L) = abs ((k * f x - ((fun _ : ℝ => (k : ℝ)) * f) c) / (x - c) - k * L) := congrArg (fun t : ℝ => abs ((t - ((fun _ : ℝ => (k : ℝ)) * f) c) / (x - c) - k * L)) s14_6
        _ = abs ((k * f x - k * f c) / (x - c) - k * L) := congrArg (fun t : ℝ => abs ((k * f x - t) / (x - c) - k * L)) s14_7
        _ = abs (k * ((f x - f c) / (x - c) - L)) := congrArg (fun t : ℝ => abs t) s14_8
        _ < d * (ε / d) := s14_5
        _ = ε := by have hz1 : d ≠ 0 := r1131_2; field
    -- 15. exhibit, from 7, 10, 14
    exact ⟨p, ⟨⟨s7a, s10⟩, s14⟩⟩
  -- the suffices line. D1 f := k·f, L := k·L, from G
  exact hG

end Parley.Stdlib.Derivatives.DerivativeScaled
