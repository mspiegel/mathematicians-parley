module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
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
public import Parley.Items.Stdlib.Trigonometry
public import Parley.Stdlib.Continuity.ContinuousAtEpsilon
public import Parley.Stdlib.Derivatives.DifferentiableContinuous
public import Parley.Stdlib.Trigonometry.DerivativeCosAtZero
public import Parley.Stdlib.Trigonometry.SinOverAngle

/-! Written from corpus/stdlib/trigonometry.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Trigonometry.DerivativeSinAtZero

theorem derivative_sin_at_zero (f : ℝ → ℝ) (hH2 : ∀ x : ℝ, f x = Real.sin x) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (0 - δ) (0 + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - 0) ∧ abs (x - 0) < δ → abs ((f x - f 0) / (x - 0) - 1) < ε))) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (0 - δ) (0 + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - 0) ∧ abs (x - 0) < δ → abs ((f x - f 0) / (x - 0) - 1) < ε)) := by
    intro ε
    intro hA1
    set! k : ℝ → ℝ := fun x : ℝ => Real.cos x with hD1
    -- 1. mun:subset-self
    have s1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
    -- 2. D1
    have s2 : ∀ x : ℝ, k x = Real.cos x := by simp (disch := omega) only [hD1, implies_true]
    -- 3. thm:derivative-cos-at-zero f := k, from 2
    have s3 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (0 - δ) (0 + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - 0) ∧ abs (x - 0) < δ → abs ((k x - k 0) / (x - 0) - 0) < ε)) := by exact (Parley.Stdlib.Trigonometry.DerivativeCosAtZero.derivative_cos_at_zero (f := k) s2)
    -- 4. thm:differentiable-continuous D := ℝ, f := k, c := 0, L := 0, from 1, 3
    have s4 : (0 : ℝ) ∈ (Set.univ : Set ℝ) ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (0 - δ) (0 + δ) : Set ℝ) \ ({(0 : ℝ)} : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - 0) ∧ abs (x - 0) < δ → abs (k x - k 0) < ε))) := by exact (Parley.Stdlib.Derivatives.DifferentiableContinuous.differentiable_continuous (D := (Set.univ : Set ℝ)) s1 (f := k) (Set.mapsTo_univ _ _) (c := (0 : ℝ)) (L := (0 : ℝ)) s3)
    -- 5. thm:continuous-at-epsilon D := ℝ, f := k, c := 0, from 1, 4
    have s5 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - 0) < δ → abs (k x - k 0) < ε)) := by
      have hI : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - 0) < δ → abs (k x - k 0) < ε)) := by (have hyp := ((Parley.Stdlib.Continuity.ContinuousAtEpsilon.continuous_at_epsilon (D := (Set.univ : Set ℝ)) s1 (f := k) (Set.mapsTo_univ _ _) (c := (0 : ℝ)) s4)); simp only [Set.mem_univ, true_implies] at hyp; exact hyp)
      exact hI
    -- 6. instantiate ε := ε in line 5, from A1
    have s6 : ∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - 0) < δ → abs (k x - k 0) < ε) := by exact (s5 ε hA1)
    -- 7. obtain p from line 6
    obtain ⟨p, ⟨s7a, s7b⟩⟩ := s6
    set! m : ℝ := min p (Real.pi / 2) with hD2
    -- 8. real arithmetic
    have s8 : 0 < Real.pi / 2 := by
      have hf1 : 3 < Real.pi := Real.pi_gt_three
      have hf2 : Real.pi < 4 := Real.pi_lt_four
      linarith only [hf1, hf2]
    -- 9. mun:lt-min z := 0, x := p, y := π/2, from D2, 7, 8
    have s9 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := p) (y := Real.pi / 2))).mpr ⟨s7a, s8⟩
    -- 10. mun:open-interval-real a := 0 − m, b := 0 + m
    have s10 : (Set.Ioo (0 - m) (0 + m) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := 0 - m) (b := 0 + m))
    -- 11. substitute
    have s11 : (Set.Ioo (0 - m) (0 + m) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by
      have c1 : (Set.univ : Set ℝ) = (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := (Set.univ : Set ℝ)) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row1 : (Set.Ioo (0 - m) (0 + m) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact s10
      exact row1
    -- 12. calculation
    have s12 : f 0 = 0 := by
      calc f 0 = Real.sin (0 : ℝ) := by exact (hH2 (0 : ℝ))
        _ = 0 := by exact Parley.Items.Stdlib.Trigonometry.mun_sin_zero
    -- 13. calculation
    have s13 : k 0 = 1 := by
      calc k 0 = Real.cos (0 : ℝ) := by simp (disch := omega) only [hD1]
        _ = 1 := by exact Parley.Items.Stdlib.Trigonometry.mun_cos_zero
    -- 14. proof
    have s14 : ∀ x : ℝ, 0 < abs (x - 0) ∧ abs (x - 0) < m → abs ((f x - f 0) / (x - 0) - 1) < ε := by
      intro x
      intro hA2
      -- 14.1. mun:lt-min z := |x|, x := p, y := π/2, from A2, D2
      have s14_1a : abs x < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs x) (x := p) (y := Real.pi / 2))).mp (by simpa only [sub_zero] using hA2.2)).1
      have s14_1b : abs x < Real.pi / 2 := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs x) (x := p) (y := Real.pi / 2))).mp (by simpa only [sub_zero] using hA2.2)).2
      -- 14.2. thm:sin-over-angle, from A2, 14.1
      have s14_2 : Real.cos x < Real.sin x / x ∧ Real.sin x / x < 1 := ⟨by exact ((Parley.Stdlib.Trigonometry.SinOverAngle.sin_over_angle (x := x) ⟨by simpa only [sub_zero] using hA2.1, s14_1b⟩)).1, by exact ((Parley.Stdlib.Trigonometry.SinOverAngle.sin_over_angle (x := x) ⟨by simpa only [sub_zero] using hA2.1, s14_1b⟩)).2⟩
      -- 14.3. mun:abs-positive, from A2
      have s14_3 : x ≠ 0 := by
        have hI : x ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (x : ℂ)))).mpr (by (have hyp := hA2.1; simp only [sub_zero] at hyp ⊢; exact_mod_cast hyp)))
        exact hI
      -- 14.4. instantiate x := x in line 7, from 14.1
      have s14_4 : abs (k x - k 0) < ε := by exact (s7b x (by simpa only [sub_zero] using s14_1a))
      -- 14.5. instantiate x := x in line 2
      have s14_5 : k x = Real.cos x := by exact (s2 x)
      -- 14.6. substitute
      have s14_6 : abs (Real.cos x - 1) < ε := by
        have c1 : k x = Real.cos x := congrArg (fun t : ℝ => t) s14_5
        have row1 : abs (Real.cos x - k 0) < ε := Eq.subst (motive := (fun t : ℝ => abs (t - k 0) < ε)) c1 s14_4
        have c2 : k 0 = 1 := congrArg (fun t : ℝ => t) s13
        have row2 : abs (Real.cos x - 1) < ε := Eq.subst (motive := (fun t : ℝ => abs (Real.cos x - t) < ε)) c2 row1
        exact row2
      -- 14.7. mun:abs-difference-lt x := cos(x), c := 1, δ := ε, from 14.6
      have s14_7 : 1 - ε < Real.cos x := by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := Real.cos x) (c := (1 : ℝ)) (δ := ε))).mp s14_6).1
      -- 14.8. transitivity, from 14.2, 14.7
      have r418_1 : x ≠ 0 := by exact s14_3
      have s14_8 : 1 - ε < Real.sin x / x := by exact lt_trans s14_7 s14_2.1
      -- 14.9. inequalities
      have s14_9 : 1 < 1 + ε := by linarith only [hA1]
      -- 14.10. transitivity, from 14.2, 14.9
      have r428_1 : x ≠ 0 := by exact s14_3
      have s14_10 : Real.sin x / x < 1 + ε := by exact lt_trans s14_2.2 s14_9
      -- 14.11. mun:abs-difference-lt x := sin(x)/x, c := 1, δ := ε, from 14.3, 14.8, 14.10
      have s14_11 : abs (Real.sin x / x - 1) < ε := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := Real.sin x / x) (c := (1 : ℝ)) (δ := ε))).mpr ⟨s14_8, s14_10⟩
      -- 14.12. instantiate x := x in H2
      have s14_12 : f x = Real.sin x := by exact (hH2 x)
      -- 14.13. substitute
      have r438_1 : x ≠ 0 := by exact s14_3
      have c1 : Real.sin x = f x := congrArg (fun t : ℝ => t) s14_12.symm
      have row1 : abs (f x / x - 1) < ε := Eq.subst (motive := (fun t : ℝ => abs (t / x - 1) < ε)) c1 s14_11
      have c2 : f x = f x - f 0 := by (have hyp := (congrArg (fun t : ℝ => f x - t) s12).symm; push_cast [sub_zero] at hyp ⊢; exact_mod_cast hyp)
      have row2 : abs ((f x - f 0) / (x - 0) - 1) < ε := by (have hyp := Eq.subst (motive := (fun t : ℝ => abs (t / x - 1) < ε)) c2 row1; push_cast [sub_zero] at hyp ⊢; exact_mod_cast hyp)
      exact row2
    -- 15. exhibit, from 9, 11, 14
    exact ⟨m, ⟨⟨s9, s11⟩, s14⟩⟩
  -- the suffices line. def:has-derivative c := 0, L := 1, from G
  exact hG

end Parley.Stdlib.Trigonometry.DerivativeSinAtZero
