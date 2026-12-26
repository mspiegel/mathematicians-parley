module

public import Batteries.Tactic.Init
public import Mathlib.Algebra.Group.DivInvMonoid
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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.DerivativeQuotientLeft
public import Parley.Stdlib.Derivatives.DerivativeQuotientRight

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.FermatMinimum

theorem fermat_minimum (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (c : ℝ) (hH3 : c ∈ D) (L : ℝ) (r : ℝ) (hH6 : r > 0) (hH7 : ∀ x ∈ D, abs (x - c) < r → f c ≤ f x) (hH8 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) :
    L = 0 := by
  -- 1. mun:in-subset, from H1, H3
  -- 2. contradiction
  have s2 : L ≤ 0 := by
    by_contra hS
    -- 2.1. inequalities, from S
    have s2_1 : 0 < L := by linarith only [hS]
    -- 2.2. obtain x₁: mun:derivative-quotient-left e := L, from H1, H6, H8, 1, 2.1
    obtain ⟨x₁, s2_2a, ⟨⟨s2_2b, s2_2c⟩, s2_2d⟩⟩ := (Parley.Stdlib.Derivatives.DerivativeQuotientLeft.derivative_quotient_left (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (c := c) (L := L) (e := L) (r := r) s2_1 hH6 hH8)
    -- 2.3. mun:in-subset, from H1, 2.2
    -- 2.4. instantiate x := x₁ in H7, from 2.2
    have s2_4 : f c ≤ f x₁ := by exact (hH7 x₁ s2_2a s2_2b.2)
    -- 2.5. inequalities
    have s2_5 : f c - f x₁ ≤ 0 := by linarith only [s2_4]
    -- 2.6. inequalities
    have s2_6 : 0 < c - x₁ := by linarith only [s2_2c]
    -- 2.7. mun:abs-positive x := x₁ − c, from 1, 2.2, 2.3
    have s2_7 : x₁ - c ≠ 0 := by
      have hI : x₁ - c ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (x₁ : ℂ) - (c : ℂ)))).mpr (by exact_mod_cast gt_iff_lt.mpr s2_2b.1))
      exact hI
    -- 2.8. inequalities
    have s2_8 : c - x₁ ≠ 0 := ne_of_gt (by linarith only [s2_6])
    -- 2.9. calculation
    have s2_9 : (f x₁ - f c) / (x₁ - c) ≤ 0 := by
      calc (f x₁ - f c) / (x₁ - c) = (f c - f x₁) / (c - x₁) := by have hz1 : x₁ - c ≠ 0 := s2_7; have hz2 : c - x₁ ≠ 0 := s2_8; field
        _ ≤ 0 / (c - x₁) := by exact (Parley.Items.Stdlib.Numbers.mun_divide_le (x := f c - f x₁) (y := (0 : ℝ)) (c := c - x₁) s2_5 s2_6)
        _ = 0 := by have hz1 : c - x₁ ≠ 0 := s2_8; field
    -- 2.10. mun:abs-difference-lt x := (f(x₁) − f(c))/(x₁ − c), c := L, δ := L, from 2.2
    have s2_10 : L - L < (f x₁ - f c) / (x₁ - c) ∧ (f x₁ - f c) / (x₁ - c) < L + L := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := (f x₁ - f c) / (x₁ - c)) (c := L) (δ := L))).mp s2_2d).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := (f x₁ - f c) / (x₁ - c)) (c := L) (δ := L))).mp s2_2d).2⟩
    -- 2.11. inequalities, from 2.7, 2.10
    have s2_11 : ¬ (f x₁ - f c) / (x₁ - c) ≤ 0 := by linarith only [s2_10.1]
    exact s2_11 s2_9
  -- 3. contradiction
  have s3 : 0 ≤ L := by
    by_contra hS
    -- 3.1. inequalities, from S
    have s3_1 : L < 0 := by linarith only [hS]
    -- 3.2. inequalities
    have s3_2 : 0 < -L := by linarith only [s3_1]
    -- 3.3. obtain x₂: mun:derivative-quotient-right e := −L, from H1, H6, H8, 1, 3.2
    obtain ⟨x₂, s3_3a, ⟨⟨s3_3b, s3_3c⟩, s3_3d⟩⟩ := (Parley.Stdlib.Derivatives.DerivativeQuotientRight.derivative_quotient_right (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (c := c) (L := L) (e := -L) (r := r) s3_2 hH6 hH8)
    -- 3.4. mun:in-subset, from H1, 3.3
    -- 3.5. instantiate x := x₂ in H7, from 3.3
    have s3_5 : f c ≤ f x₂ := by exact (hH7 x₂ s3_3a s3_3b.2)
    -- 3.6. inequalities
    have s3_6 : 0 ≤ f x₂ - f c := by linarith only [s3_5]
    -- 3.7. inequalities
    have s3_7 : 0 < x₂ - c := by linarith only [s3_3c]
    -- 3.8. mun:abs-positive x := x₂ − c, from 1, 3.3, 3.4
    have s3_8 : x₂ - c ≠ 0 := by
      have hI : x₂ - c ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (x₂ : ℂ) - (c : ℂ)))).mpr (by exact_mod_cast gt_iff_lt.mpr s3_3b.1))
      exact hI
    -- 3.9. mun:quotient-nonneg x := f(x₂) − f(c), y := x₂ − c, from 3.6, 3.7
    have s3_9 : (f x₂ - f c) / (x₂ - c) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_nonneg (x := f x₂ - f c) (y := x₂ - c) s3_6 s3_7)
    -- 3.10. mun:abs-difference-lt x := (f(x₂) − f(c))/(x₂ − c), c := L, δ := −L, from 3.3
    have s3_10 : L - -L < (f x₂ - f c) / (x₂ - c) ∧ (f x₂ - f c) / (x₂ - c) < L + -L := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := (f x₂ - f c) / (x₂ - c)) (c := L) (δ := -L))).mp s3_3d).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := (f x₂ - f c) / (x₂ - c)) (c := L) (δ := -L))).mp s3_3d).2⟩
    -- 3.11. inequalities, from 3.8, 3.10
    have s3_11 : ¬ (f x₂ - f c) / (x₂ - c) ≥ 0 := by linarith only [s3_10.2]
    exact s3_11 s3_9
  -- 4. antisymmetry, from 2, 3
  exact le_antisymm s2 s3

end Parley.Stdlib.Derivatives.FermatMinimum
