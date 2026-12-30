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
public import Mathlib.Order.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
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
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.DerivativeZeroWhereConstant

theorem derivative_zero_where_constant (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (c : ℝ) (hH3 : c ∈ D) (r : ℝ) (hH5 : r > 0) (hH6 : (Set.Ioo (c - r) (c + r) : Set ℝ) ⊆ D) (hH7 : ∀ x ∈ (Set.Ioo (c - r) (c + r) : Set ℝ), f x = f c) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - 0) < ε))) := by
  -- 1. mun:in-subset, from H1, H3
  -- 2. substitute
  have s2 : (Set.Ioo (c - r) (c + r) : Set ℝ) ⊆ D := by
    have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
    have row1 : (Set.Ioo (c - r) (c + r) : Set ℝ) ⊆ D := by exact hH6
    exact row1
  set! L : ℤ := (0 : ℤ) with hD6
  -- 3. proof
  have s3 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - (L : ℝ)) < ε)) := by
    intro ε
    intro hK2
    -- 3.1. proof
    have s3_1 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < r → abs ((f x - f c) / (x - c) - (L : ℝ)) < ε := by
      intro x
      intro hK4
      -- 3.1.1. mun:abs-difference-lt δ := r, from K4, 1
      have s3_1_1 : c - r < x ∧ x < c + r := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := c) (δ := r))).mp hK4.2).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := x) (c := c) (δ := r))).mp hK4.2).2⟩
      -- 3.1.2. def:open-interval a := c − r, b := c + r, from 3.1.1
      have s3_1_2 : x ∈ (Set.Ioo (c - r) (c + r) : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_open_interval (x := x) (a := c - r) (b := c + r))).mpr ⟨⟨by trivial, s3_1_1.1⟩, s3_1_1.2⟩
      -- 3.1.3. instantiate x := x in H7, from 3.1.2
      have s3_1_3 : f x = f c := by exact (hH7 x s3_1_2)
      -- 3.1.4. mun:abs-positive x := x − c, from K4, 1
      have s3_1_4 : x - c ≠ 0 := by
        have hI : x - c ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (x : ℂ) - (c : ℂ)))).mpr (by exact_mod_cast gt_iff_lt.mpr hK4.1))
        exact hI
      -- 3.1.5. calculation
      have r3011_3 : x - c ≠ 0 := by exact s3_1_4
      have s3_1_5 : (f x - f c) / (x - c) = 0 := by
        calc (f x - f c) / (x - c) = (f c - f c) / (x - c) := congrArg (fun t : ℝ => (t - f c) / (x - c)) s3_1_3
          _ = 0 := by have hz1 : x - c ≠ 0 := r3011_3; field
      -- 3.1.6. calculation
      have r3019_1 : x - c ≠ 0 := by exact s3_1_4
      have s3_1_6 : abs ((f x - f c) / (x - c) - (L : ℝ)) = 0 := by
        calc abs ((f x - f c) / (x - c) - (L : ℝ)) = abs (0 - (L : ℝ)) := congrArg (fun t : ℝ => abs (t - (L : ℝ))) s3_1_5
          _ = abs (0 - 0) := by
              have e_w : (L : ℝ) = 0 := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) hD6; push_cast at hyp; linear_combination hyp
              exact congrArg (fun t : ℝ => abs (0 - t)) e_w
          _ = abs 0 := by norm_num
          _ = 0 := by exact_mod_cast Parley.Items.Stdlib.Numbers.mun_abs_zero
      -- 3.1.7. transitivity, from 3.1.6, K2
      have r3027_1 : x - c ≠ 0 := by exact s3_1_4
      exact Eq.trans_lt s3_1_6 hK2
    -- 3.2. exhibit, from H5, 2, 3.1
    exact ⟨r, ⟨⟨hH5, s2⟩, s3_1⟩⟩
  -- 4. D1, from 3
  have s4 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - (L : ℝ)) < ε)) := s3
  -- 5. substitute L = 0 (D6) into line 4
  (have hyp := Eq.subst (motive := (fun t : ℤ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - (t : ℝ)) < ε)))) hD6 s4; push_cast at hyp ⊢; exact_mod_cast hyp)

end Parley.Stdlib.Derivatives.DerivativeZeroWhereConstant
