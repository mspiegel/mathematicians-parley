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
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.DerivativePointInDomain
public import Parley.Stdlib.Derivatives.DerivativeProduct
public import Parley.Stdlib.Derivatives.IntervalMember

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.DerivativeProductByRule

theorem derivative_product_by_rule (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH3 : Set.MapsTo g D (Set.univ : Set ℝ)) (h : ℝ → ℝ) (hH4 : Set.MapsTo h D (Set.univ : Set ℝ)) (c : ℝ) (L : ℝ) (M : ℝ) (hH8 : ∀ x ∈ D, h x = f x * g x) (hH9 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) (hH10 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - M) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - (L * g c + f c * M)) < ε))) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - (L * g c + f c * M)) < ε)) := by
    intro ε
    intro hA1
    -- 1. thm:derivative-product E := D, from H1, H9, H10
    have s1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D ∩ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((f * g) x - (f * g) c) / (x - c) - (L * g c + f c * M)) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeProduct.derivative_product (D := D) hH1 (E := D) hH1 (f := f) (Set.mapsTo_univ _ _) (g := g) (Set.mapsTo_univ _ _) (c := c) (L := L) (M := M) hH9 hH10)
    -- 2. D1 f := f·g, L := L·g(c) + f(c)·M, from 1
    have s2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D ∩ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((f * g) x - (f * g) c) / (x - c) - (L * g c + f c * M)) < ε)) := s1
    -- 3. instantiate ε := ε in line 2, from A1
    have s3 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D ∩ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((f * g) x - (f * g) c) / (x - c) - (L * g c + f c * M)) < ε) := by exact (s2 ε hA1)
    -- 4. obtain p from line 3
    obtain ⟨p, ⟨⟨s4a, s4b⟩, s4c⟩⟩ := s3
    -- 5. substitute
    have s5 : (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ D := by
      have c1 : D ∩ D = D ∩ D := by exact (Parley.Items.Stdlib.Functions.mun_function_product_domain (X := D) (f := f) (Y := D) (g := g))
      have row1 : (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ D ∩ D := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ t)) c1 s4b
      have c2 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
      have row2 : (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ D ∩ D := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ t ∩ D)) c2 row1
      have c3 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := g) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
      have row3 : (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ D ∩ D := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ D ∩ t)) c3 row2
      have c4 : D ∩ D = D := by exact (Parley.Items.Stdlib.Sets.mun_intersection_self (Y := D))
      have row4 : (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ D := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ t)) c4 row3
      exact row4
    -- 6. substitute
    have s6 : (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ D := by
      have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := h) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row1 : (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ D := Eq.subst (motive := (fun t : Set ℝ => (Set.Ioo (c - p) (c + p) : Set ℝ) ⊆ t)) c1 s5
      exact row1
    -- 7. mun:derivative-point-in-domain, from H1, H9
    have s7 : c ∈ D := by exact (Parley.Stdlib.Derivatives.DerivativePointInDomain.derivative_point_in_domain (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (c := c) (L := L) hH9)
    -- 8. mun:function-product-value x := c, from H2, H3, 7
    have s8 : (f * g) c = f c * g c := by exact (Parley.Items.Stdlib.Functions.mun_function_product_value (f := f) (g := g) (X := D) (Y := D) (x := c) s7 s7)
    -- 9. instantiate x := c in H8, from 7
    have s9 : h c = f c * g c := by exact (hH8 c s7)
    -- 10. restate 4
    have s10 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < p → abs (((f * g) x - (f * g) c) / (x - c) - (L * g c + f c * M)) < ε := by exact s4c
    -- 11. proof
    have s11 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < p → abs ((h x - h c) / (x - c) - (L * g c + f c * M)) < ε := by
      intro x
      intro hA2
      -- 11.1. mun:interval-member a := c, δ := p, from A2
      have s11_1 : x ∈ (Set.Ioo (c - p) (c + p) : Set ℝ) := by exact (Parley.Stdlib.Derivatives.IntervalMember.interval_member (x := x) (a := c) (δ := p) hA2.2)
      -- 11.2. mun:in-subset, from 5, 11.1
      have s11_2 : x ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - p) (c + p) : Set ℝ)) (Y := D) (u := x) s5 s11_1)
      -- 11.3. mun:abs-positive x := x − c, from A2
      have s11_3 : x - c ≠ 0 := by
        have hI : x - c ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (x : ℂ) - (c : ℂ)))).mpr (by exact_mod_cast gt_iff_lt.mpr hA2.1))
        exact hI
      -- 11.4. mun:function-product-value, from H2, H3, 11.2
      have s11_4 : (f * g) x = f x * g x := by exact (Parley.Items.Stdlib.Functions.mun_function_product_value (f := f) (g := g) (X := D) (Y := D) (x := x) s11_2 s11_2)
      -- 11.5. instantiate x := x in H8, from 11.2
      have s11_5 : h x = f x * g x := by exact (hH8 x s11_2)
      -- 11.6. instantiate x := x in line 10, from A2
      have s11_6 : abs (((f * g) x - (f * g) c) / (x - c) - (L * g c + f c * M)) < ε := by exact (s10 x hA2)
      -- 11.7. substitute
      have r1796_1 : x - c ≠ 0 := by exact s11_3
      have c1 : (f * g) x = f x * g x := congrArg (fun t : ℝ => t) s11_4
      have row1 : abs ((f x * g x - (f * g) c) / (x - c) - (L * g c + f c * M)) < ε := Eq.subst (motive := (fun t : ℝ => abs ((t - (f * g) c) / (x - c) - (L * g c + f c * M)) < ε)) c1 s11_6
      have c2 : f x * g x = h x := congrArg (fun t : ℝ => t) s11_5.symm
      have row2 : abs ((h x - (f * g) c) / (x - c) - (L * g c + f c * M)) < ε := Eq.subst (motive := (fun t : ℝ => abs ((t - (f * g) c) / (x - c) - (L * g c + f c * M)) < ε)) c2 row1
      have c3 : (f * g) c = f c * g c := congrArg (fun t : ℝ => t) s8
      have row3 : abs ((h x - f c * g c) / (x - c) - (L * g c + f c * M)) < ε := Eq.subst (motive := (fun t : ℝ => abs ((h x - t) / (x - c) - (L * g c + f c * M)) < ε)) c3 row2
      have c4 : f c * g c = h c := congrArg (fun t : ℝ => t) s9.symm
      have row4 : abs ((h x - h c) / (x - c) - (L * g c + f c * M)) < ε := Eq.subst (motive := (fun t : ℝ => abs ((h x - t) / (x - c) - (L * g c + f c * M)) < ε)) c4 row3
      exact row4
    -- 12. exhibit, from 4, 6, 11
    exact ⟨p, ⟨⟨s4a, s6⟩, s11⟩⟩
  -- the suffices line. D1 f := h, L := L·g(c) + f(c)·M, from G
  exact hG

end Parley.Stdlib.Derivatives.DerivativeProductByRule
