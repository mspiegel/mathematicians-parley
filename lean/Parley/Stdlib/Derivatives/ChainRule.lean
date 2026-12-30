module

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
public import Parley.Stdlib.Continuity.ContinuousAtEpsilon
public import Parley.Stdlib.Continuity.ProductClose
public import Parley.Stdlib.Derivatives.DerivativeAsSlope
public import Parley.Stdlib.Derivatives.DifferentiableContinuous
public import Parley.Stdlib.Derivatives.IntervalMember
public import Parley.Stdlib.Derivatives.IntervalShrinks

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.ChainRule

theorem chain_rule (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (E : Set ℝ) (hH2 : E ⊆ (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH3 : Set.MapsTo g D E) (f : ℝ → ℝ) (hH4 : Set.MapsTo f E (Set.univ : Set ℝ)) (h : ℝ → ℝ) (hH5 : Set.MapsTo h D (Set.univ : Set ℝ)) (hH6 : ∀ x ∈ D, h x = f (g x)) (c : ℝ) (hH7 : c ∈ D) (L : ℝ) (M : ℝ) (hH10 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))) (hH11 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (g c - δ) (g c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - g c) ∧ abs (x - g c) < δ → abs ((f x - f (g c)) / (x - g c) - M) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - M * L) < ε))) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - M * L) < ε)) := by
    intro ε
    intro hA1
    -- 1. mun:in-subset, from H1, H7
    -- 2. proof
    have s2 : ∀ x ∈ D, True := by
      intro x hK2
      -- 2.1. mun:in-subset, from H2
      have r5544_1 : g x ∈ E := hH3 hK2
      exact trivial
    -- 3. mun:function-into, from 2
    have s3 : Set.MapsTo g D (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := g) (X := D) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
    -- 4. mun:function-value f := g, x := c, from H7
    have s4 : g c ∈ E := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := D) (E := E) (f := g) (x := c) hH7 hH3)
    -- 5. thm:product-close a := M, b := L, from A1
    have s5 : ∃ η : ℝ, η > 0 ∧ (∀ u : ℝ, ∀ v : ℝ, abs (u - M) < η ∧ abs (v - L) < η → abs (u * v - M * L) < ε) := by exact (Parley.Stdlib.Continuity.ProductClose.product_close (a := M) (b := L) (ε := ε) hA1)
    -- 6. obtain r from line 5
    obtain ⟨r, ⟨s6a, s6b⟩⟩ := s5
    -- 7. thm:derivative-as-slope D := E, d := g(c), η := r, from H2, H11, 4, 6
    have s7 : ∃ δ : ℝ, δ > 0 ∧ (∀ y ∈ E, abs (y - g c) < δ → (∃ u : ℝ, abs (u - M) < r ∧ f y - f (g c) = u * (y - g c))) := by exact (Parley.Stdlib.Derivatives.DerivativeAsSlope.derivative_as_slope (D := E) hH2 (f := f) (Set.mapsTo_univ _ _) (d := g c) s4 (M := M) hH11 (η := r) s6a)
    -- 8. obtain t from line 7
    obtain ⟨t, ⟨s8a, s8b⟩⟩ := s7
    -- 9. thm:differentiable-continuous f := g, from H1, H10, 1
    have s9 : c ∈ D ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (g x - g c) < ε))) := by exact (Parley.Stdlib.Derivatives.DifferentiableContinuous.differentiable_continuous (D := D) hH1 (f := g) (Set.mapsTo_univ _ _) (c := c) (L := L) hH10)
    -- 10. thm:continuous-at-epsilon f := g, from H1, 1, 9
    have s10 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (g x - g c) < ε)) := by exact (Parley.Stdlib.Continuity.ContinuousAtEpsilon.continuous_at_epsilon (D := D) hH1 (f := g) (Set.mapsTo_univ _ _) (c := c) s9)
    -- 11. instantiate ε := t in line 10, from 8
    have s11 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (g x - g c) < t) := by exact (s10 t s8a)
    -- 12. obtain p from line 11
    obtain ⟨p, ⟨s12a, s12b⟩⟩ := s11
    -- 13. D1 f := g, from H10
    have s13 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)) := hH10
    -- 14. instantiate ε := r in line 13, from 6
    have s14 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < r) := by exact (s13 r s6a)
    -- 15. obtain q from line 14
    obtain ⟨q, ⟨⟨s15a, s15b⟩, s15c⟩⟩ := s14
    -- 16. substitute
    have s16 : (Set.Ioo (c - q) (c + q) : Set ℝ) ⊆ D := by
      have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := g) (Y := E) hH3)
      have row1 : (Set.Ioo (c - q) (c + q) : Set ℝ) ⊆ D := by exact s15b
      exact row1
    set! m : ℝ := min q p with hD6
    -- 17. mun:lt-min z := 0, x := q, y := p, from D6, 12, 15
    have s17 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := q) (y := p))).mpr ⟨s15a, s12a⟩
    -- 18. mun:interval-shrinks a := c, p := q, q := p, from D6, H1, 1, 16
    have s18 : (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ D := by exact (Parley.Stdlib.Derivatives.IntervalShrinks.interval_shrinks (D := D) hH1 (a := c) (p := q) (q := p) s16)
    -- 19. substitute
    have s19 : (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ D := by
      have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := h) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
      have row1 : (Set.Ioo (c - m) (c + m) : Set ℝ) ⊆ D := by exact s18
      exact row1
    -- 20. restate 15
    have s20 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < q → abs ((g x - g c) / (x - c) - L) < r := by exact s15c
    -- 21. proof
    have s21 : ∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < m → abs ((h x - h c) / (x - c) - M * L) < ε := by
      intro x
      intro hA2
      -- 21.1. mun:lt-min z := |x − c|, x := q, y := p, from A2, D6, 1
      have s21_1a : abs (x - c) < q := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := q) (y := p))).mp hA2.2).1
      have s21_1b : abs (x - c) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := q) (y := p))).mp hA2.2).2
      -- 21.2. mun:interval-member a := c, δ := m, from A2, 1
      have s21_2 : x ∈ (Set.Ioo (c - m) (c + m) : Set ℝ) := by exact (Parley.Stdlib.Derivatives.IntervalMember.interval_member (x := x) (a := c) (δ := m) hA2.2)
      -- 21.3. mun:in-subset, from 18, 21.2
      have s21_3 : x ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (c - m) (c + m) : Set ℝ)) (Y := D) (u := x) s18 s21_2)
      -- 21.4. mun:abs-positive x := x − c, from A2, 1
      have s21_4 : x - c ≠ 0 := by
        have hI : x - c ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (x : ℂ) - (c : ℂ)))).mpr (by exact_mod_cast gt_iff_lt.mpr hA2.1))
        exact hI
      -- 21.5. mun:function-value f := g, from 21.3
      have s21_5 : g x ∈ E := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := D) (E := E) (f := g) (x := x) s21_3 hH3)
      -- 21.6. instantiate x := x in line 12, from 21.1, 21.3
      have s21_6 : abs (g x - g c) < t := by exact (s12b x s21_3 s21_1b)
      -- 21.7. instantiate y := g(x) in line 8, from 21.5, 21.6
      have s21_7 : ∃ u : ℝ, abs (u - M) < r ∧ f (g x) - f (g c) = u * (g x - g c) := by exact (s8b (g x) s21_5 s21_6)
      -- 21.8. obtain u from line 21.7
      obtain ⟨u, ⟨s21_8a, s21_8b⟩⟩ := s21_7
      -- 21.9. instantiate x := x in line 20, from A2, 21.1
      have s21_9 : abs ((g x - g c) / (x - c) - L) < r := by exact (s20 x ⟨hA2.1, s21_1a⟩)
      -- 21.10. membership, from H7, 1, 3, 21.3, 21.4
      -- 21.11. instantiate u := u, v := (g(x) − g(c))/(x − c) in line 6, from 21.8, 21.9, 21.10
      have r5646_1 : x - c ≠ 0 := by exact s21_4
      have s21_11 : abs (u * ((g x - g c) / (x - c)) - M * L) < ε := by exact (s6b u ((g x - g c) / (x - c)) ⟨s21_8a, s21_9⟩)
      -- 21.12. instantiate x := x in H6, from 21.3
      have s21_12 : h x = f (g x) := by exact (hH6 x s21_3)
      -- 21.13. instantiate x := c in H6, from H7
      have s21_13 : h c = f (g c) := by exact (hH6 c hH7)
      -- 21.14. calculation
      have r5656_1 : x - c ≠ 0 := by exact s21_4
      have s21_14 : (h x - h c) / (x - c) = u * ((g x - g c) / (x - c)) := by
        calc (h x - h c) / (x - c) = (f (g x) - h c) / (x - c) := congrArg (fun w : ℝ => (w - h c) / (x - c)) s21_12
          _ = (f (g x) - f (g c)) / (x - c) := congrArg (fun w : ℝ => (f (g x) - w) / (x - c)) s21_13
          _ = u * (g x - g c) / (x - c) := congrArg (fun w : ℝ => w / (x - c)) s21_8b
          _ = u * ((g x - g c) / (x - c)) := by have hz1 : x - c ≠ 0 := r5656_1; field
      -- 21.15. substitute (h(x) − h(c))/(x − c) = u·((g(x) − g(c))/(x − c)) (line 21.14) into line 21.11
      have r5667_1 : x - c ≠ 0 := by exact s21_4
      exact Eq.subst (motive := (fun w : ℝ => abs (w - M * L) < ε)) s21_14.symm s21_11
    -- 22. exhibit, from 17, 19, 21
    exact ⟨m, ⟨⟨s17, s19⟩, s21⟩⟩
  -- the suffices line. D1 f := h, L := M·L, from G
  exact hG

end Parley.Stdlib.Derivatives.ChainRule
