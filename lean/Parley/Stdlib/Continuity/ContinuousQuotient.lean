module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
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
public import Parley.Items.Stdlib.Continuity
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Continuity.ProductClose
public import Parley.Stdlib.Continuity.ReciprocalClose

/-! Written from corpus/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Continuity.ContinuousQuotient

theorem continuous_quotient (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH3 : Set.MapsTo g D (Set.univ : Set ℝ)) (h : ℝ → ℝ) (hH4 : Set.MapsTo h D (Set.univ : Set ℝ)) (hH5 : D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε)))) (hH6 : D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (g x - g c) < ε)))) (hH7 : ∀ x ∈ D, g x ≠ 0) (hH8 : ∀ x ∈ D, h x = f x / g x) :
    (D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (h x - h c) < ε)))) := by
  -- 1. mun:function-domain, from H4
  have s1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := h) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 2. mun:subset-self
  have s2 : D ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := D))
  -- 3. substitute
  have s3 : D ⊆ D := by
    have c1 : D = D := congrArg (fun t : Set ℝ => t) s1.symm
    have row1 : D ⊆ D := Eq.subst (motive := (fun t : Set ℝ => D ⊆ t)) c1 s2
    exact row1
  -- 4. D2, from H5
  have s4 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε)) := hH5.2
  -- 5. D2 f := g, from H6
  have s5 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (g x - g c) < ε)) := hH6.2
  -- 6. proof
  have s6 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (h x - h c) < ε)) := by
    intro c hK1
    intro ε
    intro hK3
    -- 6.1. instantiate x := c in H7, from K1
    have s6_1 : g c ≠ 0 := by exact (hH7 c hK1)
    -- 6.2. thm:product-close a := f(c), b := 1/g(c), from K3, 6.1
    have s6_2 : ∃ η : ℝ, η > 0 ∧ (∀ u : ℝ, ∀ v : ℝ, abs (u - f c) < η ∧ abs (v - 1 / g c) < η → abs (u * v - f c * (1 / g c)) < ε) := by exact (Parley.Stdlib.Continuity.ProductClose.product_close (a := f c) (b := 1 / g c) (ε := ε) hK3)
    -- 6.3. obtain r from line 6.2
    obtain ⟨r, ⟨s6_3a, s6_3b⟩⟩ := s6_2
    -- 6.4. restate 6.3
    have s6_4 : ∀ u : ℝ, ∀ v : ℝ, abs (u - f c) < r ∧ abs (v - 1 / g c) < r → abs (u * v - f c * (1 / g c)) < ε := by exact s6_3b
    -- 6.5. thm:reciprocal-close b := g(c), ε := r, from 6.1, 6.3
    have s6_5 : ∃ η : ℝ, η > 0 ∧ (∀ v : ℝ, v ≠ 0 ∧ abs (v - g c) < η → abs (1 / v - 1 / g c) < r) := by exact (Parley.Stdlib.Continuity.ReciprocalClose.reciprocal_close (b := g c) (ε := r) s6_1 s6_3a)
    -- 6.6. obtain w from line 6.5
    obtain ⟨w, ⟨s6_6a, s6_6b⟩⟩ := s6_5
    -- 6.7. restate 6.6
    have s6_7 : ∀ v : ℝ, v ≠ 0 ∧ abs (v - g c) < w → abs (1 / v - 1 / g c) < r := by exact s6_6b
    -- 6.8. instantiate ε := r in line 4, from 6.3
    have s6_8 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < r) := by exact ((s4 c hK1) r s6_3a)
    -- 6.9. instantiate ε := w in line 5, from 6.6
    have s6_9 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (g x - g c) < w) := by exact ((s5 c hK1) w s6_6a)
    -- 6.10. obtain p from line 6.8
    obtain ⟨p, ⟨s6_10a, s6_10b⟩⟩ := s6_8
    -- 6.11. obtain q from line 6.9
    obtain ⟨q, ⟨s6_11a, s6_11b⟩⟩ := s6_9
    set m : ℝ := min p q with hD3
    -- 6.12. mun:lt-min z := 0, x := p, y := q, from D3, 6.10, 6.11
    have s6_12 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := p) (y := q))).mpr ⟨s6_10a, s6_11a⟩
    -- 6.13. mun:in-subset, from H1, K1
    -- 6.14. proof
    have s6_14 : ∀ x ∈ D, abs (x - c) < m → abs (h x - h c) < ε := by
      intro x hK4
      intro hK5
      -- 6.14.1. mun:in-subset, from H1, K4
      -- 6.14.2. mun:lt-min z := |x − c|, x := p, y := q, from D3, K5, 6.13, 6.14.1
      have s6_14_2a : abs (x - c) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := p) (y := q))).mp hK5).1
      have s6_14_2b : abs (x - c) < q := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := p) (y := q))).mp hK5).2
      -- 6.14.3. instantiate x := x in line 6.10, from K4, 6.14.2
      have s6_14_3 : abs (f x - f c) < r := by exact (s6_10b x hK4 s6_14_2a)
      -- 6.14.4. instantiate x := x in line 6.11, from K4, 6.14.2
      have s6_14_4 : abs (g x - g c) < w := by exact (s6_11b x hK4 s6_14_2b)
      -- 6.14.5. instantiate x := x in H7, from K4
      have s6_14_5 : g x ≠ 0 := by exact (hH7 x hK4)
      -- 6.14.6. instantiate v := g(x) in line 6.7, from 6.14.4, 6.14.5
      have r1605_2 : g c ≠ 0 := by exact s6_1
      have s6_14_6 : abs (1 / g x - 1 / g c) < r := by exact (s6_7 (g x) ⟨s6_14_5, s6_14_4⟩)
      -- 6.14.7. instantiate u := f(x), v := 1/g(x) in line 6.4, from 6.14.3, 6.14.5, 6.14.6
      have r1610_3 : g c ≠ 0 := by exact s6_1
      have s6_14_7 : abs (f x * (1 / g x) - f c * (1 / g c)) < ε := by exact (s6_4 (f x) (1 / g x) ⟨s6_14_3, s6_14_6⟩)
      -- 6.14.8. algebra, from 6.1, 6.14.5
      have s6_14_8 : f x * (1 / g x) - f c * (1 / g c) = f x / g x - f c / g c := by have hz1 : g x ≠ 0 := s6_14_5; have hz2 : g c ≠ 0 := s6_1; field
      -- 6.14.9. substitute
      have r1623_1 : g x ≠ 0 := by exact s6_14_5
      have r1623_2 : g c ≠ 0 := by exact s6_1
      have s6_14_9 : abs (f x / g x - f c / g c) < ε := by
        have c1 : f x * (1 / g x) - f c * (1 / g c) = f x / g x - f c / g c := congrArg (fun t : ℝ => t) s6_14_8
        have row1 : abs (f x / g x - f c / g c) < ε := Eq.subst (motive := (fun t : ℝ => abs t < ε)) c1 s6_14_7
        exact row1
      -- 6.14.10. instantiate x := x in H8, from K4
      have r1630_1 : g x ≠ 0 := by exact s6_14_5
      have s6_14_10 : h x = f x / g x := by exact (hH8 x hK4)
      -- 6.14.11. instantiate x := c in H8, from K1
      have r1634_1 : g c ≠ 0 := by exact s6_1
      have s6_14_11 : h c = f c / g c := by exact (hH8 c hK1)
      -- 6.14.12. substitute
      have r1638_1 : g x ≠ 0 := by exact s6_14_5
      have r1638_2 : g c ≠ 0 := by exact s6_1
      have c1 : f x / g x = h x := congrArg (fun t : ℝ => t) s6_14_10.symm
      have row1 : abs (h x - f c / g c) < ε := Eq.subst (motive := (fun t : ℝ => abs (t - f c / g c) < ε)) c1 s6_14_9
      have c2 : f c / g c = h c := congrArg (fun t : ℝ => t) s6_14_11.symm
      have row2 : abs (h x - h c) < ε := Eq.subst (motive := (fun t : ℝ => abs (h x - t) < ε)) c2 row1
      exact row2
    -- 6.15. exhibit, from 6.12, 6.14
    exact ⟨m, ⟨s6_12, s6_14⟩⟩
  -- 7. D2 f := h, from 3, 6
  exact ⟨s3, s6⟩

end Parley.Stdlib.Continuity.ContinuousQuotient
