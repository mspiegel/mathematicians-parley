module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Basic
public import Mathlib.Order.Interval.Finset.Defs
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
public import Parley.Items.Stdlib.Continuity
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Continuity.ProductClose

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.ContinuousCombination

theorem continuous_combination (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH3 : Set.MapsTo g D (Set.univ : Set ℝ)) (h : ℝ → ℝ) (hH4 : Set.MapsTo h D (Set.univ : Set ℝ)) (p : ℝ) (q : ℝ) (hH7 : ∀ x ∈ D, h x = p * f x - q * g x) (E : Set ℝ) (hH8 : E ⊆ D) (hH9 : E ⊆ D ∧ (∀ c ∈ E, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ E, abs (x - c) < δ → abs (f x - f c) < ε)))) (hH10 : E ⊆ D ∧ (∀ c ∈ E, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ E, abs (x - c) < δ → abs (g x - g c) < ε)))) :
    (E ⊆ D ∧ (∀ c ∈ E, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ E, abs (x - c) < δ → abs (h x - h c) < ε)))) := by
  -- 1. restate H8
  have s1 : E ⊆ D := by exact hH8
  -- 2. substitute
  have s2 : E ⊆ D := by
    have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := h) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
    have row1 : E ⊆ D := Eq.subst (motive := (fun t : Set ℝ => E ⊆ t)) c1 s1
    exact row1
  -- 3. def:continuous-on D := E, from H9
  have s3 : ∀ c ∈ E, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ E, abs (x - c) < δ → abs (f x - f c) < ε)) := hH9.2
  -- 4. def:continuous-on f := g, D := E, from H10
  have s4 : ∀ c ∈ E, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ E, abs (x - c) < δ → abs (g x - g c) < ε)) := hH10.2
  -- 5. algebra
  have s5 : p - p = 0 := by ring1
  -- 6. calculation
  have s6 : abs (p - p) = 0 := by
    calc abs (p - p) = abs 0 := congrArg (fun t : ℝ => abs t) s5
      _ = 0 := by exact_mod_cast Parley.Items.Stdlib.Numbers.mun_abs_zero
  -- 7. algebra
  have s7 : q - q = 0 := by ring1
  -- 8. calculation
  have s8 : abs (q - q) = 0 := by
    calc abs (q - q) = abs 0 := congrArg (fun t : ℝ => abs t) s7
      _ = 0 := by exact_mod_cast Parley.Items.Stdlib.Numbers.mun_abs_zero
  -- 9. proof
  have s9 : ∀ c ∈ E, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ E, abs (x - c) < δ → abs (h x - h c) < ε)) := by
    intro c hK1
    intro ε
    intro hK3
    -- 9.1. mun:in-subset, from H8, K1
    have s9_1 : c ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := E) (Y := D) (u := c) hH8 hK1)
    -- 9.2. mun:in-subset, from H1, 9.1
    -- 9.3. inequalities
    have s9_3 : ε / 2 > 0 := by linarith only [hK3]
    -- 9.4. thm:product-close a := p, b := f(c), ε := ε/2, from 9.3
    have s9_4 : ∃ η : ℝ, η > 0 ∧ (∀ u : ℝ, ∀ v : ℝ, abs (u - p) < η ∧ abs (v - f c) < η → abs (u * v - p * f c) < ε / 2) := by exact (Parley.Stdlib.Continuity.ProductClose.product_close (a := p) (b := f c) (ε := ε / 2) s9_3)
    -- 9.5. obtain r from line 9.4
    obtain ⟨r, ⟨s9_5a, s9_5b⟩⟩ := s9_4
    -- 9.6. thm:product-close a := q, b := g(c), ε := ε/2, from 9.3
    have s9_6 : ∃ η : ℝ, η > 0 ∧ (∀ u : ℝ, ∀ v : ℝ, abs (u - q) < η ∧ abs (v - g c) < η → abs (u * v - q * g c) < ε / 2) := by exact (Parley.Stdlib.Continuity.ProductClose.product_close (a := q) (b := g c) (ε := ε / 2) s9_3)
    -- 9.7. obtain t from line 9.6
    obtain ⟨t, ⟨s9_7a, s9_7b⟩⟩ := s9_6
    -- 9.8. restate 9.5
    have s9_8 : ∀ u : ℝ, ∀ v : ℝ, abs (u - p) < r ∧ abs (v - f c) < r → abs (u * v - p * f c) < ε / 2 := by exact s9_5b
    -- 9.9. restate 9.7
    have s9_9 : ∀ u : ℝ, ∀ v : ℝ, abs (u - q) < t ∧ abs (v - g c) < t → abs (u * v - q * g c) < ε / 2 := by exact s9_7b
    -- 9.10. transitivity, from 6, 9.5
    have s9_10 : abs (p - p) < r := by exact Eq.trans_lt s6 s9_5a
    -- 9.11. transitivity, from 8, 9.7
    have s9_11 : abs (q - q) < t := by exact Eq.trans_lt s8 s9_7a
    -- 9.12. instantiate ε := r in line 3, from K1, 9.5
    have s9_12 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ E, abs (x - c) < δ → abs (f x - f c) < r) := by exact ((s3 c hK1) r s9_5a)
    -- 9.13. obtain d from line 9.12
    obtain ⟨d, ⟨s9_13a, s9_13b⟩⟩ := s9_12
    -- 9.14. instantiate ε := t in line 4, from K1, 9.7
    have s9_14 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ E, abs (x - c) < δ → abs (g x - g c) < t) := by exact ((s4 c hK1) t s9_7a)
    -- 9.15. obtain e from line 9.14
    obtain ⟨e, ⟨s9_15a, s9_15b⟩⟩ := s9_14
    set s : ℝ := min d e with hD6
    -- 9.16. mun:lt-min z := 0, x := d, y := e, from D6, 9.13, 9.15
    have s9_16 : 0 < s := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := d) (y := e))).mpr ⟨s9_13a, s9_15a⟩
    -- 9.17. proof
    have s9_17 : ∀ x ∈ E, abs (x - c) < s → abs (h x - h c) < ε := by
      intro x hK4
      intro hK5
      -- 9.17.1. mun:in-subset, from H8, K4
      have s9_17_1 : x ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := E) (Y := D) (u := x) hH8 hK4)
      -- 9.17.2. mun:in-subset, from H1, 9.17.1
      -- 9.17.3. mun:lt-min z := |x − c|, x := d, y := e, from D6, K5
      have s9_17_3a : abs (x - c) < d := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := d) (y := e))).mp hK5).1
      have s9_17_3b : abs (x - c) < e := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := d) (y := e))).mp hK5).2
      -- 9.17.4. instantiate x := x in line 9.13, from K4, 9.17.3
      have s9_17_4 : abs (f x - f c) < r := by exact (s9_13b x hK4 s9_17_3a)
      -- 9.17.5. instantiate x := x in line 9.15, from K4, 9.17.3
      have s9_17_5 : abs (g x - g c) < t := by exact (s9_15b x hK4 s9_17_3b)
      -- 9.17.6. instantiate u := p, v := f(x) in line 9.8, from 9.10, 9.17.4
      have s9_17_6 : abs (p * f x - p * f c) < ε / 2 := by exact (s9_8 p (f x) ⟨s9_10, s9_17_4⟩)
      -- 9.17.7. instantiate u := q, v := g(x) in line 9.9, from 9.11, 9.17.5
      have s9_17_7 : abs (q * g x - q * g c) < ε / 2 := by exact (s9_9 q (g x) ⟨s9_11, s9_17_5⟩)
      -- 9.17.8. mun:abs-difference-lt x := p·f(x), c := p·f(c), δ := ε/2, from 9.17.6
      have s9_17_8 : p * f c - ε / 2 < p * f x ∧ p * f x < p * f c + ε / 2 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := p * f x) (c := p * f c) (δ := ε / 2))).mp s9_17_6).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := p * f x) (c := p * f c) (δ := ε / 2))).mp s9_17_6).2⟩
      -- 9.17.9. mun:abs-difference-lt x := q·g(x), c := q·g(c), δ := ε/2, from 9.17.7
      have s9_17_9 : q * g c - ε / 2 < q * g x ∧ q * g x < q * g c + ε / 2 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := q * g x) (c := q * g c) (δ := ε / 2))).mp s9_17_7).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := q * g x) (c := q * g c) (δ := ε / 2))).mp s9_17_7).2⟩
      -- 9.17.10. inequalities
      have s9_17_10 : -(q * g c) - ε / 2 < -(q * g x) := by linarith only [s9_17_9.2]
      -- 9.17.11. inequalities
      have s9_17_11 : -(q * g x) < -(q * g c) + ε / 2 := by linarith only [s9_17_9.1]
      -- 9.17.12. inequalities, from 9.17.8, 9.17.10
      have s9_17_12 : p * f c - q * g c - ε < p * f x - q * g x := by linarith only [s9_17_8.1, s9_17_10]
      -- 9.17.13. inequalities, from 9.17.8, 9.17.11
      have s9_17_13 : p * f x - q * g x < p * f c - q * g c + ε := by linarith only [s9_17_8.2, s9_17_11]
      -- 9.17.14. join 9.17.12, 9.17.13
      have s9_17_14 : p * f c - q * g c - ε < p * f x - q * g x ∧ p * f x - q * g x < p * f c - q * g c + ε := ⟨s9_17_12, s9_17_13⟩
      -- 9.17.15. mun:abs-difference-lt x := p·f(x) − q·g(x), c := p·f(c) − q·g(c), δ := ε, from 9.17.14
      have s9_17_15 : abs (p * f x - q * g x - (p * f c - q * g c)) < ε := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := p * f x - q * g x) (c := p * f c - q * g c) (δ := ε))).mpr ⟨s9_17_14.1, s9_17_14.2⟩
      -- 9.17.16. instantiate x := x in H7, from 9.17.1
      have s9_17_16 : h x = p * f x - q * g x := by exact (hH7 x s9_17_1)
      -- 9.17.17. instantiate x := c in H7, from 9.1
      have s9_17_17 : h c = p * f c - q * g c := by exact (hH7 c s9_1)
      -- 9.17.18. substitute
      have c1 : p * f x - q * g x = h x := congrArg (fun u : ℝ => u) s9_17_16.symm
      have row1 : abs (h x - (p * f c - q * g c)) < ε := Eq.subst (motive := (fun u : ℝ => abs (u - (p * f c - q * g c)) < ε)) c1 s9_17_15
      have c2 : p * f c - q * g c = h c := congrArg (fun u : ℝ => u) s9_17_17.symm
      have row2 : abs (h x - h c) < ε := Eq.subst (motive := (fun u : ℝ => abs (h x - u) < ε)) c2 row1
      exact row2
    -- 9.18. exhibit, from 9.16, 9.17
    exact ⟨s, ⟨s9_16, s9_17⟩⟩
  -- 10. def:continuous-on f := h, D := E, from 2, 9
  exact ⟨s2, s9⟩

end Parley.Stdlib.Derivatives.ContinuousCombination
