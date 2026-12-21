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

namespace Parley.Stdlib.Derivatives.ContinuousPlusLinear

theorem continuous_plus_linear (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH3 : Set.MapsTo g D (Set.univ : Set ℝ)) (m : ℝ) (hH5 : ∀ x ∈ D, g x = f x + m * x) (hH6 : D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε)))) :
    (D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (g x - g c) < ε)))) := by
  -- 1. mun:subset-self X := D
  have s1 : D ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := D))
  -- 2. substitute
  have s2 : D ⊆ D := by
    have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := g) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
    have row1 : D ⊆ D := Eq.subst (motive := (fun t : Set ℝ => D ⊆ t)) c1 s1
    exact row1
  -- 3. def:continuous-on, from H6
  have s3 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε)) := hH6.2
  -- 4. algebra
  have s4 : m - m = 0 := by ring1
  -- 5. calculation
  have s5 : abs (m - m) = 0 := by
    calc abs (m - m) = abs 0 := congrArg (fun t : ℝ => abs t) s4
      _ = 0 := by exact_mod_cast Parley.Items.Stdlib.Numbers.mun_abs_zero
  -- 6. proof
  have s6 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (g x - g c) < ε)) := by
    intro c hK1
    intro ε
    intro hK3
    -- 6.1. mun:in-subset, from H1, K1
    -- 6.2. inequalities
    have s6_2 : ε / 2 > 0 := by linarith only [hK3]
    -- 6.3. thm:product-close a := m, b := c, ε := ε/2, from 6.1, 6.2
    have s6_3 : ∃ η : ℝ, η > 0 ∧ (∀ u : ℝ, ∀ v : ℝ, abs (u - m) < η ∧ abs (v - c) < η → abs (u * v - m * c) < ε / 2) := by exact (Parley.Stdlib.Continuity.ProductClose.product_close (a := m) (b := c) (ε := ε / 2) s6_2)
    -- 6.4. obtain r from line 6.3
    obtain ⟨r, ⟨s6_4a, s6_4b⟩⟩ := s6_3
    -- 6.5. restate 6.4
    have s6_5 : ∀ u : ℝ, ∀ v : ℝ, abs (u - m) < r ∧ abs (v - c) < r → abs (u * v - m * c) < ε / 2 := by exact s6_4b
    -- 6.6. transitivity, from 5, 6.4
    have s6_6 : abs (m - m) < r := by exact Eq.trans_lt s5 s6_4a
    -- 6.7. instantiate ε := ε/2 in line 3, from K1, 6.2
    have s6_7 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε / 2) := by exact ((s3 c hK1) (ε / 2) s6_2)
    -- 6.8. obtain p from line 6.7
    obtain ⟨p, ⟨s6_8a, s6_8b⟩⟩ := s6_7
    set s : ℝ := min p r with hD6
    -- 6.9. mun:lt-min z := 0, x := p, y := r, from D6, 6.4, 6.8
    have s6_9 : 0 < s := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := p) (y := r))).mpr ⟨s6_8a, s6_4a⟩
    -- 6.10. proof
    have s6_10 : ∀ x ∈ D, abs (x - c) < s → abs (g x - g c) < ε := by
      intro x hK4
      intro hK5
      -- 6.10.1. mun:in-subset, from H1, K4
      -- 6.10.2. mun:lt-min z := |x − c|, x := p, y := r, from D6, K5
      have s6_10_2a : abs (x - c) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := p) (y := r))).mp hK5).1
      have s6_10_2b : abs (x - c) < r := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := p) (y := r))).mp hK5).2
      -- 6.10.3. instantiate x := x in line 6.8, from K4, 6.10.2
      have s6_10_3 : abs (f x - f c) < ε / 2 := by exact (s6_8b x hK4 s6_10_2a)
      -- 6.10.4. instantiate u := m, v := x in line 6.5, from 6.6, 6.10.1, 6.10.2
      have s6_10_4 : abs (m * x - m * c) < ε / 2 := by exact (s6_5 m x ⟨s6_6, s6_10_2b⟩)
      -- 6.10.5. mun:abs-difference-lt x := f(x), c := f(c), δ := ε/2, from 6.10.3
      have s6_10_5 : f c - ε / 2 < f x ∧ f x < f c + ε / 2 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f x) (c := f c) (δ := ε / 2))).mp s6_10_3).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f x) (c := f c) (δ := ε / 2))).mp s6_10_3).2⟩
      -- 6.10.6. mun:abs-difference-lt x := m·x, c := m·c, δ := ε/2, from 6.1, 6.10.1, 6.10.4
      have s6_10_6 : m * c - ε / 2 < m * x ∧ m * x < m * c + ε / 2 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := m * x) (c := m * c) (δ := ε / 2))).mp s6_10_4).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := m * x) (c := m * c) (δ := ε / 2))).mp s6_10_4).2⟩
      -- 6.10.7. inequalities, from 6.10.5, 6.10.6
      have s6_10_7 : f c + m * c - ε < f x + m * x := by linarith only [s6_10_5.1, s6_10_6.1]
      -- 6.10.8. inequalities, from 6.10.5, 6.10.6
      have s6_10_8 : f x + m * x < f c + m * c + ε := by linarith only [s6_10_5.2, s6_10_6.2]
      -- 6.10.9. join 6.10.7, 6.10.8
      have s6_10_9 : f c + m * c - ε < f x + m * x ∧ f x + m * x < f c + m * c + ε := ⟨s6_10_7, s6_10_8⟩
      -- 6.10.10. mun:abs-difference-lt x := f(x) + m·x, c := f(c) + m·c, δ := ε, from 6.10.9
      have s6_10_10 : abs (f x + m * x - (f c + m * c)) < ε := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f x + m * x) (c := f c + m * c) (δ := ε))).mpr ⟨s6_10_9.1, s6_10_9.2⟩
      -- 6.10.11. instantiate x := x in H5, from K4
      have s6_10_11 : g x = f x + m * x := by exact (hH5 x hK4)
      -- 6.10.12. instantiate x := c in H5, from K1
      have s6_10_12 : g c = f c + m * c := by exact (hH5 c hK1)
      -- 6.10.13. substitute
      have c1 : f x + m * x = g x := congrArg (fun t : ℝ => t) s6_10_11.symm
      have row1 : abs (g x - (f c + m * c)) < ε := Eq.subst (motive := (fun t : ℝ => abs (t - (f c + m * c)) < ε)) c1 s6_10_10
      have c2 : f c + m * c = g c := congrArg (fun t : ℝ => t) s6_10_12.symm
      have row2 : abs (g x - g c) < ε := Eq.subst (motive := (fun t : ℝ => abs (g x - t) < ε)) c2 row1
      exact row2
    -- 6.11. exhibit, from 6.9, 6.10
    exact ⟨s, ⟨s6_9, s6_10⟩⟩
  -- 7. def:continuous-on f := g, from 2, 6
  exact ⟨s2, s6⟩

end Parley.Stdlib.Derivatives.ContinuousPlusLinear
