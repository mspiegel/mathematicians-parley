module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Continuity
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets

/-! Written from corpus/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Continuity.ContinuousDifference

theorem continuous_difference (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH3 : Set.MapsTo g D (Set.univ : Set ℝ)) (hH4 : D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε)))) (hH5 : D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (g x - g c) < ε)))) :
    (D ⊆ D ∩ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs ((f - g) x - (f - g) c) < ε)))) := by
  -- 1. mun:function-domain, from H2
  have s1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 2. mun:function-domain, from H3
  have s2 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := g) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 3. mun:subset-self
  have s3 : D ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := D))
  -- 4. mun:intersection-of-part, from 3
  have s4 : D ∩ D = D := by exact (Parley.Items.Stdlib.Sets.mun_intersection_of_part (X := D) (Y := D) s3)
  -- 5. calculation
  have s5 : D ∩ D = D := by
    calc D ∩ D = D ∩ D := by exact (Parley.Items.Stdlib.Functions.mun_function_difference_domain (X := D) (f := f) (Y := D) (g := g))
      _ = D ∩ D := congrArg (fun t : Set ℝ => t ∩ D) s1
      _ = D ∩ D := congrArg (fun t : Set ℝ => D ∩ t) s2
      _ = D := s4
  -- 6. substitute
  have s6 : D ⊆ D ∩ D := by
    have c1 : D = D ∩ D := congrArg (fun t : Set ℝ => t) s5.symm
    have row1 : D ⊆ D ∩ D := Eq.subst (motive := (fun t : Set ℝ => D ⊆ t)) c1 s3
    exact row1
  -- 7. D2, from H4
  have s7 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε)) := hH4.2
  -- 8. D2 f := g, from H5
  have s8 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (g x - g c) < ε)) := hH5.2
  -- 9. proof
  have s9 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs ((f - g) x - (f - g) c) < ε)) := by
    intro c hK1
    intro ε
    intro hK3
    -- 9.1. mun:in-subset, from H1, K1
    -- 9.2. inequalities
    have s9_2 : ε / 2 > 0 := by linarith only [hK3]
    -- 9.3. instantiate ε := ε/2 in line 7, from 9.2
    have s9_3 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε / 2) := by exact ((s7 c hK1) (ε / 2) s9_2)
    -- 9.4. instantiate ε := ε/2 in line 8, from 9.2
    have s9_4 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (g x - g c) < ε / 2) := by exact ((s8 c hK1) (ε / 2) s9_2)
    -- 9.5. obtain p from line 9.3
    obtain ⟨p, ⟨s9_5a, s9_5b⟩⟩ := s9_3
    -- 9.6. obtain q from line 9.4
    obtain ⟨q, ⟨s9_6a, s9_6b⟩⟩ := s9_4
    set m : ℝ := min p q with hD3
    -- 9.7. mun:lt-min z := 0, x := p, y := q, from D3, 9.5, 9.6
    have s9_7 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := p) (y := q))).mpr ⟨s9_5a, s9_6a⟩
    -- 9.8. proof
    have s9_8 : ∀ x ∈ D, abs (x - c) < m → abs ((f - g) x - (f - g) c) < ε := by
      intro x hK4
      intro hK5
      -- 9.8.1. mun:in-subset, from H1, K4
      -- 9.8.2. mun:lt-min z := |x − c|, x := p, y := q, from D3, K5
      have s9_8_2a : abs (x - c) < p := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := p) (y := q))).mp hK5).1
      have s9_8_2b : abs (x - c) < q := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (x - c)) (x := p) (y := q))).mp hK5).2
      -- 9.8.3. instantiate x := x in line 9.5, from K4, 9.8.2
      have s9_8_3 : abs (f x - f c) < ε / 2 := by exact (s9_5b x hK4 s9_8_2a)
      -- 9.8.4. instantiate x := x in line 9.6, from K4, 9.8.2
      have s9_8_4 : abs (g x - g c) < ε / 2 := by exact (s9_6b x hK4 s9_8_2b)
      -- 9.8.5. mun:abs-difference-lt x := f(x), c := f(c), δ := ε/2, from 9.8.3
      have s9_8_5 : f c - ε / 2 < f x ∧ f x < f c + ε / 2 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f x) (c := f c) (δ := ε / 2))).mp s9_8_3).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f x) (c := f c) (δ := ε / 2))).mp s9_8_3).2⟩
      -- 9.8.6. mun:abs-difference-lt x := g(x), c := g(c), δ := ε/2, from 9.8.4
      have s9_8_6 : g c - ε / 2 < g x ∧ g x < g c + ε / 2 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := g x) (c := g c) (δ := ε / 2))).mp s9_8_4).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := g x) (c := g c) (δ := ε / 2))).mp s9_8_4).2⟩
      -- 9.8.7. inequalities
      have s9_8_7 : -g x > -g c - ε / 2 := by linarith only [s9_8_6.2]
      -- 9.8.8. inequalities
      have s9_8_8 : -g x < -g c + ε / 2 := by linarith only [s9_8_6.1]
      -- 9.8.9. inequalities, from 9.8.5, 9.8.7
      have s9_8_9 : f c - g c - ε < f x - g x := by linarith only [s9_8_5.1, s9_8_7]
      -- 9.8.10. inequalities, from 9.8.5, 9.8.8
      have s9_8_10 : f x - g x < f c - g c + ε := by linarith only [s9_8_5.2, s9_8_8]
      -- 9.8.11. join 9.8.9, 9.8.10
      have s9_8_11 : f c - g c - ε < f x - g x ∧ f x - g x < f c - g c + ε := ⟨s9_8_9, s9_8_10⟩
      -- 9.8.12. mun:abs-difference-lt x := f(x) − g(x), c := f(c) − g(c), δ := ε, from 9.8.11
      have s9_8_12 : abs (f x - g x - (f c - g c)) < ε := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := f x - g x) (c := f c - g c) (δ := ε))).mpr ⟨s9_8_11.1, s9_8_11.2⟩
      -- 9.8.13. mun:function-difference-value, from K4
      have s9_8_13 : (f - g) x = f x - g x := by exact (Parley.Items.Stdlib.Functions.mun_function_difference_value (f := f) (g := g) (X := D) (Y := D) (x := x) hK4 hK4)
      -- 9.8.14. mun:function-difference-value x := c, from K1
      have s9_8_14 : (f - g) c = f c - g c := by exact (Parley.Items.Stdlib.Functions.mun_function_difference_value (f := f) (g := g) (X := D) (Y := D) (x := c) hK1 hK1)
      -- 9.8.15. substitute
      have c1 : f x - g x = (f - g) x := congrArg (fun t : ℝ => t) s9_8_13.symm
      have row1 : abs ((f - g) x - (f c - g c)) < ε := Eq.subst (motive := (fun t : ℝ => abs (t - (f c - g c)) < ε)) c1 s9_8_12
      have c2 : f c - g c = (f - g) c := congrArg (fun t : ℝ => t) s9_8_14.symm
      have row2 : abs ((f - g) x - (f - g) c) < ε := Eq.subst (motive := (fun t : ℝ => abs ((f - g) x - t) < ε)) c2 row1
      exact row2
    -- 9.9. exhibit, from 9.7, 9.8
    exact ⟨m, ⟨s9_7, s9_8⟩⟩
  -- 10. D2 f := f − g, from 6, 9
  exact ⟨s6, s9⟩

end Parley.Stdlib.Continuity.ContinuousDifference
