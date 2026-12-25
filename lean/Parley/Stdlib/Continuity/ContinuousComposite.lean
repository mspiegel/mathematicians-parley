module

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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Continuity
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets

/-! Written from corpus/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Continuity.ContinuousComposite

theorem continuous_composite (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (E : Set ℝ) (hH2 : E ⊆ (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH3 : Set.MapsTo g D E) (f : ℝ → ℝ) (hH4 : Set.MapsTo f E (Set.univ : Set ℝ)) (h : ℝ → ℝ) (hH5 : Set.MapsTo h D (Set.univ : Set ℝ)) (hH6 : ∀ x ∈ D, h x = f (g x)) (hH7 : D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (g x - g c) < ε)))) (hH8 : E ⊆ E ∧ (∀ c ∈ E, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ E, abs (x - c) < δ → abs (f x - f c) < ε)))) :
    (D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (h x - h c) < ε)))) := by
  -- 1. mun:subset-self
  have s1 : D ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := D))
  -- 2. substitute
  have s2 : D ⊆ D := by
    have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := h) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
    have row1 : D ⊆ D := by exact s1
    exact row1
  -- 3. D2 f := g, from H7
  have s3 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (g x - g c) < ε)) := hH7.2
  -- 4. D2 D := E, from H8
  have s4 : ∀ c ∈ E, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ y ∈ E, abs (y - c) < δ → abs (f y - f c) < ε)) := hH8.2
  -- 5. proof
  have s5 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (h x - h c) < ε)) := by
    intro c hK1
    intro ε
    intro hK3
    -- 5.1. mun:function-value f := g, x := c, from K1
    have s5_1 : g c ∈ E := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := D) (E := E) (f := g) (x := c) hK1 hH3)
    -- 5.2. instantiate c := g(c), ε := ε in line 4, from K3, 5.1
    have s5_2 : ∃ δ : ℝ, δ > 0 ∧ (∀ y ∈ E, abs (y - g c) < δ → abs (f y - f (g c)) < ε) := by exact (s4 (g c) s5_1 ε hK3)
    -- 5.3. obtain r from line 5.2
    obtain ⟨r, ⟨s5_3a, s5_3b⟩⟩ := s5_2
    -- 5.4. instantiate c := c, ε := r in line 3, from K1, 5.3
    have s5_4 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (g x - g c) < r) := by exact (s3 c hK1 r s5_3a)
    -- 5.5. obtain p from line 5.4
    obtain ⟨p, ⟨s5_5a, s5_5b⟩⟩ := s5_4
    -- 5.6. instantiate x := c in H6, from K1
    have s5_6 : h c = f (g c) := by exact (hH6 c hK1)
    -- 5.7. proof
    have s5_7 : ∀ x ∈ D, abs (x - c) < p → abs (h x - h c) < ε := by
      intro x hK4
      intro hK5
      -- 5.7.1. mun:function-value f := g, from K4
      have s5_7_1 : g x ∈ E := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := D) (E := E) (f := g) (x := x) hK4 hH3)
      -- 5.7.2. instantiate x := x in line 5.5, from K4, K5
      have s5_7_2 : abs (g x - g c) < r := by exact (s5_5b x hK4 hK5)
      -- 5.7.3. instantiate y := g(x) in line 5.3, from 5.7.1, 5.7.2
      have s5_7_3 : abs (f (g x) - f (g c)) < ε := by exact (s5_3b (g x) s5_7_1 s5_7_2)
      -- 5.7.4. instantiate x := x in H6, from K4
      have s5_7_4 : h x = f (g x) := by exact (hH6 x hK4)
      -- 5.7.5. substitute
      have c1 : f (g x) = h x := congrArg (fun t : ℝ => t) s5_7_4.symm
      have row1 : abs (h x - f (g c)) < ε := Eq.subst (motive := (fun t : ℝ => abs (t - f (g c)) < ε)) c1 s5_7_3
      have c2 : f (g c) = h c := congrArg (fun t : ℝ => t) s5_6.symm
      have row2 : abs (h x - h c) < ε := Eq.subst (motive := (fun t : ℝ => abs (h x - t) < ε)) c2 row1
      exact row2
    -- 5.8. exhibit, from 5.5, 5.7
    exact ⟨p, ⟨s5_5a, s5_7⟩⟩
  -- 6. D2 f := h, from 2, 5
  exact ⟨s2, s5⟩

end Parley.Stdlib.Continuity.ContinuousComposite
