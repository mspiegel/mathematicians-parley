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
public import Parley.Stdlib.Continuity.ReciprocalClose

/-! Written from corpus/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Continuity.ContinuousReciprocal

theorem continuous_reciprocal (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH2 : Set.MapsTo g D (Set.univ : Set ℝ)) (h : ℝ → ℝ) (hH3 : Set.MapsTo h D (Set.univ : Set ℝ)) (hH4 : D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (g x - g c) < ε)))) (hH5 : ∀ x ∈ D, g x ≠ 0) (hH6 : ∀ x ∈ D, h x = 1 / g x) :
    (D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (h x - h c) < ε)))) := by
  -- 1. mun:function-domain, from H3
  have s1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := h) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 2. mun:subset-self
  have s2 : D ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := D))
  -- 3. substitute
  have s3 : D ⊆ D := by
    have c1 : D = D := congrArg (fun t : Set ℝ => t) s1.symm
    have row1 : D ⊆ D := Eq.subst (motive := (fun t : Set ℝ => D ⊆ t)) c1 s2
    exact row1
  -- 4. D2 f := g, from H4
  have s4 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (g x - g c) < ε)) := hH4.2
  -- 5. proof
  have s5 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (h x - h c) < ε)) := by
    intro c hK1
    intro ε
    intro hK3
    -- 5.1. instantiate x := c in H5, from K1
    have s5_1 : g c ≠ 0 := by exact (hH5 c hK1)
    -- 5.2. thm:reciprocal-close b := g(c), from K3, 5.1
    have s5_2 : ∃ η : ℝ, η > 0 ∧ (∀ v : ℝ, v ≠ 0 ∧ abs (v - g c) < η → abs (1 / v - 1 / g c) < ε) := by exact (Parley.Stdlib.Continuity.ReciprocalClose.reciprocal_close (b := g c) (ε := ε) s5_1 hK3)
    -- 5.3. obtain w from line 5.2
    obtain ⟨w, ⟨s5_3a, s5_3b⟩⟩ := s5_2
    -- 5.4. restate 5.3
    have s5_4 : ∀ v : ℝ, v ≠ 0 ∧ abs (v - g c) < w → abs (1 / v - 1 / g c) < ε := by exact s5_3b
    -- 5.5. instantiate ε := w in line 4, from 5.3
    have s5_5 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (g x - g c) < w) := by exact ((s4 c hK1) w s5_3a)
    -- 5.6. obtain p from line 5.5
    obtain ⟨p, ⟨s5_6a, s5_6b⟩⟩ := s5_5
    -- 5.7. proof
    have s5_7 : ∀ x ∈ D, abs (x - c) < p → abs (h x - h c) < ε := by
      intro x hK4
      intro hK5
      -- 5.7.1. instantiate x := x in line 5.6, from K4, K5
      have s5_7_1 : abs (g x - g c) < w := by exact (s5_6b x hK4 hK5)
      -- 5.7.2. instantiate x := x in H5, from K4
      have s5_7_2 : g x ≠ 0 := by exact (hH5 x hK4)
      -- 5.7.3. instantiate v := g(x) in line 5.4, from 5.7.1, 5.7.2
      have r1789_2 : g c ≠ 0 := by exact s5_1
      have s5_7_3 : abs (1 / g x - 1 / g c) < ε := by exact (s5_4 (g x) ⟨s5_7_2, s5_7_1⟩)
      -- 5.7.4. instantiate x := x in H6, from K4
      have r1794_1 : g x ≠ 0 := by exact s5_7_2
      have s5_7_4 : h x = 1 / g x := by exact (hH6 x hK4)
      -- 5.7.5. instantiate x := c in H6, from K1
      have r1798_1 : g c ≠ 0 := by exact s5_1
      have s5_7_5 : h c = 1 / g c := by exact (hH6 c hK1)
      -- 5.7.6. substitute
      have r1802_1 : g x ≠ 0 := by exact s5_7_2
      have r1802_2 : g c ≠ 0 := by exact s5_1
      have c1 : 1 / g x = h x := congrArg (fun t : ℝ => t) s5_7_4.symm
      have row1 : abs (h x - 1 / g c) < ε := Eq.subst (motive := (fun t : ℝ => abs (t - 1 / g c) < ε)) c1 s5_7_3
      have c2 : 1 / g c = h c := congrArg (fun t : ℝ => t) s5_7_5.symm
      have row2 : abs (h x - h c) < ε := Eq.subst (motive := (fun t : ℝ => abs (h x - t) < ε)) c2 row1
      exact row2
    -- 5.8. exhibit, from 5.6, 5.7
    exact ⟨p, ⟨s5_6a, s5_7⟩⟩
  -- 6. D2 f := h, from 3, 5
  exact ⟨s3, s5⟩

end Parley.Stdlib.Continuity.ContinuousReciprocal
