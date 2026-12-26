module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Continuity
public import Parley.Items.Stdlib.Sets

/-! Written from corpus/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Continuity.ContinuousOnPart

theorem continuous_on_part (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (E : Set ℝ) (hH2 : E ⊆ D) (f : ℝ → ℝ) (hH3 : Set.MapsTo f D (Set.univ : Set ℝ)) (hH4 : D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε)))) :
    (E ⊆ D ∧ (∀ c ∈ E, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ E, abs (x - c) < δ → abs (f x - f c) < ε)))) := by
  -- 1. D2, from H4
  have s1 : D ⊆ D := hH4.1
  -- 2. mun:subset-transitive X := E, Y := D, Z := the domain of f, from H2, 1
  have s2 : E ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := E) (Y := D) (Z := D) hH2 s1)
  -- 3. D2, from H4
  have s3 : ∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε)) := hH4.2
  -- 4. proof
  have s4 : ∀ c ∈ E, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ E, abs (x - c) < δ → abs (f x - f c) < ε)) := by
    intro c hK1
    intro ε
    intro hK3
    -- 4.1. mun:in-subset, from H2, K1
    have s4_1 : c ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := E) (Y := D) (u := c) hH2 hK1)
    -- 4.2. instantiate c := c, ε := ε in line 3, from K3, 4.1
    have s4_2 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε) := by exact (s3 c s4_1 ε hK3)
    -- 4.3. obtain p from line 4.2
    obtain ⟨p, ⟨s4_3a, s4_3b⟩⟩ := s4_2
    -- 4.4. proof
    have s4_4 : ∀ x ∈ E, abs (x - c) < p → abs (f x - f c) < ε := by
      intro x hK4
      intro hK5
      -- 4.4.1. mun:in-subset, from H2, K4
      have s4_4_1 : x ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := E) (Y := D) (u := x) hH2 hK4)
      -- 4.4.2. instantiate x := x in line 4.3, from K5, 4.4.1
      exact (s4_3b x s4_4_1 hK5)
    -- 4.5. exhibit, from 4.3, 4.4
    exact ⟨p, ⟨s4_3a, s4_4⟩⟩
  -- 5. D2 D := E, from 2, 4
  exact ⟨s2, s4⟩

end Parley.Stdlib.Continuity.ContinuousOnPart
