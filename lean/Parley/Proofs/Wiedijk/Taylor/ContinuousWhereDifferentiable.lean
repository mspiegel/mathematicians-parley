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
public import Parley.Items.Stdlib.Continuity
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Continuity.ContinuousAtEpsilon
public import Parley.Stdlib.Derivatives.DifferentiableContinuous

/-! Written from proofs/wiedijk/taylor.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Taylor.ContinuousWhereDifferentiable

theorem continuous_where_differentiable (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (E : Set ℝ) (hH3 : E ⊆ D) (hH4 : ∀ c ∈ E, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) :
    (E ⊆ D ∧ (∀ c ∈ E, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ E, abs (x - c) < δ → abs (f x - f c) < ε)))) := by
  -- 1. def:differentiable-on U := E, from H4
  have s1 : ∀ c ∈ E, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := hH4
  -- 2. proof
  have s2 : ∀ c ∈ E, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ E, abs (x - c) < δ → abs (f x - f c) < ε)) := by
    intro c hK1
    intro ε
    intro hK3
    -- 2.1. mun:in-subset, from H3, K1
    have s2_1 : c ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := E) (Y := D) (u := c) hH3 hK1)
    -- 2.2. mun:in-subset, from H1, 2.1
    -- 2.3. instantiate c := c in line 1, from K1
    have s2_3 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := by exact (s1 c hK1)
    -- 2.4. def:differentiable-at, from 2.3
    have s2_4 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := s2_3
    -- 2.5. obtain L from line 2.4
    obtain ⟨L, s2_5⟩ := s2_4
    -- 2.6. thm:differentiable-continuous, from H1, 2.2, 2.5
    have s2_6 : c ∈ D ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - f c) < ε))) := by exact (Parley.Stdlib.Derivatives.DifferentiableContinuous.differentiable_continuous (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (c := c) (L := L) s2_5)
    -- 2.7. thm:continuous-at-epsilon, from H1, 2.2, 2.6
    have s2_7 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε)) := by exact (Parley.Stdlib.Continuity.ContinuousAtEpsilon.continuous_at_epsilon (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (c := c) s2_6)
    -- 2.8. instantiate ε := ε in line 2.7, from K3
    have s2_8 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε) := by exact (s2_7 ε hK3)
    -- 2.9. obtain δ from line 2.8
    obtain ⟨δ, ⟨s2_9a, s2_9b⟩⟩ := s2_8
    -- 2.10. proof
    have s2_10 : ∀ x ∈ E, abs (x - c) < δ → abs (f x - f c) < ε := by
      intro x hK4
      intro hK5
      -- 2.10.1. mun:in-subset, from H3, K4
      have s2_10_1 : x ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := E) (Y := D) (u := x) hH3 hK4)
      -- 2.10.2. instantiate x := x in line 2.9, from K5, 2.10.1
      exact (s2_9b x s2_10_1 hK5)
    -- 2.11. exhibit, from 2.9, 2.10
    exact ⟨δ, ⟨s2_9a, s2_10⟩⟩
  -- 3. substitute
  have s3 : E ⊆ D := by
    have c1 : D = D := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := D) (f := f) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
    have row1 : E ⊆ D := by exact hH3
    exact row1
  -- 4. def:continuous-on D := E, from 2, 3
  exact ⟨s3, s2⟩

end Parley.Proofs.Wiedijk.Taylor.ContinuousWhereDifferentiable
