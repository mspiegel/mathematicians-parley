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
public import Mathlib.Tactic.LinearCombination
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

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.ContinuousRestricted

theorem continuous_restricted (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (E : Set ℝ) (hH2 : E ⊆ D) (f : ℝ → ℝ) (hH3 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH4 : Set.MapsTo g E (Set.univ : Set ℝ)) (hH5 : ∀ x ∈ E, g x = f x) (hH6 : E ⊆ D ∧ (∀ c ∈ E, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ E, abs (x - c) < δ → abs (f x - f c) < ε)))) :
    (E ⊆ E ∧ (∀ c ∈ E, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ E, abs (x - c) < δ → abs (g x - g c) < ε)))) := by
  -- 1. mun:subset-self X := E
  have s1 : E ⊆ E := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := E))
  -- 2. substitute
  have s2 : E ⊆ E := by
    have c1 : E = E := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := E) (f := g) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _)).symm
    have row1 : E ⊆ E := Eq.subst (motive := (fun t : Set ℝ => E ⊆ t)) c1 s1
    exact row1
  -- 3. def:continuous-on D := E, from H6
  have s3 : ∀ c ∈ E, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ E, abs (x - c) < δ → abs (f x - f c) < ε)) := hH6.2
  -- 4. proof
  have s4 : ∀ c ∈ E, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ E, abs (x - c) < δ → abs (g x - g c) < ε)) := by
    intro c hK1
    intro ε
    intro hK3
    -- 4.1. instantiate ε := ε in line 3, from K1, K3
    have s4_1 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ E, abs (x - c) < δ → abs (f x - f c) < ε) := by exact ((s3 c hK1) ε hK3)
    -- 4.2. obtain p from line 4.1
    obtain ⟨p, ⟨s4_2a, s4_2b⟩⟩ := s4_1
    -- 4.3. proof
    have s4_3 : ∀ x ∈ E, abs (x - c) < p → abs (g x - g c) < ε := by
      intro x hK4
      intro hK5
      -- 4.3.1. instantiate x := x in line 4.2, from K4, K5
      have s4_3_1 : abs (f x - f c) < ε := by exact (s4_2b x hK4 hK5)
      -- 4.3.2. instantiate x := x in H5, from K4
      have s4_3_2 : g x = f x := by exact (hH5 x hK4)
      -- 4.3.3. instantiate x := c in H5, from K1
      have s4_3_3 : g c = f c := by exact (hH5 c hK1)
      -- 4.3.4. mun:in-subset, from H2, K4
      have s4_3_4 : x ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := E) (Y := D) (u := x) hH2 hK4)
      -- 4.3.5. mun:in-subset, from H2, K1
      have s4_3_5 : c ∈ D := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := E) (Y := D) (u := c) hH2 hK1)
      -- 4.3.6. algebra, from 4.3.2, 4.3.3
      have s4_3_6 : g x - g c = f x - f c := by linear_combination s4_3_2 + (-1) * s4_3_3
      -- 4.3.7. calculation
      calc abs (g x - g c) = abs (f x - f c) := congrArg (fun t : ℝ => abs t) s4_3_6
        _ < ε := s4_3_1
    -- 4.4. exhibit, from 4.2, 4.3
    exact ⟨p, ⟨s4_2a, s4_3⟩⟩
  -- 5. def:continuous-on f := g, D := E, from 2, 4
  exact ⟨s2, s4⟩

end Parley.Stdlib.Derivatives.ContinuousRestricted
