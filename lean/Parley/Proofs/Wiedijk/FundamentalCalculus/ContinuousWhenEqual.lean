module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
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

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.FundamentalCalculus.ContinuousWhenEqual

lemma continuous_when_equal (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (E : Set ℝ) (hH2 : E ⊆ (Set.univ : Set ℝ)) (S : Set ℝ) (hH3 : S ⊆ (Set.univ : Set ℝ)) (hH4 : S ⊆ D) (hH5 : S ⊆ E) (f : ℝ → ℝ) (hH6 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH7 : Set.MapsTo g E (Set.univ : Set ℝ)) (hH8 : ∀ u ∈ S, f u = g u) (hH9 : S ⊆ D ∧ (∀ c ∈ S, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ S, abs (x - c) < δ → abs (f x - f c) < ε)))) :
    (S ⊆ E ∧ (∀ c ∈ S, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ S, abs (x - c) < δ → abs (g x - g c) < ε)))) := by
  -- 1. def:continuous-on D := S, from H9
  have s1 : ∀ c ∈ S, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ S, abs (x - c) < δ → abs (f x - f c) < ε)) := hH9.2
  -- 2. mun:function-domain
  have s2 : E = E := by exact (Parley.Items.Stdlib.Functions.mun_function_domain (X := E) (f := g) (Y := (Set.univ : Set ℝ)) (Set.mapsTo_univ _ _))
  -- 3. substitute the domain of g = E (line 2) into H5
  have s3 : S ⊆ E := by exact hH5
  -- 4. proof
  have s4 : ∀ c ∈ S, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ S, abs (x - c) < δ → abs (g x - g c) < ε)) := by
    intro c hK1
    intro ε
    intro hK3
    -- 4.1. instantiate c := c, ε := ε in line 1, from K1, K3
    have s4_1 : ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ S, abs (x - c) < δ → abs (f x - f c) < ε) := by exact (s1 c hK1 ε hK3)
    -- 4.2. obtain δ from line 4.1
    obtain ⟨δ, ⟨s4_2a, s4_2b⟩⟩ := s4_1
    -- 4.3. instantiate u := c in H8, from K1
    have s4_3 : f c = g c := by exact (hH8 c hK1)
    -- 4.4. proof
    have s4_4 : ∀ x ∈ S, abs (x - c) < δ → abs (g x - g c) < ε := by
      intro x hK4
      intro hK5
      -- 4.4.1. instantiate x := x in line 4.2, from K4, K5
      have s4_4_1 : abs (f x - f c) < ε := by exact (s4_2b x hK4 hK5)
      -- 4.4.2. instantiate u := x in H8, from K4
      have s4_4_2 : f x = g x := by exact (hH8 x hK4)
      -- 4.4.3. substitute f(x) = g(x) (line 4.4.2) into line 4.4.1
      have s4_4_3 : abs (g x - f c) < ε := Eq.subst (motive := (fun t : ℝ => abs (t - f c) < ε)) s4_4_2 s4_4_1
      -- 4.4.4. substitute f(c) = g(c) (line 4.3) into line 4.4.3
      exact Eq.subst (motive := (fun t : ℝ => abs (g x - t) < ε)) s4_3 s4_4_3
    -- 4.5. exhibit, from 4.2, 4.4
    exact ⟨δ, ⟨s4_2a, s4_4⟩⟩
  -- 5. def:continuous-on f := g, D := S, from 3, 4
  exact ⟨s3, s4⟩

end Parley.Proofs.Wiedijk.FundamentalCalculus.ContinuousWhenEqual
