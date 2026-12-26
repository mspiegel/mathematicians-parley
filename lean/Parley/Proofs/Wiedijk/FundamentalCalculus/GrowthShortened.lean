module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Proofs.Wiedijk.FundamentalCalculus

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.FundamentalCalculus.GrowthShortened

lemma growth_shortened (a : ℝ) (b : ℝ) (f : ℝ → ℝ) (hH3 : Set.MapsTo f (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (h : ℝ → ℝ) (hH4 : Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (s : ℝ) (hH5 : s ∈ (Set.Icc a b : Set ℝ)) (t : ℝ) (hH6 : t ∈ (Set.Icc a b : Set ℝ)) (hH7 : s ≤ t) (hH8 : h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ t) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) :
    (h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ s) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) := by
  -- 1. D1 x := t, from H8
  have s1 : h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ t) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M) := ⟨hH8.1, hH8.2⟩
  -- 2. proof
  have s2 : ∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ s) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M := by
    intro u
    intro v
    intro M
    intro hK4
    -- 2.1. transitivity, from H7, K4
    have s2_1 : v ≤ t := by exact le_trans hK4.1.2 hH7
    -- 2.2. instantiate u := u, v := v, M := M in line 1, from K4, 2.1
    exact (s1.2 u v M ⟨⟨⟨hK4.1.1.1, hK4.1.1.2⟩, s2_1⟩, hK4.2⟩)
  -- 3. D1 x := s, from 1, 2
  exact ⟨s1.1, s2⟩

end Parley.Proofs.Wiedijk.FundamentalCalculus.GrowthShortened
