module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Tests.Elaborator.AnIntervalBoundLettersEndBesideAnother

/-! Written from tests/elaborator/an-interval-bound-letters-end-beside-another.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnIntervalBoundLettersEndBesideAnother.RealBesideBoundEnds

theorem real_beside_bound_ends (a : ℝ) (b : ℝ) (f : ℝ → ℝ) (hH3 : Set.MapsTo f (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (h : ℝ → ℝ) (hH4 : Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ)) (s : ℝ) (hH5 : s ∈ (Set.Icc a b : Set ℝ)) (hH6 : ∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ s) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M) :
    (∀ x ∈ (Set.Icc a b : Set ℝ), True ∧ (∀ M : ℝ, ((a ≤ a ∧ a ≤ s) ∧ s ≤ s) ∧ (∀ w ∈ (Set.Icc a s : Set ℝ), f w ≤ M) → h s - h a ≤ (s - a) * M)) := by
  -- 1. D1 x := s, from H6
  have s1 : ∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ s) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M := hH6
  -- 2. membership, from H4, H5
  -- 3. proof
  intro x hK1
  -- 3.1. membership, from 2
  -- 3.2. instantiate u := a, v := s in line 1
  have s3_2 : ∀ M : ℝ, ((a ≤ a ∧ a ≤ s) ∧ s ≤ s) ∧ (∀ w ∈ (Set.Icc a s : Set ℝ), f w ≤ M) → h s - h a ≤ (s - a) * M := by intro M; exact (s1 a s M)
  -- 3.3. join 3.1, 3.2
  exact ⟨trivial, s3_2⟩

end Parley.Tests.Elaborator.AnIntervalBoundLettersEndBesideAnother.RealBesideBoundEnds
