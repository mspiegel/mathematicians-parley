module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity.Basic

/-! Written from tests/elaborator/an-interval-bound-letters-end-beside-another.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.AnIntervalBoundLettersEndBesideAnother

theorem def_grows_by (f : ℝ → ℝ) (h : ℝ → ℝ) (a : ℝ) (x : ℝ) :
    (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M) ↔ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M) :=
  Iff.rfl

end Parley.Items.Tests.Elaborator.AnIntervalBoundLettersEndBesideAnother
