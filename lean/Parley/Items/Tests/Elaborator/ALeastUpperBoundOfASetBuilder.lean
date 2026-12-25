module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq

/-! Written from tests/elaborator/a-least-upper-bound-of-a-set-builder.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.ALeastUpperBoundOfASetBuilder

theorem def_hit (g : ℝ → ℝ) (x : ℝ) (y : ℂ) :
    (∃ k : ℝ, (g k : ℂ) = y ∧ (∀ u : ℝ, u < x)) ↔ (∃ k : ℝ, (g k : ℂ) = y ∧ (∀ u : ℝ, u < x)) :=
  Iff.rfl

theorem def_kept (g : ℝ → ℝ) (x : ℝ) (y : ℂ) :
    (∃ h : ℝ → ℝ, Set.MapsTo h (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((h 0 : ℂ) = y ∧ (∀ u : ℝ, ∀ v : ℝ, u ≤ v ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), g w ≤ x) → h v ≤ h u))) ↔ (∃ h : ℝ → ℝ, Set.MapsTo h (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((h 0 : ℂ) = y ∧ (∀ u : ℝ, ∀ v : ℝ, u ≤ v ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), g w ≤ x) → h v ≤ h u))) :=
  Iff.rfl

end Parley.Items.Tests.Elaborator.ALeastUpperBoundOfASetBuilder
