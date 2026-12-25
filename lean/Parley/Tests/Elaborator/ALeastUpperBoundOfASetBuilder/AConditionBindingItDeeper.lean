module

public import Batteries.Util.ExtendedBinder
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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus

/-! Written from tests/elaborator/a-least-upper-bound-of-a-set-builder.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALeastUpperBoundOfASetBuilder.AConditionBindingItDeeper

theorem a_condition_binding_it_deeper (g : ℝ → ℝ) (x : ℝ) (hH3 : ∃ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ (h 0 = y ∧ (∀ u : ℝ, ∀ v : ℝ, u ≤ v ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), g w ≤ x) → h v ≤ h u))}, True) (hH4 : ∃ u : ℝ, ∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ (h 0 = y ∧ (∀ u : ℝ, ∀ v : ℝ, u ≤ v ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), g w ≤ x) → h v ≤ h u))}, s ≤ u) (hH5 : {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ (h 0 = y ∧ (∀ u : ℝ, ∀ v : ℝ, u ≤ v ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), g w ≤ x) → h v ≤ h u))} ⊆ (Set.univ : Set ℝ)) :
    (∃ c : ℝ, (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ (h 0 = y ∧ (∀ u : ℝ, ∀ v : ℝ, u ≤ v ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), g w ≤ x) → h v ≤ h u))}, s ≤ c) ∧ (∀ u : ℝ, (∀ s ∈ {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ (h 0 = y ∧ (∀ u : ℝ, ∀ v : ℝ, u ≤ v ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), g w ≤ x) → h v ≤ h u))}, s ≤ u) → c ≤ u)) := by
  -- 1. axi:completeness, from H3, H4, H5
  exact (Parley.Items.Stdlib.Calculus.axi_completeness (S := {y : ℝ | ∃ h : ℝ → ℝ, Set.MapsTo h (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ (h 0 = y ∧ (∀ u : ℝ, ∀ v : ℝ, u ≤ v ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), g w ≤ x) → h v ≤ h u))}) hH5 hH3 hH4)

end Parley.Tests.Elaborator.ALeastUpperBoundOfASetBuilder.AConditionBindingItDeeper
