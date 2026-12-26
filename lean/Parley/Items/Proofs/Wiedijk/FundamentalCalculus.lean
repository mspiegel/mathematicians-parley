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
public import Mathlib.Tactic.Positivity.Basic

/-! Written from proofs/wiedijk/fundamental-calculus.proof by parley build lean. -/

public section

namespace Parley.Items.Proofs.Wiedijk.FundamentalCalculus

theorem def_grows_under (f : ℝ → ℝ) (h : ℝ → ℝ) (a : ℝ) (x : ℝ) :
    h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M) ↔ h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M) :=
  Iff.rfl

theorem def_reached (f : ℝ → ℝ) (a : ℝ) (b : ℝ) (x : ℝ) (y : ℂ) :
    (∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ (h x : ℂ) = y)) ↔ (∃ h : ℝ → ℝ, Set.MapsTo h (Set.Icc a b : Set ℝ) (Set.univ : Set ℝ) ∧ ((h a = 0 ∧ (∀ u : ℝ, ∀ v : ℝ, ∀ M : ℝ, ((a ≤ u ∧ u ≤ v) ∧ v ≤ x) ∧ (∀ w ∈ (Set.Icc u v : Set ℝ), f w ≤ M) → h v - h u ≤ (v - u) * M)) ∧ (h x : ℂ) = y)) :=
  Iff.rfl

theorem def_rises_with (f : ℝ → ℝ) (g : ℝ → ℝ) (a : ℝ) (b : ℝ) :
    (∀ s ∈ (Set.Icc a b : Set ℝ), ∀ t ∈ (Set.Icc a b : Set ℝ), ∀ m : ℝ, ∀ M : ℝ, s ≤ t ∧ (∀ w ∈ (Set.Icc s t : Set ℝ), m ≤ f w ∧ f w ≤ M) → (t - s) * m ≤ g t - g s ∧ g t - g s ≤ (t - s) * M) ↔ (∀ s ∈ (Set.Icc a b : Set ℝ), ∀ t ∈ (Set.Icc a b : Set ℝ), ∀ m : ℝ, ∀ M : ℝ, s ≤ t ∧ (∀ w ∈ (Set.Icc s t : Set ℝ), m ≤ f w ∧ f w ≤ M) → (t - s) * m ≤ g t - g s ∧ g t - g s ≤ (t - s) * M) :=
  Iff.rfl

end Parley.Items.Proofs.Wiedijk.FundamentalCalculus
