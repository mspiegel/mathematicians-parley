module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.SetNotationForOrder

/-! Written from corpus/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Items.Stdlib.Continuity

theorem def_continuous_at (f : ℝ → ℝ) (D_f : Set ℝ) (c : ℝ) :
    c ∈ D_f ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D_f) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - f c) < ε))) ↔ c ∈ D_f ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D_f) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - f c) < ε))) :=
  Iff.rfl

theorem def_continuous_on (D : Set ℝ) (f : ℝ → ℝ) (D_f : Set ℝ) :
    D ⊆ D_f ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε))) ↔ D ⊆ D_f ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε))) :=
  Iff.rfl

end Parley.Items.Stdlib.Continuity
