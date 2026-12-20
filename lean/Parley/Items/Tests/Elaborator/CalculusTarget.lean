module

public import Functions
public import Reasoning
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.SetNotationForOrder

/-! Written from tests/elaborator/calculus-target.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.CalculusTarget

theorem def_open (U : Set ℝ) :
    U ⊆ (Set.univ : Set ℝ) ∧ (∀ x ∈ U, ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ U) ↔ U ⊆ (Set.univ : Set ℝ) ∧ (∀ x ∈ U, ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ U) :=
  Iff.rfl

theorem def_limit_at (f : ℝ → ℝ) (D_f : Set ℝ) (L : ℝ) (c : ℝ) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D_f, x ≠ c ∧ abs (x - c) < δ → abs (f x - L) < ε))) ↔ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D_f, x ≠ c ∧ abs (x - c) < δ → abs (f x - L) < ε))) :=
  Iff.rfl

theorem def_continuous_at (f : ℝ → ℝ) (D_f : Set ℝ) (c : ℝ) :
    c ∈ D_f ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D_f, x ≠ c ∧ abs (x - c) < δ → abs (f x - f c) < ε))) ↔ c ∈ D_f ∧ (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D_f, x ≠ c ∧ abs (x - c) < δ → abs (f x - f c) < ε))) :=
  Iff.rfl

theorem def_continuous_on (D : Set ℝ) (f : ℝ → ℝ) (D_f : Set ℝ) :
    D ⊆ D_f ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε))) ↔ D ⊆ D_f ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε))) :=
  Iff.rfl

theorem def_has_derivative (f : ℝ → ℝ) (D_f : Set ℝ) (L : ℝ) (c : ℝ) :
    (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f) ∧ (∀ ε : ℝ, ε > 0 → (∃ a : ℝ, a > 0 ∧ (∀ b ∈ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ), b ≠ c ∧ abs (b - c) < a → abs ((fun x : ℝ => (f x - f c) / (x - c)) b - L) < ε)))) ↔ (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f) ∧ (∀ ε : ℝ, ε > 0 → (∃ a : ℝ, a > 0 ∧ (∀ b ∈ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ), b ≠ c ∧ abs (b - c) < a → abs ((fun x : ℝ => (f x - f c) / (x - c)) b - L) < ε)))) :=
  Iff.rfl

theorem def_differentiable_at (f : ℝ → ℝ) (D_f : Set ℝ) (c : ℝ) :
    (∃ L : ℝ, ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f) ∧ (∀ ε : ℝ, ε > 0 → (∃ a : ℝ, a > 0 ∧ (∀ b ∈ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ), b ≠ c ∧ abs (b - c) < a → abs ((fun x : ℝ => (f x - f c) / (x - c)) b - L) < ε)))) ↔ (∃ L : ℝ, ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f) ∧ (∀ ε : ℝ, ε > 0 → (∃ a : ℝ, a > 0 ∧ (∀ b ∈ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ), b ≠ c ∧ abs (b - c) < a → abs ((fun x : ℝ => (f x - f c) / (x - c)) b - L) < ε)))) :=
  Iff.rfl

theorem def_differentiable_on (U : Set ℝ) (f : ℝ → ℝ) (D_f : Set ℝ) :
    (∀ c ∈ U, ∃ L : ℝ, ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f) ∧ (∀ ε : ℝ, ε > 0 → (∃ a : ℝ, a > 0 ∧ (∀ b ∈ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ), b ≠ c ∧ abs (b - c) < a → abs ((fun x : ℝ => (f x - f c) / (x - c)) b - L) < ε)))) ↔ (∀ c ∈ U, ∃ L : ℝ, ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f) ∧ (∀ ε : ℝ, ε > 0 → (∃ a : ℝ, a > 0 ∧ (∀ b ∈ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ), b ≠ c ∧ abs (b - c) < a → abs ((fun x : ℝ => (f x - f c) / (x - c)) b - L) < ε)))) :=
  Iff.rfl

theorem def_derivative (f : ℝ → ℝ) (D_f : Set ℝ) :
    LeanBridges.Functions.SameFunction (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f) ∧ (∀ ε : ℝ, ε > 0 → (∃ a : ℝ, a > 0 ∧ (∀ b ∈ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ), b ≠ c ∧ abs (b - c) < a → abs ((fun x : ℝ => (f x - f c) / (x - c)) b - L) < ε))))) (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f) ∧ (∀ ε : ℝ, ε > 0 → (∃ a : ℝ, a > 0 ∧ (∀ b ∈ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ), b ≠ c ∧ abs (b - c) < a → abs ((fun x : ℝ => (f x - f c) / (x - c)) b - L) < ε))))) {c : ℝ | ∃ L : ℝ, ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f) ∧ (∀ ε : ℝ, ε > 0 → (∃ a : ℝ, a > 0 ∧ (∀ b ∈ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ), b ≠ c ∧ abs (b - c) < a → abs ((fun x : ℝ => (f x - f c) / (x - c)) b - L) < ε)))} {c : ℝ | ∃ L : ℝ, ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D_f) ∧ (∀ ε : ℝ, ε > 0 → (∃ a : ℝ, a > 0 ∧ (∀ b ∈ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ), b ≠ c ∧ abs (b - c) < a → abs ((fun x : ℝ => (f x - f c) / (x - c)) b - L) < ε)))} :=
  by rfl

end Parley.Items.Tests.Elaborator.CalculusTarget
