module

public import Counting
public import Functions
public import Reasoning
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.SetNotationForOrder

/-! Written from tests/elaborator/calculus-target.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.CalculusTarget

theorem nthDerivative_exists (f : ℝ → ℝ) (D_f : Set ℝ) :
    ∃ F : ℤ → (ℝ → ℝ) × Set ℝ, F 0 = (f, D_f) ∧ (∀ k : ℤ, 0 ≤ k → F (k + 1) = ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (F k).2) ∧ (∀ ε : ℝ, ε > 0 → (∃ a : ℝ, a > 0 ∧ (∀ b ∈ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ), b ≠ c ∧ abs (b - c) < a → abs ((fun x : ℝ => ((F k).1 x - (F k).1 c) / (x - c)) b - L) < ε))))), {c : ℝ | ∃ L : ℝ, ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (F k).2) ∧ (∀ ε : ℝ, ε > 0 → (∃ a : ℝ, a > 0 ∧ (∀ b ∈ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ), b ≠ c ∧ abs (b - c) < a → abs ((fun x : ℝ => ((F k).1 x - (F k).1 c) / (x - c)) b - L) < ε)))})) := by
  obtain ⟨H, hH⟩ := LeanBridges.Functions.recursion_exists (R := (ℝ → ℝ) × Set ℝ) LeanBridges.Functions.below_wf (fun i : ℤ => i) (fun i F => if h : i = 0 then (f, D_f) else (if h : 1 ≤ i then ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (F (i - 1) (LeanBridges.Functions.below (by omega) (by omega))).2) ∧ (∀ ε : ℝ, ε > 0 → (∃ a : ℝ, a > 0 ∧ (∀ b ∈ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ), b ≠ c ∧ abs (b - c) < a → abs ((fun x : ℝ => ((F (i - 1) (LeanBridges.Functions.below (by omega) (by omega))).1 x - (F (i - 1) (LeanBridges.Functions.below (by omega) (by omega))).1 c) / (x - c)) b - L) < ε))))), {c : ℝ | ∃ L : ℝ, ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (F (i - 1) (LeanBridges.Functions.below (by omega) (by omega))).2) ∧ (∀ ε : ℝ, ε > 0 → (∃ a : ℝ, a > 0 ∧ (∀ b ∈ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ), b ≠ c ∧ abs (b - c) < a → abs ((fun x : ℝ => ((F (i - 1) (LeanBridges.Functions.below (by omega) (by omega))).1 x - (F (i - 1) (LeanBridges.Functions.below (by omega) (by omega))).1 c) / (x - c)) b - L) < ε)))}) else default))
  refine ⟨H, ?_, ?_⟩
  · rw [hH 0]; dsimp only; rw [dite_eq_left (show (0 : ℤ) = 0 by omega)]
  · intro k hk; rw [hH (k + 1)]; dsimp only; rw [dite_eq_right (show ¬ k + 1 = 0 by omega), dite_eq_left (show 1 ≤ k + 1 by omega)]; simp only [add_sub_cancel_right]

noncomputable def nthDerivative (f : ℝ → ℝ) (D_f : Set ℝ) :
    ℤ → (ℝ → ℝ) × Set ℝ :=
  Classical.choose (nthDerivative_exists f D_f)

theorem nthDerivative_rule_1 (f : ℝ → ℝ) (D_f : Set ℝ) :
    (Parley.Items.Tests.Elaborator.CalculusTarget.nthDerivative f D_f) 0 = (f, D_f) := by
  exact (Classical.choose_spec (nthDerivative_exists f D_f)).1

theorem nthDerivative_rule_2 (f : ℝ → ℝ) (D_f : Set ℝ) :
    ∀ k : ℤ, 0 ≤ k → (Parley.Items.Tests.Elaborator.CalculusTarget.nthDerivative f D_f) (k + 1) = ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ ((Parley.Items.Tests.Elaborator.CalculusTarget.nthDerivative f D_f) k).2) ∧ (∀ ε : ℝ, ε > 0 → (∃ a : ℝ, a > 0 ∧ (∀ b ∈ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ), b ≠ c ∧ abs (b - c) < a → abs ((fun x : ℝ => (((Parley.Items.Tests.Elaborator.CalculusTarget.nthDerivative f D_f) k).1 x - ((Parley.Items.Tests.Elaborator.CalculusTarget.nthDerivative f D_f) k).1 c) / (x - c)) b - L) < ε))))), {c : ℝ | ∃ L : ℝ, ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ ((Parley.Items.Tests.Elaborator.CalculusTarget.nthDerivative f D_f) k).2) ∧ (∀ ε : ℝ, ε > 0 → (∃ a : ℝ, a > 0 ∧ (∀ b ∈ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ), b ≠ c ∧ abs (b - c) < a → abs ((fun x : ℝ => (((Parley.Items.Tests.Elaborator.CalculusTarget.nthDerivative f D_f) k).1 x - ((Parley.Items.Tests.Elaborator.CalculusTarget.nthDerivative f D_f) k).1 c) / (x - c)) b - L) < ε)))}) := by
  exact (Classical.choose_spec (nthDerivative_exists f D_f)).2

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

theorem def_taylor_polynomial (c : ℝ) (f : ℝ → ℝ) (D_f : Set ℝ) (n : ℤ) (hn : 0 ≤ n) :
    (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Tests.Elaborator.CalculusTarget.nthDerivative f D_f k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Tests.Elaborator.CalculusTarget.nthDerivative f D_f k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) :=
  by rfl

end Parley.Items.Tests.Elaborator.CalculusTarget
