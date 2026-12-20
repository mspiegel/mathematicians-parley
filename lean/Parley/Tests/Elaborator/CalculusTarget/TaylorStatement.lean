module

public import Counting
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Tests.Elaborator.CalculusTarget

/-! Written from tests/elaborator/calculus-target.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.CalculusTarget.TaylorStatement

theorem taylor_statement (I : Set ℝ) (hH1 : I ⊆ (Set.univ : Set ℝ)) (hH2 : I ⊆ (Set.univ : Set ℝ) ∧ (∀ x ∈ I, ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ I)) (f : ℝ → ℝ) (hH3 : Set.MapsTo f I (Set.univ : Set ℝ)) (n : ℤ) (hH4 : 0 ≤ n) (hH5 : ∀ c ∈ I, ∃ L : ℝ, ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Tests.Elaborator.CalculusTarget.nthDerivative f I n).2) ∧ (∀ ε : ℝ, ε > 0 → (∃ a : ℝ, a > 0 ∧ (∀ b ∈ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ), b ≠ c ∧ abs (b - c) < a → abs ((fun x : ℝ => ((Parley.Items.Tests.Elaborator.CalculusTarget.nthDerivative f I n).1 x - (Parley.Items.Tests.Elaborator.CalculusTarget.nthDerivative f I n).1 c) / (x - c)) b - L) < ε)))) (c : ℝ) (hH6 : c ∈ I) (x : ℝ) (hH7 : x ∈ I) (hH8 : x ≠ c) (hH10 : ∃ ξ : ℝ, (c < ξ ∧ ξ < x ∨ x < ξ ∧ ξ < c) ∧ f x = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Tests.Elaborator.CalculusTarget.nthDerivative f I k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) x + (Parley.Items.Tests.Elaborator.CalculusTarget.nthDerivative f I (n + 1)).1 ξ / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (x - c) ^ (n + 1).toNat) :
    (∃ ξ : ℝ, (c < ξ ∧ ξ < x ∨ x < ξ ∧ ξ < c) ∧ f x = (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Tests.Elaborator.CalculusTarget.nthDerivative f I k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) x + (Parley.Items.Tests.Elaborator.CalculusTarget.nthDerivative f I (n + 1)).1 ξ / (LeanBridges.Counting.factorial (n + 1) : ℝ) * (x - c) ^ (n + 1).toNat) := by
  set P : ℝ → ℝ := (fun x : ℝ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((Parley.Items.Tests.Elaborator.CalculusTarget.nthDerivative f I k).1 c / (LeanBridges.Counting.factorial k : ℝ) * (x - c) ^ k.toNat : ℝ)) with hH9
  -- 1. restate H10
  exact hH10

end Parley.Tests.Elaborator.CalculusTarget.TaylorStatement
