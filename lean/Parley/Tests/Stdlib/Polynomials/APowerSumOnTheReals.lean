module

public import Reasoning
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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Stdlib.Polynomials.PowerSumOnTheReals

/-! Written from tests/stdlib/polynomials.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Polynomials.APowerSumOnTheReals

theorem a_power_sum_on_the_reals (b : ℤ → ℝ) (m : ℤ) (hH2 : 0 ≤ m) (g : ℝ → ℝ) (hH4 : ∀ x : ℝ, g x = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), (b k * x ^ k.toNat : ℝ))) :
    (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) 2 = (∑ k ∈ Finset.Icc (0 : ℤ) m, (((k : ℝ) + 1) * b (k + 1) * 2 ^ k.toNat : ℝ)) := by
  -- 1. thm:power-sum-on-the-reals a := b, n := m, h := g, from H1, H4
  have s1 : ∀ x : ℝ, (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) x = (∑ k ∈ Finset.Icc (0 : ℤ) m, (((k : ℝ) + 1) * b (k + 1) * x ^ k.toNat : ℝ)) := by exact (Parley.Stdlib.Polynomials.PowerSumOnTheReals.power_sum_on_the_reals (a := b) (n := m) hH2 (h := g) hH4).2
  -- 2. instantiate x := 2 in line 1
  exact (s1 (2 : ℝ))

end Parley.Tests.Stdlib.Polynomials.APowerSumOnTheReals
