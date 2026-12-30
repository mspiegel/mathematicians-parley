module

public import Reasoning
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder

/-! Written from tests/elaborator/integral.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.Integral.IntegralOfAQuotient

theorem integral_of_a_quotient (a : ℝ) (b : ℝ) (hH3 : ∀ t ∈ (Set.Icc a b : Set ℝ), t ≠ 0) :
    LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun I => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ c : ℤ → ℝ, Set.MapsTo c (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ c k ∧ c k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / c k * (x k - x (k - 1)) : ℝ)) - I) < ε))))) = LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun d => ∀ e : ℝ, e > 0 → (∃ f : ℝ, (f > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ g : ℤ, 0 < g → (∀ h : ℤ → ℝ, Set.MapsTo h (Set.Icc (0 : ℤ) g : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ i : ℤ → ℝ, Set.MapsTo i (Set.Icc (1 : ℤ) g : Set ℤ) (Set.Icc a b : Set ℝ) → ((h 0 = a ∧ h g = b) ∧ (∀ j : ℤ, j ∈ Finset.Icc 1 g → 0 ≤ h j - h (j - 1) ∧ h j - h (j - 1) < f)) ∧ (∀ j : ℤ, j ∈ Finset.Icc 1 g → h (j - 1) ≤ i j ∧ i j ≤ h j) → abs ((∑ j ∈ Finset.Icc (1 : ℤ) g, (1 / i j * (h j - h (j - 1)) : ℝ)) - d) < e))))) := by
  have r50_1 : ∀ t ∈ (Set.Icc a b : Set ℝ), t ≠ 0 := by exact hH3
  set! Q : ℝ := LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun I => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ c : ℤ → ℝ, Set.MapsTo c (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ c k ∧ c k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / c k * (x k - x (k - 1)) : ℝ)) - I) < ε))))) with hD1
  change Q = LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun I => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc a b : Set ℝ) → ((x 0 = a ∧ x n = b) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / t k * (x k - x (k - 1)) : ℝ)) - I) < ε)))))
  -- 1. D1
  have r55_1 : ∀ t ∈ (Set.Icc a b : Set ℝ), t ≠ 0 := by exact hH3
  simp (disch := omega) only [hD1]

end Parley.Tests.Elaborator.Integral.IntegralOfAQuotient
