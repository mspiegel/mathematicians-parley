module

public import Reasoning
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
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
public import Mathlib.Tactic.SetNotationForOrder

/-! Written from tests/elaborator/the-letter-i-of-a-define.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.TheLetterIOfADefine.IntegralI

theorem integral_i (f : ℝ → ℝ) (hH2 : LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun I => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) → ((x 0 = 0 ∧ x n = 1) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ)) - I) < ε))))) = 7) :
    LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun I => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) → ((x 0 = 0 ∧ x n = 1) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (f (t k) * (x k - x (k - 1)) : ℝ)) - I) < ε))))) = 7 := by
  -- 1. restate H2
  exact hH2

end Parley.Tests.Elaborator.TheLetterIOfADefine.IntegralI
