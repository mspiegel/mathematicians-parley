module

public import Reasoning
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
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

/-! Written from tests/elaborator/a-root-of-an-integrand.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ARootOfAnIntegrand.TheIntegralNamed

theorem the_integral_named (r : ℝ) (hH2 : ∀ t ∈ (Set.Icc (-r) r : Set ℝ), r ^ 2 - t ^ 2 ≥ 0) :
    LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun I => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc (-r) r : Set ℝ) ⊆ (Set.Icc (-r) r : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc (-r) r : Set ℝ) → (∀ c : ℤ → ℝ, Set.MapsTo c (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc (-r) r : Set ℝ) → ((x 0 = -r ∧ x n = r) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ c k ∧ c k ≤ x k) → ‖(∑ k ∈ Finset.Icc (1 : ℤ) n, (2 * ((r : ℂ) ^ 2 - (c k : ℂ) ^ 2) ^ (1 / 2 : ℂ) * ((x k : ℂ) - (x (k - 1) : ℂ)) : ℂ)) - (I : ℂ)‖ < ε))))) = LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun a => ∀ b : ℝ, b > 0 → (∃ d : ℝ, (d > 0 ∧ (Set.Icc (-r) r : Set ℝ) ⊆ (Set.Icc (-r) r : Set ℝ)) ∧ (∀ e : ℤ, 0 < e → (∀ f : ℤ → ℝ, Set.MapsTo f (Set.Icc (0 : ℤ) e : Set ℤ) (Set.Icc (-r) r : Set ℝ) → (∀ g : ℤ → ℝ, Set.MapsTo g (Set.Icc (1 : ℤ) e : Set ℤ) (Set.Icc (-r) r : Set ℝ) → ((f 0 = -r ∧ f e = r) ∧ (∀ h : ℤ, h ∈ Finset.Icc 1 e → 0 ≤ f h - f (h - 1) ∧ f h - f (h - 1) < d)) ∧ (∀ h : ℤ, h ∈ Finset.Icc 1 e → f (h - 1) ≤ g h ∧ g h ≤ f h) → ‖(∑ h ∈ Finset.Icc (1 : ℤ) e, (2 * ((r : ℂ) ^ 2 - (g h : ℂ) ^ 2) ^ (1 / 2 : ℂ) * ((f h : ℂ) - (f (h - 1) : ℂ)) : ℂ)) - (a : ℂ)‖ < b))))) := by
  have r6_1 : ∀ t ∈ (Set.Icc (-r) r : Set ℝ), r ^ 2 - t ^ 2 ≥ 0 := by exact hH2
  set! J : ℝ := LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun I => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc (-r) r : Set ℝ) ⊆ (Set.Icc (-r) r : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc (-r) r : Set ℝ) → (∀ c : ℤ → ℝ, Set.MapsTo c (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc (-r) r : Set ℝ) → ((x 0 = -r ∧ x n = r) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ c k ∧ c k ≤ x k) → ‖(∑ k ∈ Finset.Icc (1 : ℤ) n, (2 * ((r : ℂ) ^ 2 - (c k : ℂ) ^ 2) ^ (1 / 2 : ℂ) * ((x k : ℂ) - (x (k - 1) : ℂ)) : ℂ)) - (I : ℂ)‖ < ε))))) with hD1
  change J = LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun I => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Icc (-r) r : Set ℝ) ⊆ (Set.Icc (-r) r : Set ℝ)) ∧ (∀ n : ℤ, 0 < n → (∀ x : ℤ → ℝ, Set.MapsTo x (Set.Icc (0 : ℤ) n : Set ℤ) (Set.Icc (-r) r : Set ℝ) → (∀ t : ℤ → ℝ, Set.MapsTo t (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc (-r) r : Set ℝ) → ((x 0 = -r ∧ x n = r) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 ≤ x k - x (k - 1) ∧ x k - x (k - 1) < δ)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 n → x (k - 1) ≤ t k ∧ t k ≤ x k) → ‖(∑ k ∈ Finset.Icc (1 : ℤ) n, (2 * ((r : ℂ) ^ 2 - (t k : ℂ) ^ 2) ^ (1 / 2 : ℂ) * ((x k : ℂ) - (x (k - 1) : ℂ)) : ℂ)) - (I : ℂ)‖ < ε)))))
  -- 1. D1
  have r11_1 : ∀ t ∈ (Set.Icc (-r) r : Set ℝ), r ^ 2 - t ^ 2 ≥ 0 := by exact hH2
  simp (disch := omega) only [hD1]

end Parley.Tests.Elaborator.ARootOfAnIntegrand.TheIntegralNamed
