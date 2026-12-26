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
public import Mathlib.Data.Set.Function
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
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.DerivativeFiniteSum
public import Parley.Stdlib.Derivatives.DerivativeValue

/-! Written from corpus/stdlib/polynomials.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Polynomials.PowerSumOnTheReals

theorem power_sum_on_the_reals (a : ℤ → ℝ) (n : ℤ) (hH2 : 0 ≤ n) (h : ℝ → ℝ) (hH4 : ∀ x : ℝ, h x = (∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), (a k * x ^ k.toNat : ℝ))) :
    (∀ c : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - L) < ε))) ∧ (∀ x : ℝ, (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - L) < ε)))) x = (∑ k ∈ Finset.Icc (0 : ℤ) n, (((k : ℝ) + 1) * a (k + 1) * x ^ k.toNat : ℝ))) := by
  -- 1. mun:subset-self X := ℝ
  have s1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 2. proof
  have s2 : ∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - (∑ k ∈ Finset.Icc (0 : ℤ) n, (((k : ℝ) + 1) * a (k + 1) * c ^ k.toNat : ℝ))) < ε)) := by
    intro c
    -- 2.1. mun:open-interval-real a := c − 1, b := c + 1
    have s2_1 : (Set.Ioo (c - 1) (c + 1) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := c - 1) (b := c + 1))
    -- 2.2. thm:derivative-finite-sum D := ℝ, r := 1, from H4, 1, 2.1
    exact (Parley.Stdlib.Derivatives.DerivativeFiniteSum.derivative_finite_sum (D := (Set.univ : Set ℝ)) s1 (a := a) (n := n) hH2 (h := h) (Set.mapsTo_univ _ _) (c := c) (r := (1 : ℝ)) (by norm_num) s2_1 (by simpa only [Set.mem_univ, forall_const] using hH4))
  -- 3. proof
  have s3 : ∀ c : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - L) < ε)) := by
    intro c
    -- 3.1. exhibit, from 2
    have s3_1 : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - L) < ε)) := ⟨∑ k ∈ Finset.Icc (0 : ℤ) n, (((k : ℝ) + 1) * a (k + 1) * c ^ k.toNat : ℝ), (s2 c)⟩
    -- 3.2. def:differentiable-at, from 3.1
    exact s3_1
  -- 4. def:differentiable-on, from 3
  have s4 : ∀ c : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - L) < ε)) := s3
  -- 5. proof
  have s5 : ∀ x : ℝ, (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - L) < ε)))) x = (∑ k ∈ Finset.Icc (0 : ℤ) n, (((k : ℝ) + 1) * a (k + 1) * x ^ k.toNat : ℝ)) := by
    intro x
    -- 5.1. instantiate c := x in line 2
    have s5_1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ b : ℝ, 0 < abs (b - x) ∧ abs (b - x) < δ → abs ((h b - h x) / (b - x) - (∑ k ∈ Finset.Icc (0 : ℤ) n, (((k : ℝ) + 1) * a (k + 1) * x ^ k.toNat : ℝ))) < ε)) := by exact (s2 x)
    -- 5.2. thm:derivative-value D := ℝ, c := x, from 1, 5.1
    exact (Parley.Stdlib.Derivatives.DerivativeValue.derivative_value (D := (Set.univ : Set ℝ)) s1 (f := h) (Set.mapsTo_univ _ _) (c := x) (L := ∑ k ∈ Finset.Icc (0 : ℤ) n, (((k : ℝ) + 1) * a (k + 1) * x ^ k.toNat : ℝ)) s5_1).2
  -- 6. join 4, 5
  have s6a : ∀ c : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - L) < ε)) := s4
  have s6b : ∀ x : ℝ, (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - L) < ε)))) x = (∑ k ∈ Finset.Icc (0 : ℤ) n, (((k : ℝ) + 1) * a (k + 1) * x ^ k.toNat : ℝ)) := s5
  exact ⟨s6a, s6b⟩

end Parley.Stdlib.Polynomials.PowerSumOnTheReals
