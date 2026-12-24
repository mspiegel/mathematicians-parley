module

public import Functions
public import Reasoning
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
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
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Polynomials
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums
public import Parley.Stdlib.Derivatives.DerivativeType
public import Parley.Stdlib.Derivatives.DifferentiableOnContinuous
public import Parley.Stdlib.Polynomials.PowerSumOnTheReals

/-! Written from corpus/stdlib/polynomials.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Polynomials.PolynomialOnTheReals

theorem polynomial_on_the_reals (F : ℂ → ℂ) (hH2 : ∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℤ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℤ) ∧ (∀ z : ℂ, F z = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((a k : ℂ) * z ^ k.toNat : ℂ))))) (f : ℝ → ℝ) (hH4 : ∀ x : ℝ, (f x : ℂ) = F (x : ℂ)) :
    ((Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (f x - f c) < ε)))) ∧ (∀ c : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))) ∧ LeanBridges.Functions.HasType (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((Set.univ : Set ℝ) ⊆ {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) x - (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c) < ε)))) := by
  -- 1. P2, from H2
  have s1 : ∃ n : ℤ, 0 ≤ n ∧ (∃ a : ℤ → ℤ, Set.MapsTo a (Set.Icc (0 : ℤ) n : Set ℤ) (Set.univ : Set ℤ) ∧ (∀ z : ℂ, F z = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((a k : ℂ) * z ^ k.toNat : ℂ)))) := hH2
  -- 2. obtain n, a from line 1
  obtain ⟨n, s2a, a, _, s2b⟩ := s1
  set b : ℤ → ℝ := fun k : ℤ => @ite _ (k ≤ n) (Classical.propDecidable (k ≤ n)) (a k : ℝ) 0 with hD1
  -- 3. proof
  -- what this block shows, Lean's types give
  -- 4. mun:function-into, from 3
  -- 5. D1
  have r1257_1 : ¬ n + 1 ≤ n := by linarith
  have s5 : b (n + 1) = 0 := by simp (disch := omega) only [hD1, ↓ite_eq_right r1257_1]
  -- 6. D1
  have r1261_1 : ¬ n + 1 + 1 ≤ n := by linarith
  have s6 : b (n + 1 + 1) = 0 := by simp (disch := omega) only [hD1, ↓ite_eq_right r1261_1]
  -- 7. proof
  have s7 : ∀ x : ℝ, f x = (∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), (b k * x ^ k.toNat : ℝ)) := by
    intro x
    -- 7.1. proof
    have s7_1 : ∀ k : ℤ, k ∈ Finset.Icc 0 n → (a k : ℝ) * x ^ k.toNat = b k * x ^ k.toNat := by
      intro k hK3
      have hK3_bounds := Finset.mem_Icc.mp hK3
      -- 7.1.1. mun:range-bounds a := 0, b := n, from K3
      have s7_1_1 : k ≤ n := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (0 : ℤ)) (b := n) (k := k) hK3)
      -- 7.1.2. D1, from 7.1.1
      have s7_1_2 : b k = (a k : ℝ) := by simp (disch := omega) only [hD1, ↓ite_eq_left s7_1_1]
      -- 7.1.3. substitute b(k) = a(k) (line 7.1.2)
      exact congrArg (fun t : ℝ => t * x ^ k.toNat) s7_1_2.symm
    -- 7.2. proof
    -- what this block shows, Lean's types give
    -- 7.3. proof
    -- what this block shows, Lean's types give
    -- 7.4. mun:sum-real a := 0, b := n, from 7.3
    -- 7.5. instantiate z := x in line 2
    have s7_5 : F (x : ℂ) = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((a k : ℂ) * (x : ℂ) ^ k.toNat : ℂ)) := by exact (s2b (x : ℂ))
    -- 7.6. calculation
    have h := by
      calc (f x : ℂ) = F (x : ℂ) := by exact (hH4 x)
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((a k : ℂ) * (x : ℂ) ^ k.toNat : ℂ)) := s7_5
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((b k : ℂ) * (x : ℂ) ^ k.toNat : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun k : ℤ => (a k : ℂ) * (x : ℂ) ^ k.toNat)) (u := (fun k : ℤ => (b k : ℂ) * (x : ℂ) ^ k.toNat)) (a := (0 : ℤ)) (b := n) (by intro k h_k; exact_mod_cast s7_1 k h_k))
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((b k : ℂ) * (x : ℂ) ^ k.toNat : ℂ)) + 0 * (x : ℂ) ^ (n + 1).toNat := by ring1
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((b k : ℂ) * (x : ℂ) ^ k.toNat : ℂ)) + (b (n + 1) : ℂ) * (x : ℂ) ^ (n + 1).toNat := by
            have e_w : 0 = (b (n + 1) : ℂ) := by have h := congrArg (fun x : ℝ => (x : ℂ)) s5.symm; push_cast at h ⊢; linear_combination h
            exact congrArg (fun t : ℂ => (∑ k ∈ Finset.Icc (0 : ℤ) n, ((b k : ℂ) * (x : ℂ) ^ k.toNat : ℂ)) + t * (x : ℂ) ^ (n + 1).toNat) e_w
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), ((b k : ℂ) * (x : ℂ) ^ k.toNat : ℂ)) := by
            have hI : (∑ a ∈ Finset.Icc (0 : ℤ) (n + 1), ((b a : ℂ) * (x : ℂ) ^ a.toNat : ℂ)) = (∑ a ∈ Finset.Icc (0 : ℤ) n, ((b a : ℂ) * (x : ℂ) ^ a.toNat : ℂ)) + (b (n + 1) : ℂ) * (x : ℂ) ^ (n + 1).toNat := by exact ((Parley.Items.Stdlib.Sums.mun_sum_last (t := (fun k : ℤ => (b k : ℂ) * (x : ℂ) ^ k.toNat)) (n := n) s2a))
            exact hI.symm
    exact_mod_cast h
  -- 8. thm:power-sum-on-the-reals a := b, h := f, from 4, 7
  have s8a : ∀ c : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := by exact (Parley.Stdlib.Polynomials.PowerSumOnTheReals.power_sum_on_the_reals (a := b) (n := n) s2a (h := f) s7).1
  have s8b : ∀ x : ℝ, (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) x = (∑ k ∈ Finset.Icc (0 : ℤ) n, (((k : ℝ) + 1) * b (k + 1) * x ^ k.toNat : ℝ)) := by exact (Parley.Stdlib.Polynomials.PowerSumOnTheReals.power_sum_on_the_reals (a := b) (n := n) s2a (h := f) s7).2
  -- 9. mun:subset-self X := ℝ
  have s9 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 10. thm:differentiable-on-continuous D := ℝ, from 8, 9
  have s10 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (f x - f c) < ε))) := by simpa only [Set.mem_univ, forall_const, gt_iff_lt] using (Parley.Stdlib.Derivatives.DifferentiableOnContinuous.differentiable_on_continuous (D := (Set.univ : Set ℝ)) s9 (f := f) (Set.mapsTo_univ _ _) (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s8a))
  -- 11. mun:derivative-type D := ℝ, from 8, 9
  have s11 : LeanBridges.Functions.HasType (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} (Set.univ : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Stdlib.Derivatives.DerivativeType.derivative_type (D := (Set.univ : Set ℝ)) s9 (f := f) (Set.mapsTo_univ _ _) (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using s8a))
  set d : ℤ → ℝ := fun k : ℤ => ((k : ℝ) + 1) * b (k + 1) with hD2
  -- 12. proof
  -- what this block shows, Lean's types give
  -- 13. mun:function-into, from 12
  -- 14. calculation
  have s14 : d (n + 1) = 0 := by
    calc d (n + 1) = ((n : ℝ) + 1 + 1) * b (n + 1 + 1) := by simp (disch := omega) only [hD2]; push_cast; norm_num
      _ = ((n : ℝ) + 1 + 1) * 0 := congrArg (fun t : ℝ => ((n : ℝ) + 1 + 1) * t) s6
      _ = 0 := by ring1
  -- 15. proof
  have s15 : ∀ x : ℝ, (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) x = (∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), (d k * x ^ k.toNat : ℝ)) := by
    intro x
    -- 15.1. proof
    have s15_1 : ∀ k : ℤ, k ∈ Finset.Icc 0 n → ((k : ℝ) + 1) * b (k + 1) * x ^ k.toNat = d k * x ^ k.toNat := by
      intro k hK8
      have hK8_bounds := Finset.mem_Icc.mp hK8
      -- 15.1.1. D2
      have s15_1_1 : d k = ((k : ℝ) + 1) * b (k + 1) := by simp (disch := omega) only [hD2]
      -- 15.1.2. substitute d(k) = (k + 1)·b(k + 1) (line 15.1.1)
      exact congrArg (fun t : ℝ => t * x ^ k.toNat) s15_1_1.symm
    -- 15.2. proof
    -- what this block shows, Lean's types give
    -- 15.3. proof
    -- what this block shows, Lean's types give
    -- 15.4. proof
    -- what this block shows, Lean's types give
    -- 15.5. mun:sum-real a := 0, b := n, from 15.3
    -- 15.6. calculation
    calc (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) x = (∑ k ∈ Finset.Icc (0 : ℤ) n, (((k : ℝ) + 1) * b (k + 1) * x ^ k.toNat : ℝ)) := by exact (s8b x)
      _ = (∑ k ∈ Finset.Icc (0 : ℤ) n, (d k * x ^ k.toNat : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun k : ℤ => ((k : ℝ) + 1) * b (k + 1) * x ^ k.toNat)) (u := (fun k : ℤ => d k * x ^ k.toNat)) (a := (0 : ℤ)) (b := n) s15_1)
      _ = (∑ k ∈ Finset.Icc (0 : ℤ) n, (d k * x ^ k.toNat : ℝ)) + 0 * x ^ (n + 1).toNat := by ring1
      _ = (∑ k ∈ Finset.Icc (0 : ℤ) n, (d k * x ^ k.toNat : ℝ)) + d (n + 1) * x ^ (n + 1).toNat := congrArg (fun t : ℝ => (∑ k ∈ Finset.Icc (0 : ℤ) n, (d k * x ^ k.toNat : ℝ)) + t * x ^ (n + 1).toNat) s14.symm
      _ = (∑ k ∈ Finset.Icc (0 : ℤ) (n + 1), (d k * x ^ k.toNat : ℝ)) := by
          have hI : (∑ a ∈ Finset.Icc (0 : ℤ) (n + 1), (d a * x ^ a.toNat : ℝ)) = (∑ a ∈ Finset.Icc (0 : ℤ) n, (d a * x ^ a.toNat : ℝ)) + d (n + 1) * x ^ (n + 1).toNat := by exact ((Parley.Items.Stdlib.Sums.mun_sum_last (t := (fun k : ℤ => d k * x ^ k.toNat)) (n := n) s2a))
          exact hI.symm
  -- 16. thm:power-sum-on-the-reals a := d, h := f′, from 11, 13, 15
  have s16 : ∀ c : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))}) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) x - (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c) / (x - c) - L) < ε)) := by simpa only [s11.1] using (Parley.Stdlib.Polynomials.PowerSumOnTheReals.power_sum_on_the_reals (a := d) (n := n) s2a (h := (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))))) s15).1
  -- 17. thm:differentiable-on-continuous D := ℝ, f := f′, from 9, 11, 16
  have s17 : (Set.univ : Set ℝ) ⊆ {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) x - (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c) < ε))) := by simpa only [s11.1] using (by simpa only [Set.mem_univ, forall_const, gt_iff_lt] using (Parley.Stdlib.Derivatives.DifferentiableOnContinuous.differentiable_on_continuous (D := (Set.univ : Set ℝ)) s9 (f := (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))))) (Set.mapsTo_univ _ _) (by simpa only [gt_iff_lt, Set.mem_univ, forall_const] using (by simpa only [s11.1] using s16 : ∀ c : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) x - (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c) / (x - c) - L) < ε))))) : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) x - (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c) < ε))))
  -- 18. join 10, 8, 11, 17
  have s18a : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs (f x - f c) < ε))) := s10
  have s18b : ∀ c : ℝ, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)) := s8a
  have s18c : LeanBridges.Functions.HasType (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} (Set.univ : Set ℝ) (Set.univ : Set ℝ) := s11
  have s18d : (Set.univ : Set ℝ) ⊆ {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} ∧ (∀ c : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, abs (x - c) < δ → abs ((fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) x - (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) c) < ε))) := s17
  exact ⟨s18a, s18b, s18c, s18d⟩

end Parley.Stdlib.Polynomials.PolynomialOnTheReals
