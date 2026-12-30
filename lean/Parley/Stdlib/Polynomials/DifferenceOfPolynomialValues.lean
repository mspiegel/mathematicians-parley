module

public import Functions
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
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
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sums
public import Parley.Stdlib.Polynomials.DescendingPowersStep

/-! Written from corpus/stdlib/polynomials.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Polynomials.DifferenceOfPolynomialValues

theorem difference_of_polynomial_values (a : ℤ → ℝ) (t : ℝ) (u : ℝ) (m : ℤ) (hH4 : 0 ≤ m) :
    (∑ j ∈ Finset.Icc (0 : ℤ) (m + 1), (a j * t ^ (m + 1 - j) : ℝ)) - (∑ j ∈ Finset.Icc (0 : ℤ) (m + 1), (a j * u ^ (m + 1 - j) : ℝ)) = (t - u) * (∑ j ∈ Finset.Icc (0 : ℤ) m, ((∑ l ∈ Finset.Icc (0 : ℤ) j, (a l * u ^ (j - l) : ℝ)) * t ^ (m - j) : ℝ)) := by
  set! P : ℝ → ℤ → ℝ := fun x : ℝ => fun M : ℤ => ∑ j ∈ Finset.Icc (0 : ℤ) M, (a j * x ^ (M - j) : ℝ) with hD1
  -- 1. proof
  have s1 : ∀ x : ℝ, ∀ M : ℤ, 0 ≤ M → P x (M + 1) = x * P x M + a (M + 1) := by
    intro x
    intro M hK2
    -- 1.1. mun:descending-powers-step m := M, t := x, from D1
    exact (Parley.Stdlib.Polynomials.DescendingPowersStep.descending_powers_step (m := M) hK2 (a := a) (t := x))
  -- 2. proof
  -- what this block shows, Lean's types give
  -- 3. proof
  have s3 : ∀ x : ℝ, P x 0 = a 0 := by
    intro x
    -- 3.1. calculation
    calc P x 0 = (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (a j * x ^ (0 - j) : ℝ)) := by simp (disch := omega) only [hD1]
      _ = a 0 * x ^ ((0 - 0) : ℤ).toNat := by (have hyp := (Parley.Items.Stdlib.Sums.mun_sum_single (t := (fun j : ℤ => a j * x ^ (0 - j))) (a := (0 : ℤ))); simp only [Int.reduceAdd, Int.reduceSub, Int.reduceMul, zpow_zero, zpow_one, zpow_ofNat] at hyp; simp (disch := omega) only [Int.reduceSub, Int.reduceToNat, Int.toNat_add, Int.toNat_mul, Nat.reduceSub] at ⊢; push_cast at hyp ⊢; linear_combination hyp)
      _ = a 0 * x ^ 0 := by norm_num
      _ = a 0 := by ring1
  set! b : ℤ → ℝ := fun j : ℤ => P u j with hD2
  -- 4. proof
  -- what this block shows, Lean's types give
  -- 5. mun:function-into, from 4
  -- 6. instantiate x := t in line 3
  have s6 : P t 0 = a 0 := by exact (s3 t)
  -- 7. instantiate x := u in line 3
  have s7 : P u 0 = a 0 := by exact (s3 u)
  -- 8. induction on M starting at 0
  have s8 : ∀ M : ℤ, 0 ≤ M → P t (M + 1) - P u (M + 1) = (t - u) * (∑ j ∈ Finset.Icc (0 : ℤ) M, (b j * t ^ (M - j) : ℝ)) := by
    intro M h_M
    replace h_M : 0 ≤ M := by omega
    induction M, h_M using LeanBridges.Functions.le_induction with
    | base =>
      -- 8.1. calculation
      have s8_1 : P t (0 + 1) = t * a 0 + a (0 + 1) := by
        calc P t (0 + 1) = t * P t 0 + a (0 + 1) := by exact (s1 t (0 : ℤ) (by norm_num))
          _ = t * a 0 + a (0 + 1) := congrArg (fun w : ℝ => t * w + a (0 + 1)) s6
      -- 8.2. calculation
      have s8_2 : P u (0 + 1) = u * a 0 + a (0 + 1) := by
        calc P u (0 + 1) = u * P u 0 + a (0 + 1) := by exact (s1 u (0 : ℤ) (by norm_num))
          _ = u * a 0 + a (0 + 1) := congrArg (fun w : ℝ => u * w + a (0 + 1)) s7
      -- 8.3. proof
      -- what this block shows, Lean's types give
      -- 8.4. calculation
      have s8_4 : (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (b j * t ^ (0 - j) : ℝ)) = a 0 := by
        calc (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (b j * t ^ (0 - j) : ℝ)) = b 0 * t ^ ((0 - 0) : ℤ).toNat := by (have hyp := (Parley.Items.Stdlib.Sums.mun_sum_single (t := (fun j : ℤ => b j * t ^ (0 - j))) (a := (0 : ℤ))); simp only [Int.reduceAdd, Int.reduceSub, Int.reduceMul, zpow_zero, zpow_one, zpow_ofNat] at hyp; simp (disch := omega) only [Int.reduceSub, Int.reduceToNat, Int.toNat_add, Int.toNat_mul, Nat.reduceSub] at ⊢; push_cast at hyp ⊢; linear_combination hyp)
          _ = b 0 * t ^ 0 := by norm_num
          _ = b 0 := by ring1
          _ = P u 0 := by simp (disch := omega) only [hD2]
          _ = a 0 := s7
      -- 8.5. calculation
      calc P t (0 + 1) - P u (0 + 1) = t * a 0 + a (0 + 1) - P u (0 + 1) := congrArg (fun w : ℝ => w - P u (0 + 1)) s8_1
        _ = t * a 0 + a (0 + 1) - (u * a 0 + a (0 + 1)) := congrArg (fun w : ℝ => t * a 0 + a (0 + 1) - w) s8_2
        _ = (t - u) * a 0 := by
            refine (show t * a 0 + a (0 + 1) - (u * a 0 + a (0 + 1)) = (t - u) * a 0 ↔ t * a 0 + a 1 - (u * a 0 + a 1) = (t - u) * a 0 by simp only [zero_add]).mpr ?_
            ring1
        _ = (t - u) * (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (b j * t ^ (0 - j) : ℝ)) := congrArg (fun w : ℝ => (t - u) * w) s8_4.symm
    | succ M hK8 hIH =>
      -- 8.6. instantiate x := t, M := M + 1 in line 1
      have s8_6 : P t (M + 1 + 1) = t * P t (M + 1) + a (M + 1 + 1) := by exact (s1 t (M + 1) (add_nonneg (hK8) (by norm_num)))
      -- 8.7. instantiate x := u, M := M + 1 in line 1
      have s8_7 : P u (M + 1 + 1) = u * P u (M + 1) + a (M + 1 + 1) := by exact (s1 u (M + 1) (add_nonneg (hK8) (by norm_num)))
      -- 8.8. mun:descending-powers-step m := M, a := b, from 5
      have s8_8 : (∑ j ∈ Finset.Icc (0 : ℤ) (M + 1), (b j * t ^ (M + 1 - j) : ℝ)) = t * (∑ j ∈ Finset.Icc (0 : ℤ) M, (b j * t ^ (M - j) : ℝ)) + b (M + 1) := by exact (Parley.Stdlib.Polynomials.DescendingPowersStep.descending_powers_step (m := M) hK8 (a := b) (t := t))
      -- 8.9. D2
      have s8_9 : b (M + 1) = P u (M + 1) := by simp (disch := omega) only [hD2]
      -- 8.10. calculation
      calc P t (M + 1 + 1) - P u (M + 1 + 1) = t * P t (M + 1) + a (M + 1 + 1) - P u (M + 1 + 1) := congrArg (fun w : ℝ => w - P u (M + 1 + 1)) s8_6
        _ = t * P t (M + 1) + a (M + 1 + 1) - (u * P u (M + 1) + a (M + 1 + 1)) := congrArg (fun w : ℝ => t * P t (M + 1) + a (M + 1 + 1) - w) s8_7
        _ = t * (P t (M + 1) - P u (M + 1)) + (t - u) * P u (M + 1) := by ring1
        _ = t * ((t - u) * (∑ j ∈ Finset.Icc (0 : ℤ) M, (b j * t ^ (M - j) : ℝ))) + (t - u) * P u (M + 1) := congrArg (fun w : ℝ => t * w + (t - u) * P u (M + 1)) hIH
        _ = t * ((t - u) * (∑ j ∈ Finset.Icc (0 : ℤ) M, (b j * t ^ (M - j) : ℝ))) + (t - u) * b (M + 1) := congrArg (fun w : ℝ => t * ((t - u) * (∑ j ∈ Finset.Icc (0 : ℤ) M, (b j * t ^ (M - j) : ℝ))) + (t - u) * w) s8_9.symm
        _ = (t - u) * (t * (∑ j ∈ Finset.Icc (0 : ℤ) M, (b j * t ^ (M - j) : ℝ)) + b (M + 1)) := by ring1
        _ = (t - u) * (∑ j ∈ Finset.Icc (0 : ℤ) (M + 1), (b j * t ^ (M + 1 - j) : ℝ)) := congrArg (fun w : ℝ => (t - u) * w) s8_8.symm
  -- 9. instantiate M := m in line 8
  have s9 : P t (m + 1) - P u (m + 1) = (t - u) * (∑ j ∈ Finset.Icc (0 : ℤ) m, (b j * t ^ (m - j) : ℝ)) := by exact (s8 m hH4)
  -- 10. restate D1, D2, 9
  exact s9

end Parley.Stdlib.Polynomials.DifferenceOfPolynomialValues
