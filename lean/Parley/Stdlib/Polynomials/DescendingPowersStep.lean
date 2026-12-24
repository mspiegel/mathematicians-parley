module

public import PowerTactics
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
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
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums

/-! Written from corpus/stdlib/polynomials.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Polynomials.DescendingPowersStep

theorem descending_powers_step (m : ℤ) (hH1 : 0 ≤ m) (a : ℤ → ℝ) (t : ℝ) :
    (∑ j ∈ Finset.Icc (0 : ℤ) (m + 1), (a j * t ^ (m + 1 - j) : ℝ)) = t * (∑ j ∈ Finset.Icc (0 : ℤ) m, (a j * t ^ (m - j) : ℝ)) + a (m + 1) := by
  -- 1. proof
  have s1 : ∀ j : ℤ, j ∈ Finset.Icc 0 m → a j * t ^ (m + 1 - j) = t * (a j * t ^ (m - j)) := by
    intro j hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 1.1. mun:range-difference a := 0, n := m, from K1
    have s1_1 : 0 ≤ m - j := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := m) (k := j) hK1)
    -- 1.2. algebra
    have s1_2 : m - j + 1 = m + 1 - j := by ring1
    -- 1.3. membership, from 1.1, 1.2
    have s1_3 : 0 ≤ m + 1 - j := le_of_le_of_eq (add_nonneg (s1_1) (by norm_num)) s1_2
    -- 1.4. calculation
    have r1441_1 : 0 ≤ m - j := by exact s1_1
    have r1441_2 : 0 ≤ m + 1 - j := by exact s1_3
    have s1_4 : t ^ (m + 1 - j) = t ^ (m - j) * t := by
      calc t ^ (m + 1 - j) = t ^ (m - j + 1) := by (have h := congrArg (fun u : ℤ => t ^ u) s1_2.symm; push_cast at h ⊢; exact_mod_cast h)
        _ = t ^ (m - j) * t := by (have h := (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := t) (m := m - j) r1441_1); simp only [parley_zpow_toNat (n := m - j + 1) (h := add_nonneg (r1441_1) (by norm_num)), parley_zpow_toNat (n := m - j) (h := r1441_1)] at h ⊢; exact_mod_cast h)
    -- 1.5. algebra, from 1.4
    have r1448_1 : 0 ≤ m - j := by exact s1_1
    have r1448_2 : 0 ≤ m + 1 - j := by exact s1_3
    linear_combination (a j) * s1_4
  -- 2. proof
  -- what this block shows, Lean's types give
  -- 3. algebra
  have s3 : m + 1 - (m + 1) = 0 := by ring1
  -- 4. calculation
  have s4 : (∑ j ∈ Finset.Icc (0 : ℤ) m, (a j * t ^ (m + 1 - j) : ℝ)) = t * (∑ j ∈ Finset.Icc (0 : ℤ) m, (a j * t ^ (m - j) : ℝ)) := by
    calc (∑ j ∈ Finset.Icc (0 : ℤ) m, (a j * t ^ (m + 1 - j) : ℝ)) = (∑ j ∈ Finset.Icc (0 : ℤ) m, (t * (a j * t ^ (m - j)) : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun j : ℤ => a j * t ^ (m + 1 - j))) (u := (fun j : ℤ => t * (a j * t ^ (m - j)))) (a := (0 : ℤ)) (b := m) s1)
      _ = t * (∑ j ∈ Finset.Icc (0 : ℤ) m, (a j * t ^ (m - j) : ℝ)) := by
          have hI : t * (∑ k ∈ Finset.Icc (0 : ℤ) m, (a k * t ^ (m - k) : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, (t * (a k * t ^ (m - k)) : ℝ)) := by exact ((Parley.Items.Stdlib.Sums.mun_sum_scaled (t := (fun j : ℤ => a j * t ^ (m - j))) (a := (0 : ℤ)) (b := m) (c := t)))
          exact hI.symm
  -- 5. calculation
  have r1478_1 : m + 1 - (m + 1) = 0 := by exact s3
  calc (∑ j ∈ Finset.Icc (0 : ℤ) (m + 1), (a j * t ^ (m + 1 - j) : ℝ)) = (∑ j ∈ Finset.Icc (0 : ℤ) m, (a j * t ^ (m + 1 - j) : ℝ)) + a (m + 1) * t ^ (m + 1 - (m + 1)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_last (t := (fun j : ℤ => a j * t ^ (m + 1 - j))) (n := m) hH1)
    _ = (∑ j ∈ Finset.Icc (0 : ℤ) m, (a j * t ^ (m + 1 - j) : ℝ)) + a (m + 1) * t ^ 0 := by (have h := congrArg (fun u : ℤ => (∑ j ∈ Finset.Icc (0 : ℤ) m, (a j * t ^ (m + 1 - j) : ℝ)) + a (m + 1) * t ^ u) s3; push_cast at h ⊢; exact_mod_cast h)
    _ = t * (∑ j ∈ Finset.Icc (0 : ℤ) m, (a j * t ^ (m - j) : ℝ)) + a (m + 1) * t ^ 0 := congrArg (fun u : ℝ => u + a (m + 1) * t ^ 0) s4
    _ = t * (∑ j ∈ Finset.Icc (0 : ℤ) m, (a j * t ^ (m - j) : ℝ)) + a (m + 1) := by ring1

end Parley.Stdlib.Polynomials.DescendingPowersStep
