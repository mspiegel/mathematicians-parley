module

public import Batteries.Tactic.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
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
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.AmGm.AmGmPower

/-! Written from proofs/wiedijk/am-gm.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.AmGm.AmGm

theorem am_gm (n : ℤ) (hH1 : 0 < n) (a : ℤ → ℝ) (hH3 : ∀ k : ℤ, k ∈ Finset.Icc 1 n → a k ≥ 0) :
    (∏ k ∈ Finset.Icc (1 : ℤ) n, (a k : ℝ)) ^ (1 / (n : ℝ)) ≤ (∑ k ∈ Finset.Icc (1 : ℤ) n, (a k : ℝ)) / (n : ℝ) := by
  set P : ℝ := ∏ k ∈ Finset.Icc (1 : ℤ) n, (a k : ℝ) with hD1
  set M : ℝ := (∑ k ∈ Finset.Icc (1 : ℤ) n, (a k : ℝ)) / (n : ℝ) with hD2
  -- 1. thm:am-gm-power, from D1, D2, H3
  have s1 : P ≤ M ^ n.toNat := by
    simp only [hD1, hD2] at ⊢
    push_cast at ⊢
    (have h := (Parley.Proofs.Wiedijk.AmGm.AmGmPower.am_gm_power (n := n) hH1 (a := a) hH3); push_cast at h; exact h)
  -- 2. mun:product-range-nonneg a := 1, b := n, from D1, H3
  have s2 : P ≥ 0 := by
    simp only [hD1] at ⊢
    push_cast at ⊢
    (have h := (Parley.Items.Stdlib.Sums.mun_product_range_nonneg (t := a) (a := (1 : ℤ)) (b := n) hH3); push_cast at h; exact h)
  -- 3. mun:sum-nonneg a := 1, b := n, from H3
  have s3 : (∑ k ∈ Finset.Icc (1 : ℤ) n, (a k : ℝ)) ≥ 0 := by exact (Parley.Items.Stdlib.Sums.mun_sum_nonneg (t := a) (a := (1 : ℤ)) (b := n) hH3)
  -- 4. mun:quotient-nonneg, from D2, H1, 3
  have s4 : M ≥ 0 := by
    simp only [hD2] at ⊢
    push_cast at ⊢
    (have h := (Parley.Items.Stdlib.Numbers.mun_quotient_nonneg (x := ∑ k ∈ Finset.Icc (1 : ℤ) n, (a k : ℝ)) (y := (n : ℝ)) s3 (by exact_mod_cast gt_iff_lt.mp hH1)); push_cast at h; exact h)
  have r270_1 : 1 / (n : ℚ) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_reciprocal_positive (x := (n : ℚ)) (by exact_mod_cast gt_iff_lt.mp hH1))
  set r : ℝ := P ^ (1 / (n : ℝ)) with hD3
  -- 5. mun:root-power x := P, from D3
  have s5 : r ^ n.toNat = P := by
    simp only [hD3] at ⊢
    push_cast at ⊢
    (have h := (Parley.Items.Stdlib.Numbers.mun_root_power (x := (P : ℂ)) (n := n) hH1); simp (disch := positivity) only [← Complex.ofReal_pow, ← Complex.ofReal_cpow, ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_intCast] at h; exact_mod_cast h)
  -- 6. contradiction
  have s6 : r ≤ M := by
    by_contra hS
    -- 6.1. inequalities, from S
    have s6_1 : M < r := by linarith only [hS]
    -- 6.2. mun:power-less, from 4, 6.1
    have s6_2 : M ^ n.toNat < r ^ n.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_less (x := M) (y := r) (n := n) hH1 s4 s6_1)
    -- 6.3. substitute r^n = P (line 5) into line 6.2
    have s6_3 : M ^ n.toNat < P := Eq.subst (motive := (fun t : ℝ => M ^ n.toNat < t)) s5 s6_2
    -- 6.4. inequalities, from 6.3
    have s6_4 : ¬ P ≤ M ^ n.toNat := by linarith only [s6_3]
    exact s6_4 s1
  -- 7. calculation
  have r294_1 : (∏ k ∈ Finset.Icc (1 : ℤ) n, (a k : ℝ)) ≥ 0 := by exact (Parley.Items.Stdlib.Sums.mun_product_range_nonneg (t := a) (a := (1 : ℤ)) (b := n) hH3)
  calc (∏ k ∈ Finset.Icc (1 : ℤ) n, (a k : ℝ)) ^ (1 / (n : ℝ)) = P ^ (1 / (n : ℝ)) := by simp (disch := omega) only [hD1]
    _ = r := by simp (disch := omega) only [hD3]
    _ ≤ M := s6
    _ = (∑ k ∈ Finset.Icc (1 : ℤ) n, (a k : ℝ)) / (n : ℝ) := by simp (disch := omega) only [hD2]

end Parley.Proofs.Wiedijk.AmGm.AmGm
