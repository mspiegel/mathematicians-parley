module

public import Counting
public import PowerTactics
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Analysis.Complex.Trigonometric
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
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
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
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.Basel.SineOfAnOddMultiple

/-! Written from proofs/wiedijk/basel.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Basel.CotangentSquaredIsARoot

lemma cotangent_squared_is_a_root (x : ℝ) (m : ℤ) (hH2 : 0 ≤ m) (hH3 : Real.sin x ≠ 0) (hH4 : Real.sin ((2 * (m : ℝ) + 1) * x) = 0) :
    (∑ j ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (-1) ^ j.toNat * ((Real.cos x / Real.sin x) ^ 2) ^ (m - j) : ℝ)) = 0 := by
  set p : ℝ := Real.sin x ^ 2 with hD1
  set t : ℝ := (Real.cos x / Real.sin x) ^ 2 with hD2
  -- 1. mun:power-nonzero a := sin(x), m := 2, from H3
  have s1 : Real.sin x ^ 2 ≠ 0 := by
    have hI : Real.sin x ^ 2 ≠ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_power_nonzero (a := Real.sin x) hH3 (m := (2 : ℤ))))
    exact hI
  -- 2. substitute sin(x)² = p (D1) into line 1
  have s2 : p ≠ 0 := Eq.subst (motive := (fun u : ℝ => u ≠ 0)) hD1.symm s1
  -- 3. calculation
  have s3 : Real.cos x ^ 2 = t * p := by
    calc Real.cos x ^ 2 = (Real.cos x / Real.sin x) ^ 2 * Real.sin x ^ 2 := by have hz1 : Real.sin x ≠ 0 := hH3; field
      _ = t * Real.sin x ^ 2 := by simp (disch := omega) only [hD2]
      _ = t * p := by simp (disch := omega) only [hD1]
  -- 4. proof
  have s4 : ∀ j : ℤ, j ∈ Finset.Icc 0 m → 0 ≤ m - j := by
    intro j hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 4.1. mun:range-difference a := 0, n := m, from K1
    exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := m) (k := j) hK1)
  -- 5. proof
  have s5 : ∀ j : ℤ, j ∈ Finset.Icc 0 m → (LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (Real.cos x ^ 2) ^ (m - j) * (-(Real.sin x ^ 2)) ^ j.toNat = p ^ m.toNat * ((LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (-1) ^ j.toNat * t ^ (m - j)) := by
    intro j hK2
    have hK2_bounds := Finset.mem_Icc.mp hK2
    -- 5.1. instantiate j := j in line 4, from K2
    have s5_1 : 0 ≤ m - j := by exact (s4 j hK2)
    -- 5.2. calculation
    have r1022_1 : 0 ≤ m - j := by exact s5_1
    have s5_2 : (Real.cos x ^ 2) ^ (m - j) = t ^ (m - j) * p ^ (m - j) := by
      calc (Real.cos x ^ 2) ^ (m - j) = (t * p) ^ (m - j) := congrArg (fun u : ℝ => u ^ (m - j)) s3
        _ = t ^ (m - j) * p ^ (m - j) := by (have h := (Parley.Items.Stdlib.Numbers.mun_power_of_product (a := t) (b := p) (n := m - j) r1022_1); simp only [parley_zpow_toNat (n := m - j) (h := r1022_1)] at h ⊢; exact_mod_cast h)
    -- 5.3. algebra, from D1
    have s5_3 : -(Real.sin x ^ 2) = -1 * p := by
      simp only [hD1] at ⊢
      ring1
    -- 5.4. calculation
    have s5_4 : (-(Real.sin x ^ 2)) ^ j.toNat = (-1) ^ j.toNat * p ^ j.toNat := by
      calc (-(Real.sin x ^ 2)) ^ j.toNat = (-1 * p) ^ j.toNat := congrArg (fun u : ℝ => u ^ j.toNat) s5_3
        _ = (-1) ^ j.toNat * p ^ j.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_of_product (a := (-1 : ℝ)) (b := p) (n := j) (le_trans (by norm_num) (Finset.mem_Icc.mp hK2).1))
    -- 5.5. algebra
    have s5_5 : m - j + j = m := by ring1
    -- 5.6. calculation
    have r1039_1 : 0 ≤ m - j := by exact s5_1
    have s5_6 : p ^ m.toNat = p ^ (m - j) * p ^ j.toNat := by
      calc p ^ m.toNat = p ^ (m - j + j) := by (have h := congrArg (fun u : ℤ => p ^ u) s5_5.symm; simp only [parley_zpow_toNat (n := m) (h := hH2), parley_zpow_toNat (n := m - j + j) (h := add_nonneg (r1039_1) (le_trans (by norm_num) (Finset.mem_Icc.mp hK2).1))] at h ⊢; exact_mod_cast h)
        _ = p ^ (m - j) * p ^ j.toNat := by (have h := (Parley.Items.Stdlib.Numbers.mun_exponent_sum (a := p) (m := m - j) r1039_1 (n := j) (le_trans (by norm_num) (Finset.mem_Icc.mp hK2).1)); simp only [parley_zpow_toNat (n := m - j + j) (h := add_nonneg (r1039_1) (le_trans (by norm_num) (Finset.mem_Icc.mp hK2).1)), parley_zpow_toNat (n := m - j) (h := r1039_1)] at h ⊢; exact_mod_cast h)
    -- 5.7. calculation
    have r1045_1 : 0 ≤ m - j := by exact s5_1
    calc (LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (Real.cos x ^ 2) ^ (m - j) * (-(Real.sin x ^ 2)) ^ j.toNat = (LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (t ^ (m - j) * p ^ (m - j)) * (-(Real.sin x ^ 2)) ^ j.toNat := congrArg (fun u : ℝ => (LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * u * (-(Real.sin x ^ 2)) ^ j.toNat) s5_2
      _ = (LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (t ^ (m - j) * p ^ (m - j)) * ((-1) ^ j.toNat * p ^ j.toNat) := congrArg (fun u : ℝ => (LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (t ^ (m - j) * p ^ (m - j)) * u) s5_4
      _ = p ^ (m - j) * p ^ j.toNat * ((LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (-1) ^ j.toNat * t ^ (m - j)) := by
          simp only [parley_zpow_toNat (n := m - j) (h := r1045_1)]
          ring_nf
      _ = p ^ m.toNat * ((LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (-1) ^ j.toNat * t ^ (m - j)) := congrArg (fun u : ℝ => u * ((LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (-1) ^ j.toNat * t ^ (m - j))) s5_6.symm
  set S : ℝ := ∑ j ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (-1) ^ j.toNat * t ^ (m - j) : ℝ) with hD3
  -- 6. calculation
  have s6 : (∑ j ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (Real.cos x ^ 2) ^ (m - j) * (-(Real.sin x ^ 2)) ^ j.toNat : ℝ)) = p ^ m.toNat * S := by
    calc (∑ j ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (Real.cos x ^ 2) ^ (m - j) * (-(Real.sin x ^ 2)) ^ j.toNat : ℝ)) = (∑ j ∈ Finset.Icc (0 : ℤ) m, (p ^ m.toNat * ((LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (-1) ^ j.toNat * t ^ (m - j)) : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun j : ℤ => (LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (Real.cos x ^ 2) ^ (m - j) * (-(Real.sin x ^ 2)) ^ j.toNat)) (u := (fun j : ℤ => p ^ m.toNat * ((LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (-1) ^ j.toNat * t ^ (m - j)))) (a := (0 : ℤ)) (b := m) s5)
      _ = p ^ m.toNat * (∑ j ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (-1) ^ j.toNat * t ^ (m - j) : ℝ)) := by
          have hI : p ^ m.toNat * (∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose (2 * m + 1) (2 * k + 1) : ℝ) * (-1) ^ k.toNat * t ^ (m - k) : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, (p ^ m.toNat * ((LeanBridges.Counting.choose (2 * m + 1) (2 * k + 1) : ℝ) * (-1) ^ k.toNat * t ^ (m - k)) : ℝ)) := by exact ((Parley.Items.Stdlib.Sums.mun_sum_scaled (t := (fun j : ℤ => (LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (-1) ^ j.toNat * t ^ (m - j))) (a := (0 : ℤ)) (b := m) (c := p ^ m.toNat)))
          exact hI.symm
      _ = p ^ m.toNat * S := by simp (disch := omega) only [hD3]
  -- 7. calculation
  have s7 : Real.sin x * p ^ m.toNat * S = 0 := by
    calc Real.sin x * p ^ m.toNat * S = Real.sin x * (p ^ m.toNat * S) := by ring1
      _ = Real.sin x * (∑ j ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (Real.cos x ^ 2) ^ (m - j) * (-(Real.sin x ^ 2)) ^ j.toNat : ℝ)) := congrArg (fun u : ℝ => Real.sin x * u) s6.symm
      _ = Real.sin ((2 * (m : ℝ) + 1) * x) := by exact (Parley.Proofs.Wiedijk.Basel.SineOfAnOddMultiple.sine_of_an_odd_multiple (x := x) (m := m) hH2).symm
      _ = 0 := hH4
  -- 8. mun:power-nonzero a := p, from 2
  have s8 : p ^ m.toNat ≠ 0 := by (have h := (Parley.Items.Stdlib.Numbers.mun_power_nonzero (a := p) s2 (m := m)); simp only [parley_zpow_toNat (n := m) (h := hH2)] at h ⊢; exact_mod_cast h)
  -- 9. mun:product-nonzero x := sin(x), y := p^m, from H3, 8
  have s9 : Real.sin x * p ^ m.toNat ≠ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonzero (x := Real.sin x) (y := p ^ m.toNat) hH3 s8)
  -- 10. mun:zero-product x := sin(x)·p^m, y := S, from 7
  have s10 : Real.sin x * p ^ m.toNat = 0 ∨ S = 0 := by exact ((Parley.Items.Stdlib.Numbers.mun_zero_product (x := Real.sin x * p ^ m.toNat) (y := S))).mp s7
  -- 11. mun:disjunctive-syllogism-left, from 9, 10
  have s11 : S = 0 := by exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism_left (P := Real.sin x * p ^ m.toNat = 0) (Q := S = 0) s10 s9)
  -- 12. restate D3, D2, 11
  exact s11

end Parley.Proofs.Wiedijk.Basel.CotangentSquaredIsARoot
