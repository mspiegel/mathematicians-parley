module

public import Functions
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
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
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.ETranscendental.PowerAtMost
public import Parley.Proofs.Wiedijk.ETranscendental.ProductAtMost

/-! Written from proofs/wiedijk/e-transcendental.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.ETranscendental.FactorsAtMost

lemma factors_at_most (n : ℤ) (hH1 : 0 < n) (p : ℤ) (hH2 : 0 < p) (x : ℝ) (hH4 : 0 ≤ x) (hH5 : x ≤ (n : ℝ)) :
    (∀ m : ℤ, 0 ≤ m → m ≤ n → abs (∏ i ∈ Finset.Icc (1 : ℤ) m, ((x - (i : ℝ)) ^ p.toNat : ℝ)) ≤ ((n : ℝ) ^ p.toNat) ^ m.toNat) := by
  -- the theorem. induction on m starting at 0
  intro m h_m
  replace h_m : 0 ≤ m := by omega
  induction m, h_m using LeanBridges.Functions.le_induction with
  | base =>
    -- 1. proof
    have s1 : 0 ≤ n → abs (∏ i ∈ Finset.Icc (1 : ℤ) (0 : ℤ), ((x - (i : ℝ)) ^ p.toNat : ℝ)) ≤ ((n : ℝ) ^ p.toNat) ^ 0 := by
      intro hA1
      -- 1.1. mun:product-empty-range a := 1, b := 0
      have s1_1 : (∏ i ∈ Finset.Icc (1 : ℤ) (0 : ℤ), ((x - (i : ℝ)) ^ p.toNat : ℝ)) = 1 := by exact (Parley.Items.Stdlib.Sums.mun_product_empty_range (t := (fun i : ℤ => (x - (i : ℝ)) ^ p.toNat)) (a := (1 : ℤ)) (b := (0 : ℤ)) (by norm_num))
      -- 1.2. calculation
      have s1_2 : abs (∏ i ∈ Finset.Icc (1 : ℤ) (0 : ℤ), ((x - (i : ℝ)) ^ p.toNat : ℝ)) = ((n : ℝ) ^ p.toNat) ^ 0 := by
        calc abs (∏ i ∈ Finset.Icc (1 : ℤ) (0 : ℤ), ((x - (i : ℝ)) ^ p.toNat : ℝ)) = abs 1 := congrArg (fun t : ℝ => abs t) s1_1
          _ = 1 := by exact_mod_cast Parley.Items.Stdlib.Numbers.mun_abs_one
          _ = ((n : ℝ) ^ p.toNat) ^ 0 := by ring1
      -- 1.3. inequalities
      linarith only [s1_2]
    simpa only [Int.reduceToNat, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using s1
  | succ m hK hIH =>
    intro hA2
    -- 2. inequalities
    have s2 : m ≤ m + 1 := by linarith
    -- 3. transitivity, from 2, A2
    have s3 : m ≤ n := by exact le_trans s2 hA2
    -- 4. mun:modus-ponens P := m ≤ n, from IH, 3
    have s4 : abs (∏ i ∈ Finset.Icc (1 : ℤ) m, ((x - (i : ℝ)) ^ p.toNat : ℝ)) ≤ ((n : ℝ) ^ p.toNat) ^ m.toNat := by exact (Parley.Items.Stdlib.Reasoning.mun_modus_ponens (P := m ≤ n) (Q := abs (∏ i ∈ Finset.Icc (1 : ℤ) m, ((x - (i : ℝ)) ^ p.toNat : ℝ)) ≤ ((n : ℝ) ^ p.toNat) ^ m.toNat) hIH s3)
    -- 5. mun:product-extended a := 1, n := m
    have r1643_1 : 1 ≤ m + 1 := by linarith only [hK]
    have s5 : (∏ i ∈ Finset.Icc (1 : ℤ) (m + 1), ((x - (i : ℝ)) ^ p.toNat : ℝ)) = (∏ i ∈ Finset.Icc (1 : ℤ) m, ((x - (i : ℝ)) ^ p.toNat : ℝ)) * (x - ((m : ℝ) + 1)) ^ p.toNat := by
      have hI : (∏ k ∈ Finset.Icc (1 : ℤ) (m + 1), ((x - (k : ℝ)) ^ p.toNat : ℝ)) = (∏ k ∈ Finset.Icc (1 : ℤ) m, ((x - (k : ℝ)) ^ p.toNat : ℝ)) * (x - ((m : ℝ) + 1)) ^ p.toNat := by (have hyp := ((Parley.Items.Stdlib.Sums.mun_product_extended (t := (fun i : ℤ => (x - (i : ℝ)) ^ p.toNat)) (a := (1 : ℤ)) (n := m) r1643_1)); push_cast at hyp ⊢; exact hyp)
      exact hI
    set! Q : ℝ := ∏ i ∈ Finset.Icc (1 : ℤ) m, ((x - (i : ℝ)) ^ p.toNat : ℝ) with hD3
    -- 6. inequalities
    have s6 : m + 1 - n ≤ 0 := by linarith only [hA2]
    -- 7. transitivity, from 6, H4
    have s7 : (m : ℝ) + 1 - (n : ℝ) ≤ x := by exact le_trans (show (m : ℝ) + 1 - (n : ℝ) ≤ 0 by exact_mod_cast s6) hH4
    -- 8. inequalities, from H5, K
    have s8 : x ≤ (m : ℝ) + 1 + (n : ℝ) := by linarith only [hH5, (show (m : ℝ) ≥ 0 by exact_mod_cast hK)]
    -- 9. mun:abs-difference-le c := m + 1, δ := n, from 7, 8
    have s9 : abs (x - ((m : ℝ) + 1)) ≤ (n : ℝ) := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_le (x := x) (c := (m : ℝ) + 1) (δ := (n : ℝ)))).mpr ⟨s7, s8⟩
    -- 10. mun:abs-nonneg x := x − (m + 1)
    have s10 : abs (x - ((m : ℝ) + 1)) ≥ 0 := by
      have hI : abs (x - ((m : ℝ) + 1)) ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (x : ℂ) - ((m : ℂ) + 1))))
      exact hI
    -- 11. calculation
    have s11 : abs ((x - ((m : ℝ) + 1)) ^ p.toNat) ≤ (n : ℝ) ^ p.toNat := by
      calc abs ((x - ((m : ℝ) + 1)) ^ p.toNat) = abs (x - ((m : ℝ) + 1)) ^ p.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_abs_power (x := x - ((m : ℝ) + 1)) (n := p) (le_of_lt hH2))
        _ ≤ (n : ℝ) ^ p.toNat := by exact (Parley.Proofs.Wiedijk.ETranscendental.PowerAtMost.power_at_most (x := abs (x - ((m : ℝ) + 1))) (y := (n : ℝ)) (n := p) hH2 s10 s9)
    -- 12. mun:abs-nonneg x := (x − (m + 1))^p
    have s12 : abs ((x - ((m : ℝ) + 1)) ^ p.toNat) ≥ 0 := by
      have hI : abs ((x - ((m : ℝ) + 1)) ^ p.toNat) ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := ((x : ℂ) - ((m : ℂ) + 1)) ^ p.toNat)))
      exact hI
    -- 13. mun:power-nat a := n^p
    have s13 : 0 < (n ^ p.toNat) ^ m.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_nat (a := n ^ p.toNat) (pow_pos (hH1) _) (m := m) hK)
    -- 14. inequalities, from 13
    have s14 : (n ^ p.toNat) ^ m.toNat ≥ 0 := by linarith only [s13]
    -- 15. calculation
    calc abs (∏ i ∈ Finset.Icc (1 : ℤ) (m + 1), ((x - (i : ℝ)) ^ p.toNat : ℝ)) = abs ((∏ i ∈ Finset.Icc (1 : ℤ) m, ((x - (i : ℝ)) ^ p.toNat : ℝ)) * (x - ((m : ℝ) + 1)) ^ p.toNat) := congrArg (fun t : ℝ => abs t) s5
      _ = abs (Q * (x - ((m : ℝ) + 1)) ^ p.toNat) := by simp (disch := omega) only [hD3]
      _ = abs Q * abs ((x - ((m : ℝ) + 1)) ^ p.toNat) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_product (x := Q) (y := (x - ((m : ℝ) + 1)) ^ p.toNat))
      _ ≤ ((n : ℝ) ^ p.toNat) ^ m.toNat * (n : ℝ) ^ p.toNat := by exact (Parley.Proofs.Wiedijk.ETranscendental.ProductAtMost.product_at_most (a := abs Q) (b := abs ((x - ((m : ℝ) + 1)) ^ p.toNat)) (c := ((n : ℝ) ^ p.toNat) ^ m.toNat) (d := (n : ℝ) ^ p.toNat) s4 s11 s12 (by exact_mod_cast s14))
      _ = ((n : ℝ) ^ p.toNat) ^ (m + 1).toNat := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := (n : ℝ) ^ p.toNat) (m := m) hK).symm

end Parley.Proofs.Wiedijk.ETranscendental.FactorsAtMost
