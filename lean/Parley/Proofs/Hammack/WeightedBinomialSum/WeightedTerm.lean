module

public import Counting
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Qify
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/hammack/weighted-binomial-sum.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.WeightedBinomialSum.WeightedTerm

lemma weighted_term (m : ℤ) (hH1 : 0 ≤ m) (k : ℤ) (hH2 : k ∈ Finset.Icc (1 : ℤ) (m + 1)) :
    k * (LeanBridges.Counting.choose (m + 1) k : ℤ) = (m + 1) * (LeanBridges.Counting.choose m (k - 1) : ℤ) := by
  -- 1. mun:range-bounds a := 1, b := m + 1, from H2
  have s1a : 1 ≤ k := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_1 (a := (1 : ℤ)) (b := m + 1) (k := k) hH2)
  have s1b : k ≤ m + 1 := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (1 : ℤ)) (b := m + 1) (k := k) hH2)
  -- 2. inequalities, from 1
  have s2a : k > 0 := by linarith only [s1a]
  have s2b : 0 ≤ k := by linarith only [s1a]
  have s2c : k ≤ m + 1 := by linarith only [s1b]
  -- 3. def:range-between a := 0, b := m + 1, from 2
  have s3 : k ∈ Finset.Icc (0 : ℤ) (m + 1) := ((Parley.Items.Stdlib.Sums.def_range_between (k := k) (a := (0 : ℤ)) (b := m + 1))).mpr ⟨s2b, s2c⟩
  -- 4. def:C n := m + 1, from 3
  have r31_1 : 0 ≤ m + 1 - k := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := m + 1) (k := k) s3)
  have s4 : (LeanBridges.Counting.choose (m + 1) k : ℚ) = (LeanBridges.Counting.factorial (m + 1) : ℚ) / ((LeanBridges.Counting.factorial (m + 1 - k) : ℚ) * (LeanBridges.Counting.factorial k : ℚ)) := by exact (Parley.Items.Stdlib.Counting.def_C_2 (n := m + 1) (add_nonneg (hH1) (by norm_num)) (k := k)) s3
  -- 5. inequalities, from 1
  have s5a : 0 ≤ k - 1 := by linarith only [s1a]
  have s5b : k - 1 ≤ m := by linarith only [s1b]
  -- 6. def:range-between k := k − 1, a := 0, b := m, from 5
  have s6 : k - 1 ∈ Finset.Icc (0 : ℤ) m := ((Parley.Items.Stdlib.Sums.def_range_between (k := k - 1) (a := (0 : ℤ)) (b := m))).mpr ⟨s5a, s5b⟩
  -- 7. algebra
  have s7 : m - (k - 1) = m + 1 - k := by ring1
  -- 8. substitute m − (k − 1) = (m + 1) − k (line 7)
  have s8 : (LeanBridges.Counting.factorial (m - (k - 1)) : ℤ) = (LeanBridges.Counting.factorial (m + 1 - k) : ℤ) := congrArg (fun t : ℤ => (LeanBridges.Counting.factorial t : ℤ)) s7
  -- 9. def:factorial n := m
  have s9 : (LeanBridges.Counting.factorial (m + 1) : ℤ) = (LeanBridges.Counting.factorial m : ℤ) * (m + 1) := by exact (Parley.Items.Stdlib.Counting.def_factorial_3 (n := m) hH1)
  -- 10. def:factorial n := k − 1
  have r50_1 : 0 ≤ k - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := k) (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hH2).1))
  have s10 : (LeanBridges.Counting.factorial (k - 1 + 1) : ℤ) = (LeanBridges.Counting.factorial (k - 1) : ℤ) * (k - 1 + 1) := by exact (Parley.Items.Stdlib.Counting.def_factorial_3 (n := k - 1) r50_1)
  -- 11. substitute
  have s11 : (LeanBridges.Counting.factorial k : ℤ) = (LeanBridges.Counting.factorial (k - 1) : ℤ) * k := by
    have c1 : k - 1 + 1 = k := by ring1
    have row1 : (LeanBridges.Counting.factorial k : ℤ) = (LeanBridges.Counting.factorial (k - 1) : ℤ) * k := Eq.subst (motive := (fun t : ℤ => (LeanBridges.Counting.factorial t : ℤ) = (LeanBridges.Counting.factorial (k - 1) : ℤ) * t)) c1 s10
    exact row1
  -- 12. mun:range-difference a := 1, n := m + 1, from H2
  have s12 : 0 ≤ m + 1 - k := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (1 : ℤ)) (n := m + 1) (k := k) hH2)
  -- 13. mun:factorial-nat n := (m + 1) − k, from 12
  have s13 : 0 < (LeanBridges.Counting.factorial (m + 1 - k) : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_factorial_nat (n := m + 1 - k) s12)
  -- 14. mun:factorial-nat n := k − 1
  have r65_1 : 0 ≤ k - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := k) (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hH2).1))
  have s14 : 0 < (LeanBridges.Counting.factorial (k - 1) : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_factorial_nat (n := k - 1) r65_1)
  -- 15. calculation
  have r69_1 : k - 1 ∈ Finset.Icc (0 : ℤ) m := by exact s6
  have r69_2 : 0 ≤ m + 1 - k := by exact s12
  have r69_3 : 0 ≤ m - (k - 1) := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := m) (k := k - 1) s6)
  have s15 : (LeanBridges.Counting.choose m (k - 1) : ℚ) = (LeanBridges.Counting.factorial m : ℚ) / ((LeanBridges.Counting.factorial (m + 1 - k) : ℚ) * (LeanBridges.Counting.factorial (k - 1) : ℚ)) := by
    calc (LeanBridges.Counting.choose m (k - 1) : ℚ) = (LeanBridges.Counting.factorial m : ℚ) / ((LeanBridges.Counting.factorial (m - (k - 1)) : ℚ) * (LeanBridges.Counting.factorial (k - 1) : ℚ)) := by exact (Parley.Items.Stdlib.Counting.def_C_2 (n := m) hH1 (k := k - 1)) r69_1
      _ = (LeanBridges.Counting.factorial m : ℚ) / ((LeanBridges.Counting.factorial (m + 1 - k) : ℚ) * (LeanBridges.Counting.factorial (k - 1) : ℚ)) := by
          have e_w : (LeanBridges.Counting.factorial (m - (k - 1)) : ℚ) = (LeanBridges.Counting.factorial (m + 1 - k) : ℚ) := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s8; push_cast at hyp ⊢; linear_combination hyp
          exact congrArg (fun t : ℚ => (LeanBridges.Counting.factorial m : ℚ) / (t * (LeanBridges.Counting.factorial (k - 1) : ℚ))) e_w
  -- 16. calculation
  have r77_1 : 0 < (LeanBridges.Counting.factorial (m + 1 - k) : ℤ) := by exact s13
  have r77_2 : 0 < (LeanBridges.Counting.factorial (k - 1) : ℤ) := by exact s14
  qify
  calc (k : ℚ) * (LeanBridges.Counting.choose (m + 1) k : ℚ) = (k : ℚ) * ((LeanBridges.Counting.factorial (m + 1) : ℚ) / ((LeanBridges.Counting.factorial (m + 1 - k) : ℚ) * (LeanBridges.Counting.factorial k : ℚ))) := congrArg (fun t : ℚ => (k : ℚ) * t) s4
    _ = (k : ℚ) * ((LeanBridges.Counting.factorial m : ℚ) * ((m : ℚ) + 1) / ((LeanBridges.Counting.factorial (m + 1 - k) : ℚ) * (LeanBridges.Counting.factorial k : ℚ))) := by
        have e_w : (LeanBridges.Counting.factorial (m + 1) : ℚ) = (LeanBridges.Counting.factorial m : ℚ) * ((m : ℚ) + 1) := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s9; push_cast at hyp ⊢; linear_combination hyp
        exact congrArg (fun t : ℚ => (k : ℚ) * (t / ((LeanBridges.Counting.factorial (m + 1 - k) : ℚ) * (LeanBridges.Counting.factorial k : ℚ)))) e_w
    _ = (k : ℚ) * ((LeanBridges.Counting.factorial m : ℚ) * ((m : ℚ) + 1) / ((LeanBridges.Counting.factorial (m + 1 - k) : ℚ) * ((LeanBridges.Counting.factorial (k - 1) : ℚ) * (k : ℚ)))) := by
        have e_w : (LeanBridges.Counting.factorial k : ℚ) = (LeanBridges.Counting.factorial (k - 1) : ℚ) * (k : ℚ) := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s11; push_cast at hyp ⊢; linear_combination hyp
        exact congrArg (fun t : ℚ => (k : ℚ) * ((LeanBridges.Counting.factorial m : ℚ) * ((m : ℚ) + 1) / ((LeanBridges.Counting.factorial (m + 1 - k) : ℚ) * t))) e_w
    _ = ((m : ℚ) + 1) * ((LeanBridges.Counting.factorial m : ℚ) / ((LeanBridges.Counting.factorial (m + 1 - k) : ℚ) * (LeanBridges.Counting.factorial (k - 1) : ℚ))) := by have hz1 : (LeanBridges.Counting.factorial (m + 1 - k) : ℚ) ≠ 0 := (by exact_mod_cast r77_1.ne'); have hz2 : (LeanBridges.Counting.factorial (k - 1) : ℚ) ≠ 0 := (by exact_mod_cast r77_2.ne'); have hz3 : (k : ℚ) ≠ 0 := (by exact_mod_cast (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hH2).1).ne'); field
    _ = ((m : ℚ) + 1) * (LeanBridges.Counting.choose m (k - 1) : ℚ) := congrArg (fun t : ℚ => ((m : ℚ) + 1) * t) s15.symm

end Parley.Proofs.Hammack.WeightedBinomialSum.WeightedTerm
