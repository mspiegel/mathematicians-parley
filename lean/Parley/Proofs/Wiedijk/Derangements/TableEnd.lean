module

public import Counting
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Defs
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
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/wiedijk/derangements.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Derangements.TableEnd

lemma table_end (n : ℤ) (hH1 : 0 ≤ n) (m : ℤ) (hH2 : 0 ≤ m) (hH3 : m = 0) (T : ℤ → ℤ → ℤ) (hD1 : ∀ b : ℤ, 0 ≤ b → (∀ m : ℤ, 0 ≤ m → T b m = (∑ j ∈ Finset.Icc (0 : ℤ) b, ((-1) ^ j.toNat * (LeanBridges.Counting.choose b j : ℤ) * (LeanBridges.Counting.factorial (m + (b - j)) : ℤ) : ℤ)))) :
    (T n m : ℚ) = (LeanBridges.Counting.factorial n : ℚ) * (∑ k ∈ Finset.Icc (0 : ℤ) n, ((-1) ^ k.toNat / (LeanBridges.Counting.factorial k : ℚ) : ℚ)) := by
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. membership
  -- 3. proof
  have s3 : ∀ j : ℤ, j ∈ Finset.Icc 0 n → (-1) ^ j.toNat * (LeanBridges.Counting.choose n j : ℚ) * (LeanBridges.Counting.factorial (m + (n - j)) : ℚ) = (LeanBridges.Counting.factorial n : ℚ) * ((-1) ^ j.toNat / (LeanBridges.Counting.factorial j : ℚ)) := by
    intro j hK2
    have hK2_bounds := Finset.mem_Icc.mp hK2
    -- 3.1. mun:range-difference a := 0, from K2
    have s3_1 : 0 ≤ n - j := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := n) (k := j) hK2)
    -- 3.2. def:C, from K2, 3.1
    have s3_2 : (LeanBridges.Counting.choose n j : ℚ) = (LeanBridges.Counting.factorial n : ℚ) / ((LeanBridges.Counting.factorial (n - j) : ℚ) * (LeanBridges.Counting.factorial j : ℚ)) := by exact (Parley.Items.Stdlib.Counting.def_C_2 (n := n) hH1 (k := j)) hK2
    -- 3.3. algebra, from H3
    have s3_3 : m + (n - j) = n - j := by linear_combination hH3
    -- 3.4. calculation
    have r2095_1 : 0 ≤ n - j := by exact s3_1
    calc (-1) ^ j.toNat * (LeanBridges.Counting.choose n j : ℚ) * (LeanBridges.Counting.factorial (m + (n - j)) : ℚ) = (-1) ^ j.toNat * (LeanBridges.Counting.choose n j : ℚ) * (LeanBridges.Counting.factorial (n - j) : ℚ) := congrArg (fun t : ℤ => (-1) ^ j.toNat * (LeanBridges.Counting.choose n j : ℚ) * (LeanBridges.Counting.factorial t : ℚ)) s3_3
      _ = (-1) ^ j.toNat * ((LeanBridges.Counting.factorial n : ℚ) / ((LeanBridges.Counting.factorial (n - j) : ℚ) * (LeanBridges.Counting.factorial j : ℚ))) * (LeanBridges.Counting.factorial (n - j) : ℚ) := congrArg (fun t : ℚ => (-1) ^ j.toNat * t * (LeanBridges.Counting.factorial (n - j) : ℚ)) s3_2
      _ = (LeanBridges.Counting.factorial n : ℚ) * ((-1) ^ j.toNat / (LeanBridges.Counting.factorial j : ℚ)) := by have hz1 : (LeanBridges.Counting.factorial (n - j) : ℚ) ≠ 0 := (by exact_mod_cast (LeanBridges.Counting.factorial_nat (n - j) (r2095_1)).ne'); have hz2 : (LeanBridges.Counting.factorial j : ℚ) ≠ 0 := (by exact_mod_cast (LeanBridges.Counting.factorial_nat (j) (le_trans (by norm_num) (Finset.mem_Icc.mp hK2).1)).ne'); field
  -- 4. mun:sum-termwise t := (j ∈ {0, …, n} ↦ (−1)ʲ·C(n, j)·(m + (n − j))!), u := (j ∈ {0, …, n} ↦ n!·((−1)ʲ/j!)), from 3
  have s4 : (∑ j ∈ Finset.Icc (0 : ℤ) n, ((-1) ^ j.toNat * (LeanBridges.Counting.choose n j : ℚ) * (LeanBridges.Counting.factorial (m + (n - j)) : ℚ) : ℚ)) = (∑ j ∈ Finset.Icc (0 : ℤ) n, ((LeanBridges.Counting.factorial n : ℚ) * ((-1) ^ j.toNat / (LeanBridges.Counting.factorial j : ℚ)) : ℚ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun j : ℤ => (-1) ^ j.toNat * (LeanBridges.Counting.choose n j : ℚ) * (LeanBridges.Counting.factorial (m + (n - j)) : ℚ))) (u := (fun j : ℤ => (LeanBridges.Counting.factorial n : ℚ) * ((-1) ^ j.toNat / (LeanBridges.Counting.factorial j : ℚ)))) (a := (0 : ℤ)) (b := n) s3)
  -- 5. calculation
  calc (T n m : ℚ) = (∑ j ∈ Finset.Icc (0 : ℤ) n, ((-1) ^ j.toNat * (LeanBridges.Counting.choose n j : ℚ) * (LeanBridges.Counting.factorial (m + (n - j)) : ℚ) : ℚ)) := by simp (disch := omega) only [hD1]; push_cast; norm_num
    _ = (∑ j ∈ Finset.Icc (0 : ℤ) n, ((LeanBridges.Counting.factorial n : ℚ) * ((-1) ^ j.toNat / (LeanBridges.Counting.factorial j : ℚ)) : ℚ)) := s4
    _ = (LeanBridges.Counting.factorial n : ℚ) * (∑ k ∈ Finset.Icc (0 : ℤ) n, ((-1) ^ k.toNat / (LeanBridges.Counting.factorial k : ℚ) : ℚ)) := by
        have hI : (LeanBridges.Counting.factorial n : ℚ) * (∑ c ∈ Finset.Icc (0 : ℤ) n, ((-1) ^ c.toNat / (LeanBridges.Counting.factorial c : ℚ) : ℚ)) = (∑ d ∈ Finset.Icc (0 : ℤ) n, ((LeanBridges.Counting.factorial n : ℚ) * ((-1) ^ d.toNat / (LeanBridges.Counting.factorial d : ℚ)) : ℚ)) := by exact ((Parley.Items.Stdlib.Sums.mun_sum_scaled (t := (fun k : ℤ => (-1) ^ k.toNat / (LeanBridges.Counting.factorial k : ℚ))) (a := (0 : ℤ)) (b := n) (c := (LeanBridges.Counting.factorial n : ℚ))))
        exact hI.symm

end Parley.Proofs.Wiedijk.Derangements.TableEnd
