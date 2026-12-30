module

public import Counting
public import Functions
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Cast.Basic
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
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Hammack.FibonacciBinomialStep.FibonacciBinomialStep
public import Parley.Proofs.Hammack.FibonacciNumbers.FibonacciNatural

/-! Written from proofs/hammack/binomial-diagonal-sum-is-fibonacci.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.BinomialDiagonalSumIsFibonacci.BinomialDiagonalSumIsFibonacci

theorem binomial_diagonal_sum_is_fibonacci (n : ℤ) (hH1 : 0 ≤ n) (F : ℤ → ℤ) (G : ℤ → ℤ) (hD1 : F 0 = (0 : ℤ) ∧ G 0 = (1 : ℤ) ∧ (∀ k : ℤ, 0 ≤ k → F (k + 1) = G k) ∧ (∀ k : ℤ, 0 ≤ k → G (k + 1) = F k + G k)) :
    (∑ k ∈ Finset.Icc (0 : ℤ) n, ((LeanBridges.Counting.choose (n - k) k : ℤ) : ℤ)) = F (n + 1) := by
  set! S : ℤ → ℤ := fun m : ℤ => ∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose (m - k) k : ℤ) : ℤ) with hD2
  -- 1. thm:fibonacci-natural
  have s1 : ∀ i : ℤ, 0 ≤ i → 0 ≤ F i ∧ 0 ≤ G i := by exact (Parley.Proofs.Hammack.FibonacciNumbers.FibonacciNatural.fibonacci_natural (F := F) (G := G) hD1)
  -- 2. induction on j starting at 0
  have s2 : ∀ j : ℤ, 0 ≤ j → S j = G j ∧ S (j + 1) = G (j + 1) := by
    intro j h_j
    replace h_j : 0 ≤ j := by omega
    induction j, h_j using LeanBridges.Functions.le_induction with
    | base =>
      -- 2.1. D1
      have s2_1 : G 0 = 1 := by have hyp := hD1.2.1; ring_nf at hyp ⊢; linarith
      -- 2.2. calculation
      have s2_2 : S 0 = G 0 := by
        calc S 0 = (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((LeanBridges.Counting.choose (0 - k) k : ℤ) : ℤ)) := by simp (disch := omega) only [hD2]
          _ = (LeanBridges.Counting.choose (0 : ℤ) (0 : ℤ) : ℤ) := by
              have hI : (∑ b ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((LeanBridges.Counting.choose (0 - b) b : ℤ) : ℤ)) = (LeanBridges.Counting.choose (0 - 0 : ℤ) (0 : ℤ) : ℤ) := by exact ((Parley.Items.Stdlib.Sums.mun_sum_single (t := (fun k : ℤ => (LeanBridges.Counting.choose (0 - k) k : ℤ))) (a := (0 : ℤ))))
              simpa only [sub_zero, Int.cast_zero] using hI
          _ = 1 := by exact (Parley.Items.Stdlib.Counting.mun_binomial_zero_index (n := (0 : ℤ)) (by norm_num))
          _ = G 0 := s2_1.symm
      -- 2.3. proof
      -- what this block shows, Lean's types give
      -- 2.4. mun:sum-single a := 0, from 2.3
      have s2_4 : (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((LeanBridges.Counting.choose (1 - k) k : ℤ) : ℤ)) = (LeanBridges.Counting.choose (1 : ℤ) (0 : ℤ) : ℤ) := by
        have hI : (∑ b ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((LeanBridges.Counting.choose (1 - b) b : ℤ) : ℤ)) = (LeanBridges.Counting.choose (1 - 0 : ℤ) (0 : ℤ) : ℤ) := by exact ((Parley.Items.Stdlib.Sums.mun_sum_single (t := (fun k : ℤ => (LeanBridges.Counting.choose (1 - k) k : ℤ))) (a := (0 : ℤ))))
        simpa only [sub_zero, Int.cast_zero, Int.cast_one] using hI
      -- 2.5. mun:binomial-zero-index n := 1
      have s2_5 : (LeanBridges.Counting.choose (1 : ℤ) (0 : ℤ) : ℤ) = 1 := by exact (Parley.Items.Stdlib.Counting.mun_binomial_zero_index (n := (1 : ℤ)) (by norm_num))
      -- 2.6. arithmetic
      have s2_6 : (1 - 1 : ℤ) = 0 := by norm_num
      -- 2.7. calculation
      have s2_7 : (LeanBridges.Counting.choose (1 - 1 : ℤ) (1 : ℤ) : ℤ) = 0 := by
        calc (LeanBridges.Counting.choose (1 - 1 : ℤ) (1 : ℤ) : ℤ) = (LeanBridges.Counting.choose (0 : ℤ) (1 : ℤ) : ℤ) := by (have hyp := congrArg (fun t : ℤ => (LeanBridges.Counting.choose t (1 : ℤ) : ℤ)) s2_6; revert hyp; norm_num)
          _ = 0 := by exact (Parley.Items.Stdlib.Counting.def_C_3 (n := (0 : ℤ)) (by norm_num) (k := (1 : ℤ))) (by norm_num)
      -- 2.8. calculation
      have s2_8 : (∑ k ∈ Finset.Icc (0 : ℤ) (1 : ℤ), ((LeanBridges.Counting.choose (1 - k) k : ℤ) : ℤ)) = 1 := by
        calc (∑ k ∈ Finset.Icc (0 : ℤ) (1 : ℤ), ((LeanBridges.Counting.choose (1 - k) k : ℤ) : ℤ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((LeanBridges.Counting.choose (1 - k) k : ℤ) : ℤ)) + (LeanBridges.Counting.choose (1 - 1 : ℤ) (1 : ℤ) : ℤ) := by
              have hI : (∑ a ∈ Finset.Icc (0 : ℤ) (0 + 1 : ℤ), ((LeanBridges.Counting.choose (1 - a) a : ℤ) : ℤ)) = (∑ a ∈ Finset.Icc (0 : ℤ) (0 : ℤ), ((LeanBridges.Counting.choose (1 - a) a : ℤ) : ℤ)) + (LeanBridges.Counting.choose (1 - (0 + 1) : ℤ) (0 + 1 : ℤ) : ℤ) := by exact ((Parley.Items.Stdlib.Sums.mun_sum_last (t := (fun k : ℤ => (LeanBridges.Counting.choose (1 - k) k : ℤ))) (n := (0 : ℤ)) (by norm_num)))
              simpa only [zero_add, Int.cast_zero, Int.cast_one] using hI
          _ = (LeanBridges.Counting.choose (1 : ℤ) (0 : ℤ) : ℤ) + (LeanBridges.Counting.choose (1 - 1 : ℤ) (1 : ℤ) : ℤ) := congrArg (fun t : ℤ => t + (LeanBridges.Counting.choose (1 - 1 : ℤ) (1 : ℤ) : ℤ)) s2_4
          _ = 1 + (LeanBridges.Counting.choose (1 - 1 : ℤ) (1 : ℤ) : ℤ) := congrArg (fun t : ℤ => t + (LeanBridges.Counting.choose (1 - 1 : ℤ) (1 : ℤ) : ℤ)) s2_5
          _ = 1 := by (have hyp := congrArg (fun t : ℤ => 1 + t) s2_7; revert hyp; norm_num)
      -- 2.9. D1
      have s2_9 : G (0 + 1) = F 0 + G 0 := by have hyp := hD1.2.2.2 (0 : ℤ) (by norm_num); ring_nf at hyp ⊢; linarith
      -- 2.10. D1
      have s2_10 : F 0 = 0 := by have hyp := hD1.1; ring_nf at hyp ⊢; linarith
      -- 2.11. calculation
      have s2_11 : S 1 = G 1 := by
        calc S 1 = (∑ k ∈ Finset.Icc (0 : ℤ) (1 : ℤ), ((LeanBridges.Counting.choose (1 - k) k : ℤ) : ℤ)) := by simp (disch := omega) only [hD2]
          _ = 1 := s2_8
          _ = 0 + 1 := by norm_num
          _ = 0 + G 0 := congrArg (fun t : ℤ => 0 + t) s2_1.symm
          _ = F 0 + G 0 := congrArg (fun t : ℤ => t + G 0) s2_10.symm
          _ = G 1 := by simpa only [zero_add] using s2_9.symm
      -- 2.12. join 2.2, 2.11
      have s2_12a : S 0 = G 0 := s2_2
      have s2_12b : S 1 = G 1 := s2_11
      exact ⟨s2_12a, by simpa only [zero_add] using s2_12b⟩
    | succ j hK hIH =>
      -- 2.13. calculation
      have s2_13 : S (j + 1) = G (j + 1) := hIH.2
      -- 2.14. calculation
      have s2_14 : S (j + 1 + 1) = S (j + 1) + S j := by
        calc S (j + 1 + 1) = (∑ k ∈ Finset.Icc (0 : ℤ) (j + 1 + 1), ((LeanBridges.Counting.choose (j + 1 + 1 - k) k : ℤ) : ℤ)) := by simp (disch := omega) only [hD2]
          _ = (∑ k ∈ Finset.Icc (0 : ℤ) (j + 1), ((LeanBridges.Counting.choose (j + 1 - k) k : ℤ) : ℤ)) + (∑ k ∈ Finset.Icc (0 : ℤ) j, ((LeanBridges.Counting.choose (j - k) k : ℤ) : ℤ)) := by exact (Parley.Proofs.Hammack.FibonacciBinomialStep.FibonacciBinomialStep.fibonacci_binomial_step (m := j) hK)
          _ = S (j + 1) + (∑ k ∈ Finset.Icc (0 : ℤ) j, ((LeanBridges.Counting.choose (j - k) k : ℤ) : ℤ)) := by simp (disch := omega) only [hD2]
          _ = S (j + 1) + S j := by simp (disch := omega) only [hD2]
      -- 2.15. instantiate i := j + 1 in line 1
      have s2_15 : 0 ≤ F (j + 1) ∧ 0 ≤ G (j + 1) := by exact (s1 (j + 1) (add_nonneg (hK) (by norm_num)))
      -- 2.16. instantiate i := j in line 1
      have s2_16 : 0 ≤ F j ∧ 0 ≤ G j := by exact (s1 j hK)
      -- 2.17. D1
      have s2_17 : G (j + 1 + 1) = F (j + 1) + G (j + 1) := by have hyp := hD1.2.2.2 (j + 1) (add_nonneg (hK) (by norm_num)); ring_nf at hyp ⊢; linarith
      -- 2.18. D1
      have s2_18 : F (j + 1) = G j := by have hyp := hD1.2.2.1 j hK; ring_nf at hyp ⊢; linarith
      -- 2.19. calculation
      have r126_1 : 0 ≤ G (j + 1) := by exact s2_15.2
      have r126_2 : 0 ≤ G j := by exact s2_16.2
      have s2_19 : S (j + 1 + 1) = G (j + 1 + 1) := by
        calc S (j + 1 + 1) = S (j + 1) + S j := s2_14
          _ = G (j + 1) + S j := congrArg (fun t : ℤ => t + S j) hIH.2
          _ = G (j + 1) + G j := congrArg (fun t : ℤ => G (j + 1) + t) hIH.1
          _ = G j + G (j + 1) := by ring1
          _ = F (j + 1) + G (j + 1) := congrArg (fun t : ℤ => t + G (j + 1)) s2_18.symm
          _ = G (j + 1 + 1) := s2_17.symm
      -- 2.20. join 2.13, 2.19
      have s2_20a : S (j + 1) = G (j + 1) := s2_13
      have s2_20b : S (j + 1 + 1) = G (j + 1 + 1) := s2_19
      exact ⟨s2_20a, s2_20b⟩
  -- 3. instantiate j := n in line 2
  have s3 : S n = G n ∧ S (n + 1) = G (n + 1) := by exact (s2 n hH1)
  -- 4. calculation
  have s4 : S n = G n := s3.1
  -- 5. D1
  have s5 : F (n + 1) = G n := by have hyp := hD1.2.2.1 n hH1; ring_nf at hyp ⊢; linarith
  -- 6. calculation
  calc (∑ k ∈ Finset.Icc (0 : ℤ) n, ((LeanBridges.Counting.choose (n - k) k : ℤ) : ℤ)) = S n := by simp (disch := omega) only [hD2]
    _ = G n := s4
    _ = F (n + 1) := s5.symm

end Parley.Proofs.Hammack.BinomialDiagonalSumIsFibonacci.BinomialDiagonalSumIsFibonacci
