module

public import Functions
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/wiedijk/basel.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Basel.SumInPairs

lemma sum_in_pairs (f : ℤ → ℂ) (m : ℤ) (hH2 : 0 ≤ m) :
    (∑ k ∈ Finset.Icc (0 : ℤ) (2 * m + 1), (f k : ℂ)) = (∑ j ∈ Finset.Icc (0 : ℤ) m, (f (2 * j) + f (2 * j + 1) : ℂ)) := by
  -- 1. induction on M starting at 0
  have s1 : ∀ M : ℤ, 0 ≤ M → (∑ k ∈ Finset.Icc (0 : ℤ) (2 * M + 1), (f k : ℂ)) = (∑ j ∈ Finset.Icc (0 : ℤ) M, (f (2 * j) + f (2 * j + 1) : ℂ)) := by
    intro M h_M
    replace h_M : 0 ≤ M := by omega
    induction M, h_M using LeanBridges.Functions.le_induction with
    | base =>
      -- 1.1. arithmetic
      have s1_1 : (2 * 0 + 1 : ℤ) = 0 + 1 := by norm_num
      -- 1.2. mun:sum-single-complex a := 0, from H1
      have s1_2 : (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (f k : ℂ)) = f 0 := by exact (Parley.Items.Stdlib.Sums.mun_sum_single_complex (t := f) (a := (0 : ℤ)))
      -- 1.3. mun:sum-single-complex a := 0
      have s1_3 : (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (f (2 * j) + f (2 * j + 1) : ℂ)) = f (2 * 0) + f (2 * 0 + 1) := by exact (Parley.Items.Stdlib.Sums.mun_sum_single_complex (t := (fun j : ℤ => f (2 * j) + f (2 * j + 1))) (a := (0 : ℤ)))
      -- 1.4. calculation
      calc (∑ k ∈ Finset.Icc (0 : ℤ) (2 * 0 + 1 : ℤ), (f k : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (0 + 1 : ℤ), (f k : ℂ)) := by (have h := congrArg (fun t : ℤ => ∑ k ∈ Finset.Icc (0 : ℤ) t, (f k : ℂ)) s1_1; push_cast at h ⊢; exact_mod_cast h)
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (f k : ℂ)) + f (0 + 1) := by exact (Parley.Items.Stdlib.Sums.mun_sum_extended_complex (t := f) (a := (0 : ℤ)) (n := (0 : ℤ)) (by norm_num))
        _ = f 0 + f (0 + 1) := congrArg (fun t : ℂ => t + f (0 + 1)) s1_2
        _ = f (2 * 0) + f (2 * 0 + 1) := by norm_num
        _ = (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (f (2 * j) + f (2 * j + 1) : ℂ)) := s1_3.symm
    | succ M hK1 hIH =>
      -- 1.5. algebra
      have s1_5 : 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 := by ring1
      -- 1.6. mun:product-nonneg x := 2, y := M, from K1
      have s1_6 : 2 * M ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := (2 : ℤ)) (y := M) (by norm_num) hK1)
      -- 1.7. inequalities, from 1.6
      have s1_7 : 2 * M + 1 ≥ 0 := by linarith only [s1_6]
      -- 1.8. inequalities, from 1.6
      have s1_8 : 2 * M + 1 + 1 ≥ 0 := by linarith only [s1_6]
      -- 1.9. mun:sum-extended-complex a := 0, n := M
      have r458_1 : M ≥ 0 := by exact hK1
      have s1_9 : (∑ j ∈ Finset.Icc (0 : ℤ) (M + 1), (f (2 * j) + f (2 * j + 1) : ℂ)) = (∑ j ∈ Finset.Icc (0 : ℤ) M, (f (2 * j) + f (2 * j + 1) : ℂ)) + (f (2 * (M + 1)) + f (2 * (M + 1) + 1)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_extended_complex (t := (fun j : ℤ => f (2 * j) + f (2 * j + 1))) (a := (0 : ℤ)) (n := M) r458_1)
      -- 1.10. mun:sum-extended-complex a := 0, n := 2M + 1
      have r462_1 : 2 * M + 1 ≥ 0 := by exact s1_7
      have s1_10 : (∑ k ∈ Finset.Icc (0 : ℤ) (2 * M + 1 + 1), (f k : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (2 * M + 1), (f k : ℂ)) + f (2 * M + 1 + 1) := by exact (Parley.Items.Stdlib.Sums.mun_sum_extended_complex (t := f) (a := (0 : ℤ)) (n := 2 * M + 1) r462_1)
      -- 1.11. mun:sum-extended-complex a := 0, n := (2M + 1) + 1
      have r466_1 : 2 * M + 1 + 1 ≥ 0 := by exact s1_8
      have s1_11 : (∑ k ∈ Finset.Icc (0 : ℤ) (2 * M + 1 + 1 + 1), (f k : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (2 * M + 1 + 1), (f k : ℂ)) + f (2 * M + 1 + 1 + 1) := by exact (Parley.Items.Stdlib.Sums.mun_sum_extended_complex (t := f) (a := (0 : ℤ)) (n := 2 * M + 1 + 1) r466_1)
      -- 1.12. calculation
      calc (∑ k ∈ Finset.Icc (0 : ℤ) (2 * (M + 1) + 1), (f k : ℂ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (2 * M + 1 + 1 + 1), (f k : ℂ)) := congrArg (fun t : ℤ => ∑ k ∈ Finset.Icc (0 : ℤ) t, (f k : ℂ)) s1_5
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) (2 * M + 1 + 1), (f k : ℂ)) + f (2 * M + 1 + 1 + 1) := s1_11
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) (2 * M + 1), (f k : ℂ)) + f (2 * M + 1 + 1) + f (2 * M + 1 + 1 + 1) := congrArg (fun t : ℂ => t + f (2 * M + 1 + 1 + 1)) s1_10
        _ = (∑ k ∈ Finset.Icc (0 : ℤ) (2 * M + 1), (f k : ℂ)) + (f (2 * (M + 1)) + f (2 * (M + 1) + 1)) := by rw [show f (2 * M + 1 + 1) = f (2 * (M + 1)) by ring_nf, show f (2 * M + 1 + 1 + 1) = f (2 * (M + 1) + 1) by ring_nf]; ring1
        _ = (∑ j ∈ Finset.Icc (0 : ℤ) M, (f (2 * j) + f (2 * j + 1) : ℂ)) + (f (2 * (M + 1)) + f (2 * (M + 1) + 1)) := congrArg (fun t : ℂ => t + (f (2 * (M + 1)) + f (2 * (M + 1) + 1))) hIH
        _ = (∑ j ∈ Finset.Icc (0 : ℤ) (M + 1), (f (2 * j) + f (2 * j + 1) : ℂ)) := s1_9.symm
  -- 2. instantiate M := m in line 1
  exact (s1 m hH2)

end Parley.Proofs.Wiedijk.Basel.SumInPairs
