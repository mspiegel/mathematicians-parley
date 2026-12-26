module

public import Counting
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Basic.SetLike.Basic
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
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/hammack/fibonacci-binomial-step.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.FibonacciBinomialStep.FibonacciBinomialStep

theorem fibonacci_binomial_step (m : ℤ) (hH1 : 0 ≤ m) :
    (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1 + 1), ((LeanBridges.Counting.choose (m + 1 + 1 - k) k : ℤ) : ℤ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1 - k) k : ℤ) : ℤ)) + (∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose (m - k) k : ℤ) : ℤ)) := by
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. mun:sum-last n := m + 1
  have s2 : (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1 + 1), ((LeanBridges.Counting.choose (m + 1 + 1 - k) k : ℤ) : ℤ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1 + 1 - k) k : ℤ) : ℤ)) + (LeanBridges.Counting.choose (m + 1 + 1 - (m + 1 + 1)) (m + 1 + 1) : ℤ) := by exact (Parley.Items.Stdlib.Sums.mun_sum_last (t := (fun k : ℤ => (LeanBridges.Counting.choose (m + 1 + 1 - k) k : ℤ))) (n := m + 1) (add_nonneg (hH1) (by norm_num)))
  -- 3. algebra
  have s3 : m + 1 + 1 - (m + 1 + 1) = 0 := by ring1
  -- 4. inequalities, from H1
  have s4 : 0 < m + 1 + 1 := by linarith only [hH1]
  -- 5. calculation
  have s5 : (LeanBridges.Counting.choose (m + 1 + 1 - (m + 1 + 1)) (m + 1 + 1) : ℤ) = 0 := by
    calc (LeanBridges.Counting.choose (m + 1 + 1 - (m + 1 + 1)) (m + 1 + 1) : ℤ) = (LeanBridges.Counting.choose (0 : ℤ) (m + 1 + 1) : ℤ) := by (have hyp := congrArg (fun t : ℤ => (LeanBridges.Counting.choose t (m + 1 + 1) : ℤ)) s3; push_cast at hyp ⊢; exact_mod_cast hyp)
      _ = 0 := by exact (Parley.Items.Stdlib.Counting.def_C_3 (n := (0 : ℤ)) (by norm_num) (k := m + 1 + 1)) s4
  -- 6. substitute C(((m + 1) + 1) − ((m + 1) + 1), (m + 1) + 1) = 0 (line 5) into line 2
  have s6 : (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1 + 1), ((LeanBridges.Counting.choose (m + 1 + 1 - k) k : ℤ) : ℤ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1 + 1 - k) k : ℤ) : ℤ)) := by (have hyp := Eq.subst (motive := (fun t : ℤ => (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1 + 1), ((LeanBridges.Counting.choose (m + 1 + 1 - k) k : ℤ) : ℤ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1 + 1 - k) k : ℤ) : ℤ)) + t)) s5 s2; push_cast [add_zero] at hyp ⊢; exact_mod_cast hyp)
  -- 7. proof
  have s7 : ∀ k : ℤ, k ∈ Finset.Icc 0 (m + 1) → (LeanBridges.Counting.choose (m + 1 + 1 - k) k : ℤ) = (LeanBridges.Counting.choose (m + 1 - k) k : ℤ) + (LeanBridges.Counting.choose (m + 1 - k) (k - 1) : ℤ) := by
    intro k hJ
    have hJ_bounds := Finset.mem_Icc.mp hJ
    -- 7.1. mun:range-difference a := 0, n := m + 1, from J
    have s7_1 : 0 ≤ m + 1 - k := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := m + 1) (k := k) hJ)
    -- 7.2. algebra
    have s7_2 : m + 1 - k + 1 = m + 1 + 1 - k := by ring1
    -- 7.3. calculation
    calc (LeanBridges.Counting.choose (m + 1 + 1 - k) k : ℤ) = (LeanBridges.Counting.choose (m + 1 - k + 1) k : ℤ) := congrArg (fun t : ℤ => (LeanBridges.Counting.choose t k : ℤ)) s7_2.symm
      _ = (LeanBridges.Counting.choose (m + 1 - k) k : ℤ) + (LeanBridges.Counting.choose (m + 1 - k) (k - 1) : ℤ) := by exact (Parley.Items.Stdlib.Counting.thm_pascal (n := m + 1 - k) s7_1 (k := k)).symm
  -- 8. mun:sum-first n := m + 1
  have s8 : (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1 - k) (k - 1) : ℤ) : ℤ)) = (LeanBridges.Counting.choose (m + 1) (0 - 1 : ℤ) : ℤ) + (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1 - k) (k - 1) : ℤ) : ℤ)) := by
    have hI : (∑ a ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1 - a) (a - 1) : ℤ) : ℤ)) = (LeanBridges.Counting.choose (m + 1 - 0) (0 - 1 : ℤ) : ℤ) + (∑ a ∈ Finset.Icc (0 + 1 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1 - a) (a - 1) : ℤ) : ℤ)) := by exact ((Parley.Items.Stdlib.Sums.mun_sum_first (t := (fun k : ℤ => (LeanBridges.Counting.choose (m + 1 - k) (k - 1) : ℤ))) (n := m + 1) (add_nonneg (hH1) (by norm_num))))
    simpa only [sub_zero, zero_add, Int.cast_zero, Int.cast_one] using hI
  -- 9. calculation
  have s9 : (LeanBridges.Counting.choose (m + 1) (0 - 1 : ℤ) : ℤ) = 0 := by
    calc (LeanBridges.Counting.choose (m + 1) (0 - 1 : ℤ) : ℤ) = (LeanBridges.Counting.choose (m + 1) (-1 : ℤ) : ℤ) := by norm_num
      _ = 0 := by exact (Parley.Items.Stdlib.Counting.def_C_1 (n := m + 1) (add_nonneg (hH1) (by norm_num)))
  -- 10. substitute C(m + 1, 0 − 1) = 0 (line 9) into line 8
  have s10 : (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1 - k) (k - 1) : ℤ) : ℤ)) = (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1 - k) (k - 1) : ℤ) : ℤ)) := by (have hyp := Eq.subst (motive := (fun t : ℤ => (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1 - k) (k - 1) : ℤ) : ℤ)) = t + (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1 - k) (k - 1) : ℤ) : ℤ)))) s9 s8; push_cast [zero_add] at hyp ⊢; exact_mod_cast hyp)
  -- 11. proof
  have s11 : ∀ k : ℤ, k ∈ Finset.Icc 1 (m + 1) → (LeanBridges.Counting.choose (m + 1 - k) (k - 1) : ℤ) = (LeanBridges.Counting.choose (m - (k - 1)) (k - 1) : ℤ) := by
    intro k hJ
    have hJ_bounds := Finset.mem_Icc.mp hJ
    -- 11.1. algebra
    have s11_1 : m + 1 - k = m - (k - 1) := by ring1
    -- 11.2. substitute (m + 1) − k = m − (k − 1) (line 11.1)
    exact congrArg (fun t : ℤ => (LeanBridges.Counting.choose t (k - 1) : ℤ)) s11_1
  -- 12. proof
  -- what this block shows, Lean's types give
  -- 13. calculation
  have s13 : (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1 - k) (k - 1) : ℤ) : ℤ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose (m - k) k : ℤ) : ℤ)) := by
    calc (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1 - k) (k - 1) : ℤ) : ℤ)) = (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1 - k) (k - 1) : ℤ) : ℤ)) := s10
      _ = (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m - (k - 1)) (k - 1) : ℤ) : ℤ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun k : ℤ => (LeanBridges.Counting.choose (m + 1 - k) (k - 1) : ℤ))) (u := (fun k : ℤ => (LeanBridges.Counting.choose (m - (k - 1)) (k - 1) : ℤ))) (a := (1 : ℤ)) (b := m + 1) s11)
      _ = (∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose (m - k) k : ℤ) : ℤ)) := by
          have hI : (∑ c ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose (m - c) c : ℤ) : ℤ)) = (∑ d ∈ Finset.Icc (0 + 1 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m - (d - 1)) (d - 1) : ℤ) : ℤ)) := by exact ((Parley.Items.Stdlib.Sums.mun_sum_shift (t := (fun k : ℤ => (LeanBridges.Counting.choose (m - k) k : ℤ))) (a := (0 : ℤ)) (b := m) (c := (1 : ℤ))))
          simpa only [zero_add, Int.cast_zero, Int.cast_one] using hI.symm
  -- 14. calculation
  calc (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1 + 1), ((LeanBridges.Counting.choose (m + 1 + 1 - k) k : ℤ) : ℤ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1 + 1 - k) k : ℤ) : ℤ)) := s6
    _ = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1 - k) k : ℤ) + (LeanBridges.Counting.choose (m + 1 - k) (k - 1) : ℤ) : ℤ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun k : ℤ => (LeanBridges.Counting.choose (m + 1 + 1 - k) k : ℤ))) (u := (fun k : ℤ => (LeanBridges.Counting.choose (m + 1 - k) k : ℤ) + (LeanBridges.Counting.choose (m + 1 - k) (k - 1) : ℤ))) (a := (0 : ℤ)) (b := m + 1) s7)
    _ = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1 - k) k : ℤ) : ℤ)) + (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1 - k) (k - 1) : ℤ) : ℤ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_add (t := (fun k : ℤ => (LeanBridges.Counting.choose (m + 1 - k) k : ℤ))) (u := (fun k : ℤ => (LeanBridges.Counting.choose (m + 1 - k) (k - 1) : ℤ))) (a := (0 : ℤ)) (b := m + 1))
    _ = (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1 - k) k : ℤ) : ℤ)) + (∑ k ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose (m - k) k : ℤ) : ℤ)) := congrArg (fun t : ℤ => (∑ k ∈ Finset.Icc (0 : ℤ) (m + 1), ((LeanBridges.Counting.choose (m + 1 - k) k : ℤ) : ℤ)) + t) s13

end Parley.Proofs.Hammack.FibonacciBinomialStep.FibonacciBinomialStep
