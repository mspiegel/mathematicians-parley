module

public import Counting
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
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
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/setmm/binomial-basics.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.BinomialBasics.ChooseComplement

theorem choose_complement (N : ℤ) (hH1 : 0 ≤ N) (K : ℤ) :
    (LeanBridges.Counting.choose N K : ℤ) = (LeanBridges.Counting.choose N (N - K) : ℤ) := by
  -- 1. axi:excluded-middle P := K ∈ {0, …, N}
  have s1 : K ∈ Finset.Icc (0 : ℤ) N ∨ ¬ K ∈ Finset.Icc (0 : ℤ) N := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := K ∈ Finset.Icc (0 : ℤ) N))
  -- 2. cases, from 1
  rcases s1 with hC1 | hC2
  · skip
    -- 2.1. mun:range-difference a := 0, n := N, from C1
    have s2_1 : 0 ≤ N - K := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := N) (k := K) hC1)
    -- 2.2. inequalities, from C1
    have s2_2a : 0 ≤ N - K := by linarith only [(Finset.mem_Icc.mp hC1).2]
    have s2_2b : N - K ≤ N := by linarith only [(Finset.mem_Icc.mp hC1).1]
    -- 2.3. def:range-between k := N − K, a := 0, b := N, from 2.2
    have s2_3 : N - K ∈ Finset.Icc (0 : ℤ) N := ((Parley.Items.Stdlib.Sums.def_range_between (k := N - K) (a := (0 : ℤ)) (b := N))).mpr ⟨s2_2a, s2_2b⟩
    -- 2.4. algebra
    have s2_4 : N - (N - K) = K := by ring1
    -- 2.5. substitute N − (N − K) = K (line 2.4)
    have s2_5 : (LeanBridges.Counting.factorial (N - (N - K)) : ℤ) = (LeanBridges.Counting.factorial K : ℤ) := congrArg (fun t : ℤ => (LeanBridges.Counting.factorial t : ℤ)) s2_4
    -- 2.6. mun:factorial-nat n := N − K, from 2.1
    have s2_6 : 0 < (LeanBridges.Counting.factorial (N - K) : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_factorial_nat (n := N - K) s2_1)
    -- 2.7. mun:factorial-nat n := K, from C1
    have s2_7 : 0 < (LeanBridges.Counting.factorial K : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_factorial_nat (n := K) (le_trans (by norm_num) (Finset.mem_Icc.mp hC1).1))
    -- 2.8. calculation
    have r297_1 : 0 < (LeanBridges.Counting.factorial (N - K) : ℤ) := by exact s2_6
    have r297_2 : 0 < (LeanBridges.Counting.factorial K : ℤ) := by exact s2_7
    have r297_3 : 0 ≤ N - (N - K) := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := N) (k := N - K) s2_3)
    qify
    calc (LeanBridges.Counting.choose N K : ℚ) = (LeanBridges.Counting.factorial N : ℚ) / ((LeanBridges.Counting.factorial (N - K) : ℚ) * (LeanBridges.Counting.factorial K : ℚ)) := by exact (Parley.Items.Stdlib.Counting.def_C_2 (n := N) hH1 (k := K)) hC1
      _ = (LeanBridges.Counting.factorial N : ℚ) / ((LeanBridges.Counting.factorial K : ℚ) * (LeanBridges.Counting.factorial (N - K) : ℚ)) := by have hz1 : (LeanBridges.Counting.factorial (N - K) : ℚ) ≠ 0 := (by exact_mod_cast r297_1.ne'); have hz2 : (LeanBridges.Counting.factorial K : ℚ) ≠ 0 := (by exact_mod_cast r297_2.ne'); field
      _ = (LeanBridges.Counting.factorial N : ℚ) / ((LeanBridges.Counting.factorial (N - (N - K)) : ℚ) * (LeanBridges.Counting.factorial (N - K) : ℚ)) := by
          have e_w : (LeanBridges.Counting.factorial K : ℚ) = (LeanBridges.Counting.factorial (N - (N - K)) : ℚ) := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s2_5.symm; push_cast at hyp ⊢; linear_combination hyp
          exact congrArg (fun t : ℚ => (LeanBridges.Counting.factorial N : ℚ) / (t * (LeanBridges.Counting.factorial (N - K) : ℚ))) e_w
      _ = (LeanBridges.Counting.choose N (N - K) : ℚ) := by exact ((Parley.Items.Stdlib.Counting.def_C_2 (n := N) hH1 (k := N - K)) s2_3).symm
  · skip
    -- 2.9. contradiction
    have s2_9 : ¬ N - K ∈ Finset.Icc (0 : ℤ) N := by
      intro hS
      -- 2.9.1. def:range-between k := N − K, a := 0, b := N, from S
      have s2_9_1a : 0 ≤ N - K := by exact (((Parley.Items.Stdlib.Sums.def_range_between (k := N - K) (a := (0 : ℤ)) (b := N))).mp hS).1
      have s2_9_1b : N - K ≤ N := by exact (((Parley.Items.Stdlib.Sums.def_range_between (k := N - K) (a := (0 : ℤ)) (b := N))).mp hS).2
      -- 2.9.2. inequalities
      have s2_9_2 : K ≥ 0 := by linarith only [s2_9_1b]
      -- 2.9.3. inequalities
      have s2_9_3 : K ≤ N := by linarith only [s2_9_1a]
      -- 2.9.4. def:range-between k := K, a := 0, b := N, from 2.9.2, 2.9.3
      have s2_9_4 : K ∈ Finset.Icc (0 : ℤ) N := ((Parley.Items.Stdlib.Sums.def_range_between (k := K) (a := (0 : ℤ)) (b := N))).mpr ⟨s2_9_2, s2_9_3⟩
      -- 2.9.5. restate C2
      have s2_9_5 : ¬ K ∈ Finset.Icc (0 : ℤ) N := by exact hC2
      exact s2_9_5 s2_9_4
    -- 2.10. calculation
    calc (LeanBridges.Counting.choose N K : ℤ) = 0 := by exact (Parley.Items.Stdlib.Counting.mun_binomial_outside (n := N) hH1 (k := K) hC2)
      _ = (LeanBridges.Counting.choose N (N - K) : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_binomial_outside (n := N) hH1 (k := N - K) s2_9).symm

end Parley.Proofs.Setmm.BinomialBasics.ChooseComplement
