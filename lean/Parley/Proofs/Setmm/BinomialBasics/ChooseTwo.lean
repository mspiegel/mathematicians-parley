module

public import Counting
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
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
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Setmm.FactorialByPredecessor.FactorialByPredecessor

/-! Written from proofs/setmm/binomial-basics.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.BinomialBasics.ChooseTwo

theorem choose_two (N : ℤ) (hH1 : 0 ≤ N) :
    (LeanBridges.Counting.choose N (2 : ℤ) : ℚ) = (N : ℚ) * ((N : ℚ) - 1) / 2 := by
  -- 1. axi:trichotomy x := N − 1
  have s1 : (N - 1 < 0 ∨ N - 1 = 0) ∨ 0 < N - 1 := by exact (Parley.Items.Stdlib.Numbers.axi_trichotomy (x := N - 1))
  -- 2. cases, from 1
  rcases s1 with (hC1 | hC2) | hC3
  · skip
    -- 2.1. mun:integer-step m := N − 1, n := 0, from C1
    have s2_1 : N - 1 + 1 ≤ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := N - 1) (n := (0 : ℤ)) hC1)
    -- 2.2. inequalities, from H1, 2.1
    have s2_2a : 0 ≤ N := by linarith only [hH1]
    have s2_2b : N ≤ 0 := by linarith only [s2_1]
    -- 2.3. def:range-between k := N, a := 0, b := 0, from 2.2
    have s2_3 : N ∈ Finset.Icc (0 : ℤ) (0 : ℤ) := ((Parley.Items.Stdlib.Sums.def_range_between (k := N) (a := (0 : ℤ)) (b := (0 : ℤ)))).mpr ⟨s2_2a, s2_2b⟩
    -- 2.4. inspection, from 2.3
    have s2_4 : N = 0 := by (have hyp := s2_3; simp only [Finset.mem_Icc, Set.mem_Icc] at hyp; omega)
    -- 2.5. inequalities, from C1
    have s2_5 : N < 2 := by linarith only [hC1]
    -- 2.6. calculation
    calc (LeanBridges.Counting.choose N (2 : ℤ) : ℚ) = 0 := by
          have hI : (LeanBridges.Counting.choose N (2 : ℤ) : ℚ) = 0 := by exact_mod_cast ((Parley.Items.Stdlib.Counting.def_C_3 (n := N) hH1 (k := (2 : ℤ))) s2_5)
          exact hI
      _ = (N : ℚ) * ((N : ℚ) - 1) / 2 := by
          have s2_4_w : (N : ℚ) = 0 := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s2_4; push_cast at hyp; linear_combination hyp
          linear_combination ((-(N : ℚ) + 1) / (((2 : ℚ)))) * s2_4_w
  · skip
    -- 2.7. arithmetic
    have s2_7 : (1 : ℤ) < 2 := by norm_num
    -- 2.8. substitute
    have s2_8 : N < 2 := by
      have c1 : 1 = N := by linear_combination (-1) * hC2
      have row1 : N < 2 := Eq.subst (motive := (fun t : ℤ => t < 2)) c1 s2_7
      exact row1
    -- 2.9. calculation
    calc (LeanBridges.Counting.choose N (2 : ℤ) : ℚ) = 0 := by
          have hI : (LeanBridges.Counting.choose N (2 : ℤ) : ℚ) = 0 := by exact_mod_cast ((Parley.Items.Stdlib.Counting.def_C_3 (n := N) hH1 (k := (2 : ℤ))) s2_8)
          exact hI
      _ = (N : ℚ) * ((N : ℚ) - 1) / 2 := by
          have hC2_w : (N : ℚ) - 1 = 0 := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) hC2; push_cast at hyp; linear_combination hyp
          linear_combination ((-(N : ℚ)) / (((2 : ℚ)))) * hC2_w
  · skip
    -- 2.10. mun:pos-int-nat m := N − 1, from C3
    have s2_10 : 0 < N - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_pos_int_nat (m := N - 1) hC3)
    -- 2.11. inequalities, from C3
    have s2_11 : 0 < N := by linarith only [hC3]
    -- 2.12. mun:pos-int-nat m := N, from 2.11
    have s2_12 : 0 < N := by exact (Parley.Items.Stdlib.Numbers.mun_pos_int_nat (m := N) s2_11)
    -- 2.13. mun:nat-minus-one n := N − 1, from 2.10
    have s2_13 : 0 ≤ N - 1 - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := N - 1) s2_10)
    -- 2.14. inequalities, from 2.10
    have s2_14a : (0 : ℤ) ≤ 2 := by linarith
    have s2_14b : 2 ≤ N := by linarith only [s2_10]
    -- 2.15. def:range-between k := 2, a := 0, b := N, from 2.14
    have s2_15 : (2 : ℤ) ∈ Finset.Icc (0 : ℤ) N := ((Parley.Items.Stdlib.Sums.def_range_between (k := (2 : ℤ)) (a := (0 : ℤ)) (b := N))).mpr ⟨by norm_num, s2_14b⟩
    -- 2.16. algebra
    have s2_16 : N - 2 = N - 1 - 1 := by ring1
    -- 2.17. substitute N − 2 = (N − 1) − 1 (line 2.16)
    have s2_17 : (LeanBridges.Counting.factorial (N - 2) : ℤ) = (LeanBridges.Counting.factorial (N - 1 - 1) : ℤ) := congrArg (fun t : ℤ => (LeanBridges.Counting.factorial t : ℤ)) s2_16
    -- 2.18. def:factorial n := 1
    have s2_18 : (LeanBridges.Counting.factorial (1 + 1 : ℤ) : ℤ) = (LeanBridges.Counting.factorial (1 : ℤ) : ℤ) * (1 + 1) := by exact (Parley.Items.Stdlib.Counting.def_factorial_3 (n := (1 : ℤ)) (by norm_num))
    -- 2.19. substitute 1 + 1 = 2 (arithmetic) into line 2.18
    have s2_19 : (LeanBridges.Counting.factorial (2 : ℤ) : ℤ) = (LeanBridges.Counting.factorial (1 : ℤ) : ℤ) * 2 := by
      have e_arith : (1 + 1 : ℤ) = 2 := by norm_num
      (have hyp := Eq.subst (motive := (fun t : ℤ => (LeanBridges.Counting.factorial t : ℤ) = (LeanBridges.Counting.factorial (1 : ℤ) : ℤ) * t)) e_arith s2_18; revert hyp; norm_num)
    -- 2.20. substitute
    have s2_20 : (LeanBridges.Counting.factorial (2 : ℤ) : ℤ) = 1 * 2 := by
      have c1 : (LeanBridges.Counting.factorial (1 : ℤ) : ℤ) = 1 := by exact Parley.Items.Stdlib.Counting.def_factorial_2
      have row1 : (LeanBridges.Counting.factorial (2 : ℤ) : ℤ) = 1 * 2 := Eq.subst (motive := (fun t : ℤ => (LeanBridges.Counting.factorial (2 : ℤ) : ℤ) = t * 2)) c1 s2_19
      exact row1
    -- 2.21. calculation
    have s2_21 : (LeanBridges.Counting.factorial (2 : ℤ) : ℤ) = 2 := by
      calc (LeanBridges.Counting.factorial (2 : ℤ) : ℤ) = 1 * 2 := s2_20
        _ = 2 := by norm_num
    -- 2.22. thm:factorial-by-predecessor, from 2.12
    have s2_22 : (LeanBridges.Counting.factorial N : ℤ) = (LeanBridges.Counting.factorial (N - 1) : ℤ) * N := by exact (Parley.Proofs.Setmm.FactorialByPredecessor.FactorialByPredecessor.factorial_by_predecessor (N := N) s2_12)
    -- 2.23. substitute
    have s2_23 : (LeanBridges.Counting.factorial N : ℤ) = (LeanBridges.Counting.factorial (N - 1 - 1) : ℤ) * (N - 1) * N := by
      have c1 : (LeanBridges.Counting.factorial (N - 1) : ℤ) = (LeanBridges.Counting.factorial (N - 1 - 1) : ℤ) * (N - 1) := by exact (Parley.Proofs.Setmm.FactorialByPredecessor.FactorialByPredecessor.factorial_by_predecessor (N := N - 1) s2_10)
      have row1 : (LeanBridges.Counting.factorial N : ℤ) = (LeanBridges.Counting.factorial (N - 1 - 1) : ℤ) * (N - 1) * N := Eq.subst (motive := (fun t : ℤ => (LeanBridges.Counting.factorial N : ℤ) = t * N)) c1 s2_22
      exact row1
    -- 2.24. mun:factorial-nat n := (N − 1) − 1, from 2.13
    have s2_24 : 0 < (LeanBridges.Counting.factorial (N - 1 - 1) : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_factorial_nat (n := N - 1 - 1) s2_13)
    -- 2.25. calculation
    have r248_1 : 0 < (LeanBridges.Counting.factorial (N - 1 - 1) : ℤ) := by exact s2_24
    have r248_2 : 0 ≤ N - 2 := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := N) (k := (2 : ℤ)) s2_15)
    calc (LeanBridges.Counting.choose N (2 : ℤ) : ℚ) = (LeanBridges.Counting.factorial N : ℚ) / ((LeanBridges.Counting.factorial (N - 2) : ℚ) * (LeanBridges.Counting.factorial (2 : ℤ) : ℚ)) := by exact (Parley.Items.Stdlib.Counting.def_C_2 (n := N) hH1 (k := (2 : ℤ))) s2_15
      _ = (LeanBridges.Counting.factorial N : ℚ) / ((LeanBridges.Counting.factorial (N - 1 - 1) : ℚ) * (LeanBridges.Counting.factorial (2 : ℤ) : ℚ)) := by
          have e_w : (LeanBridges.Counting.factorial (N - 2) : ℚ) = (LeanBridges.Counting.factorial (N - 1 - 1) : ℚ) := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s2_17; push_cast at hyp ⊢; linear_combination hyp
          exact congrArg (fun t : ℚ => (LeanBridges.Counting.factorial N : ℚ) / (t * (LeanBridges.Counting.factorial (2 : ℤ) : ℚ))) e_w
      _ = (LeanBridges.Counting.factorial N : ℚ) / ((LeanBridges.Counting.factorial (N - 1 - 1) : ℚ) * 2) := by
          have e_w : (LeanBridges.Counting.factorial (2 : ℤ) : ℚ) = 2 := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s2_21; push_cast at hyp ⊢; linear_combination hyp
          exact congrArg (fun t : ℚ => (LeanBridges.Counting.factorial N : ℚ) / ((LeanBridges.Counting.factorial (N - 1 - 1) : ℚ) * t)) e_w
      _ = (LeanBridges.Counting.factorial (N - 1 - 1) : ℚ) * ((N : ℚ) - 1) * (N : ℚ) / ((LeanBridges.Counting.factorial (N - 1 - 1) : ℚ) * 2) := by
          have e_w : (LeanBridges.Counting.factorial N : ℚ) = (LeanBridges.Counting.factorial (N - 1 - 1) : ℚ) * ((N : ℚ) - 1) * (N : ℚ) := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s2_23; push_cast at hyp ⊢; linear_combination hyp
          exact congrArg (fun t : ℚ => t / ((LeanBridges.Counting.factorial (N - 1 - 1) : ℚ) * 2)) e_w
      _ = (N : ℚ) * ((N : ℚ) - 1) / 2 := by have hz1 : (LeanBridges.Counting.factorial (N - 1 - 1) : ℚ) ≠ 0 := (by exact_mod_cast r248_1.ne'); field

end Parley.Proofs.Setmm.BinomialBasics.ChooseTwo
