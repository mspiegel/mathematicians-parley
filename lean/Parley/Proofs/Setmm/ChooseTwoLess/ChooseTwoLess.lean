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

/-! Written from proofs/setmm/choose-two-less.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.ChooseTwoLess.ChooseTwoLess

theorem choose_two_less (N : ℤ) (hH1 : 0 ≤ N) :
    (LeanBridges.Counting.choose (N + 1) (N - 1) : ℚ) = ((N : ℚ) + 1) * (N : ℚ) / 2 := by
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
    -- 2.5. algebra, from 2.4
    have s2_5 : N + 1 = 1 := by linear_combination s2_4
    -- 2.6. algebra, from 2.4
    have s2_6 : N - 1 = -1 := by linear_combination s2_4
    -- 2.7. calculation
    calc (LeanBridges.Counting.choose (N + 1) (N - 1) : ℚ) = (LeanBridges.Counting.choose (1 : ℤ) (N - 1) : ℚ) := by (have hyp := congrArg (fun t : ℤ => (LeanBridges.Counting.choose t (N - 1) : ℚ)) s2_5; push_cast at hyp ⊢; exact_mod_cast hyp)
      _ = (LeanBridges.Counting.choose (1 : ℤ) (-1 : ℤ) : ℚ) := by (have hyp := congrArg (fun t : ℤ => (LeanBridges.Counting.choose (1 : ℤ) t : ℚ)) s2_6; push_cast at hyp ⊢; exact_mod_cast hyp)
      _ = 0 := by exact_mod_cast (Parley.Items.Stdlib.Counting.def_C_1 (n := (1 : ℤ)) (by norm_num))
      _ = ((N : ℚ) + 1) * (N : ℚ) / 2 := by
          have s2_4_w : (N : ℚ) = 0 := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s2_4; push_cast at hyp; linear_combination hyp
          linear_combination ((-(N : ℚ) - 1) / (((2 : ℚ)))) * s2_4_w
  · skip
    -- 2.8. calculation
    calc (LeanBridges.Counting.choose (N + 1) (N - 1) : ℚ) = (LeanBridges.Counting.choose (N + 1) (0 : ℤ) : ℚ) := by (have hyp := congrArg (fun t : ℤ => (LeanBridges.Counting.choose (N + 1) t : ℚ)) hC2; push_cast at hyp ⊢; exact_mod_cast hyp)
      _ = 1 := by
          have hI : (LeanBridges.Counting.choose (N + 1) (0 : ℤ) : ℚ) = 1 := by exact_mod_cast ((Parley.Items.Stdlib.Counting.mun_binomial_zero_index (n := N + 1) (add_nonneg (hH1) (by norm_num))))
          exact hI
      _ = ((N : ℚ) + 1) * (N : ℚ) / 2 := by
          have hC2_w : (N : ℚ) - 1 = 0 := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) hC2; push_cast at hyp; linear_combination hyp
          linear_combination ((-(N : ℚ) - 2) / (((2 : ℚ)))) * hC2_w
  · skip
    -- 2.9. mun:pos-int-nat m := N − 1, from C3
    have s2_9 : 0 < N - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_pos_int_nat (m := N - 1) hC3)
    -- 2.10. inequalities, from C3
    have s2_10 : 0 < N := by linarith only [hC3]
    -- 2.11. mun:pos-int-nat m := N, from 2.10
    have s2_11 : 0 < N := by exact (Parley.Items.Stdlib.Numbers.mun_pos_int_nat (m := N) s2_10)
    -- 2.12. mun:factorial-nat n := N − 1, from 2.9
    have s2_12 : 0 < (LeanBridges.Counting.factorial (N - 1) : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_factorial_nat (n := N - 1) (le_of_lt s2_9))
    -- 2.13. inequalities, from 2.9
    have s2_13a : 0 ≤ N - 1 := by linarith only [s2_9]
    have s2_13b : N - 1 ≤ N + 1 := by linarith
    -- 2.14. def:range-between k := N − 1, a := 0, b := N + 1, from 2.13
    have s2_14 : N - 1 ∈ Finset.Icc (0 : ℤ) (N + 1) := ((Parley.Items.Stdlib.Sums.def_range_between (k := N - 1) (a := (0 : ℤ)) (b := N + 1))).mpr ⟨s2_13a, s2_13b⟩
    -- 2.15. algebra
    have s2_15 : N + 1 - (N - 1) = 2 := by ring1
    -- 2.16. def:factorial n := 1
    have s2_16 : (LeanBridges.Counting.factorial (1 + 1 : ℤ) : ℤ) = (LeanBridges.Counting.factorial (1 : ℤ) : ℤ) * (1 + 1) := by exact (Parley.Items.Stdlib.Counting.def_factorial_3 (n := (1 : ℤ)) (by norm_num))
    -- 2.17. substitute 1 + 1 = 2 (arithmetic) into line 2.16
    have s2_17 : (LeanBridges.Counting.factorial (2 : ℤ) : ℤ) = (LeanBridges.Counting.factorial (1 : ℤ) : ℤ) * 2 := by
      have e_arith : (1 + 1 : ℤ) = 2 := by norm_num
      (have hyp := Eq.subst (motive := (fun t : ℤ => (LeanBridges.Counting.factorial t : ℤ) = (LeanBridges.Counting.factorial (1 : ℤ) : ℤ) * t)) e_arith s2_16; revert hyp; norm_num)
    -- 2.18. substitute
    have s2_18 : (LeanBridges.Counting.factorial (2 : ℤ) : ℤ) = 1 * 2 := by
      have c1 : (LeanBridges.Counting.factorial (1 : ℤ) : ℤ) = 1 := by exact Parley.Items.Stdlib.Counting.def_factorial_2
      have row1 : (LeanBridges.Counting.factorial (2 : ℤ) : ℤ) = 1 * 2 := Eq.subst (motive := (fun t : ℤ => (LeanBridges.Counting.factorial (2 : ℤ) : ℤ) = t * 2)) c1 s2_17
      exact row1
    -- 2.19. calculation
    have s2_19 : (LeanBridges.Counting.factorial (N + 1 - (N - 1)) : ℤ) = 2 := by
      calc (LeanBridges.Counting.factorial (N + 1 - (N - 1)) : ℤ) = (LeanBridges.Counting.factorial (2 : ℤ) : ℤ) := by (have hyp := congrArg (fun t : ℤ => (LeanBridges.Counting.factorial t : ℤ)) s2_15; push_cast at hyp ⊢; exact_mod_cast hyp)
        _ = 1 * 2 := s2_18
        _ = 2 := by norm_num
    -- 2.20. thm:factorial-by-predecessor, from 2.11
    have s2_20 : (LeanBridges.Counting.factorial N : ℤ) = (LeanBridges.Counting.factorial (N - 1) : ℤ) * N := by exact (Parley.Proofs.Setmm.FactorialByPredecessor.FactorialByPredecessor.factorial_by_predecessor (N := N) s2_11)
    -- 2.21. calculation
    have s2_21 : (LeanBridges.Counting.factorial (N + 1) : ℤ) = (LeanBridges.Counting.factorial (N - 1) : ℤ) * N * (N + 1) := by
      calc (LeanBridges.Counting.factorial (N + 1) : ℤ) = (LeanBridges.Counting.factorial N : ℤ) * (N + 1) := by exact (Parley.Items.Stdlib.Counting.def_factorial_3 (n := N) hH1)
        _ = (LeanBridges.Counting.factorial (N - 1) : ℤ) * N * (N + 1) := congrArg (fun t : ℤ => t * (N + 1)) s2_20
    -- 2.22. calculation
    have r112_1 : 0 < (LeanBridges.Counting.factorial (N - 1) : ℤ) := by exact s2_12
    have r112_2 : 0 ≤ N + 1 - (N - 1) := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := N + 1) (k := N - 1) s2_14)
    calc (LeanBridges.Counting.choose (N + 1) (N - 1) : ℚ) = (LeanBridges.Counting.factorial (N + 1) : ℚ) / ((LeanBridges.Counting.factorial (N + 1 - (N - 1)) : ℚ) * (LeanBridges.Counting.factorial (N - 1) : ℚ)) := by exact (Parley.Items.Stdlib.Counting.def_C_2 (n := N + 1) (add_nonneg (hH1) (by norm_num)) (k := N - 1)) s2_14
      _ = (LeanBridges.Counting.factorial (N + 1) : ℚ) / (2 * (LeanBridges.Counting.factorial (N - 1) : ℚ)) := by
          have e_w : (LeanBridges.Counting.factorial (N + 1 - (N - 1)) : ℚ) = 2 := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s2_19; push_cast at hyp ⊢; linear_combination hyp
          exact congrArg (fun t : ℚ => (LeanBridges.Counting.factorial (N + 1) : ℚ) / (t * (LeanBridges.Counting.factorial (N - 1) : ℚ))) e_w
      _ = (LeanBridges.Counting.factorial (N - 1) : ℚ) * (N : ℚ) * ((N : ℚ) + 1) / (2 * (LeanBridges.Counting.factorial (N - 1) : ℚ)) := by
          have e_w : (LeanBridges.Counting.factorial (N + 1) : ℚ) = (LeanBridges.Counting.factorial (N - 1) : ℚ) * (N : ℚ) * ((N : ℚ) + 1) := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s2_21; push_cast at hyp ⊢; linear_combination hyp
          exact congrArg (fun t : ℚ => t / (2 * (LeanBridges.Counting.factorial (N - 1) : ℚ))) e_w
      _ = ((N : ℚ) + 1) * (N : ℚ) / 2 := by have hz1 : (LeanBridges.Counting.factorial (N - 1) : ℚ) ≠ 0 := (by exact_mod_cast r112_1.ne'); field

end Parley.Proofs.Setmm.ChooseTwoLess.ChooseTwoLess
