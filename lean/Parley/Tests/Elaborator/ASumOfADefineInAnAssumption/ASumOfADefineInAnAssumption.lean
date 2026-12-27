module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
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
public import Parley.Items.Stdlib.Sums

/-! Written from tests/elaborator/a-sum-of-a-define-in-an-assumption.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASumOfADefineInAnAssumption.ASumOfADefineInAnAssumption

theorem a_sum_of_a_define_in_an_assumption (hH1 : ∀ k : ℤ, 0 < k → (k : ℚ) * ((k : ℚ) + 1) / 2 > 0) (hH2 : ∀ k : ℤ, 0 < k → 1 / ((k : ℚ) * ((k : ℚ) + 1) / 2) = 2 / (k : ℚ) - 2 / ((k : ℚ) + 1)) :
    (∀ n : ℤ, 0 < n → (∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / ((k : ℚ) * ((k : ℚ) + 1) / 2) : ℚ)) = 2 - 2 / ((n : ℚ) + 1)) := by
  -- 1. proof
  intro n hK1
  -- 1.1. calculation
  have r21_1 : n + 1 ≥ 1 := by linarith only [hK1]
  calc (∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / ((k : ℚ) * ((k : ℚ) + 1) / 2) : ℚ)) = (∑ k ∈ Finset.Icc (1 : ℤ) n, (2 / (k : ℚ) - 2 / ((k : ℚ) + 1) : ℚ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun k : ℤ => 1 / ((k : ℚ) * ((k : ℚ) + 1) / 2))) (u := (fun k : ℤ => 2 / (k : ℚ) - 2 / ((k : ℚ) + 1))) (a := (1 : ℤ)) (b := n) (fun k h_k => hH2 k (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp h_k).1)))
    _ = 2 - 2 / ((n : ℚ) + 1) := by
        have hI : (∑ c ∈ Finset.Icc (1 : ℤ) n, (2 / (c : ℚ) - 2 / ((c : ℚ) + 1) : ℚ)) = 2 / 1 - 2 / ((n : ℚ) + 1) := by (have hyp := ((Parley.Items.Stdlib.Sums.thm_sum_telescopes (t := (fun k : ℤ => 2 / (k : ℚ))) (a := (1 : ℤ)) (b := n) r21_1)); push_cast at hyp ⊢; exact hyp)
        simpa only [div_one, Int.cast_one] using hI

end Parley.Tests.Elaborator.ASumOfADefineInAnAssumption.ASumOfADefineInAnAssumption
