module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Sums

/-! Written from tests/elaborator/a-sum-lemma-over-another-bound-letter.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASumLemmaOverAnotherBoundLetter.ASumTermwiseOverAnotherLetter

theorem a_sum_termwise_over_another_letter (F : ℤ → ℤ) (hD1 : F 0 = (0 : ℤ) ∧ (∀ k : ℤ, 0 ≤ k → F (k + 1) = F k + 1)) (n : ℤ) (hH1 : 0 < n) :
    (∑ j ∈ Finset.Icc (1 : ℤ) n, (F j + F j : ℤ)) = (∑ j ∈ Finset.Icc (1 : ℤ) n, (2 * F j : ℤ)) := by
  -- 1. proof
  have s1 : ∀ i : ℤ, i ∈ Finset.Icc 1 n → F i + F i = 2 * F i := by
    intro i hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 1.1. algebra
    ring1
  -- 2. proof
  -- what this block shows, Lean's types give
  -- 3. proof
  -- what this block shows, Lean's types give
  -- 4. mun:sum-termwise a := 1, b := n, from 1, 2, 3
  exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := (fun j : ℤ => F j + F j)) (u := (fun j : ℤ => 2 * F j)) (a := (1 : ℤ)) (b := n) s1)

end Parley.Tests.Elaborator.ASumLemmaOverAnotherBoundLetter.ASumTermwiseOverAnotherLetter
