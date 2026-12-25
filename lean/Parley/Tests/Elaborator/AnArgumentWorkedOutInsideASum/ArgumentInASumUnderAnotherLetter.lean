module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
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
public import Mathlib.Tactic.Ring.RingNF

/-! Written from tests/elaborator/an-argument-worked-out-inside-a-sum.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnArgumentWorkedOutInsideASum.ArgumentInASumUnderAnotherLetter

theorem argument_in_a_sum_under_another_letter (n : ℤ) (hH1 : 0 < n) (u : ℤ → ℝ) :
    (∑ k ∈ Finset.Icc (1 : ℤ) n, (u k : ℝ)) = (∑ k ∈ Finset.Icc (1 : ℤ) n, (u (k + 1 - 1) : ℝ)) := by
  -- 1. algebra, from H3
  ring_nf

end Parley.Tests.Elaborator.AnArgumentWorkedOutInsideASum.ArgumentInASumUnderAnotherLetter
