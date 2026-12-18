module

public import Counting
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic

/-! Written from tests/elaborator/a-range-member-is-cited.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ARangeMemberIsCited.ARangeMemberIsCited

theorem a_range_member_is_cited (N : ℤ) (hH1 : 0 ≤ N) (k : ℤ) (hH2 : k ∈ Finset.Icc (0 : ℤ) N) :
    (LeanBridges.Counting.choose N k : ℤ) * 1 = (LeanBridges.Counting.choose N k : ℤ) := by
  -- 1. algebra
  refine (show (LeanBridges.Counting.choose N k : ℤ) * 1 = (LeanBridges.Counting.choose N k : ℤ) ↔ (LeanBridges.Counting.choose N k : ℤ) = (LeanBridges.Counting.choose N k : ℤ) by simp only [mul_one]).mpr ?_
  ring1

end Parley.Tests.Elaborator.ARangeMemberIsCited.ARangeMemberIsCited
