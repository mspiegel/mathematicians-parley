module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Parley.Tests.Elaborator.AnAssumeCitingADefineAtItsMember.OneMorePositive

/-! Written from tests/elaborator/an-assume-citing-a-define-at-its-member.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnAssumeCitingADefineAtItsMember.AnAssumeCitingADefineAtItsMember

theorem an_assume_citing_a_define_at_its_member (x : ℝ) (hH2 : ∀ k : ℤ, 0 < k → x / ((k : ℝ) + 1) = x / ((k : ℝ) + 1)) :
    (∀ k : ℤ, 0 < k → x / ((k : ℝ) + 1) = x / ((k : ℝ) + 1)) := by
  have r16_1 : ∀ k : ℤ, 0 < k → k + 1 > 0 := by intro k h_k; (exact (Parley.Tests.Elaborator.AnAssumeCitingADefineAtItsMember.OneMorePositive.one_more_positive (k := k) h_k))
  -- 1. restate H2
  exact hH2

end Parley.Tests.Elaborator.AnAssumeCitingADefineAtItsMember.AnAssumeCitingADefineAtItsMember
