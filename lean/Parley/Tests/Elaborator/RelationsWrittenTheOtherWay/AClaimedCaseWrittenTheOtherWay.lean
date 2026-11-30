module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/relations-written-the-other-way.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RelationsWrittenTheOtherWay.AClaimedCaseWrittenTheOtherWay

theorem a_claimed_case_written_the_other_way (P : ℤ) (hH1 : 0 < P) (hH2 : (1 : ℤ) = 2 ∨ 2 = P) :
    P = 2 := by
  -- 1. cases, from H2
  rcases hH2 with hC1 | hC2
  · skip
    -- 1.1. arithmetic
    have s1_1 : (1 : ℤ) ≠ 2 := by norm_num
    exact absurd hC1 s1_1
  · skip
    exact hC2.symm

end Parley.Tests.Elaborator.RelationsWrittenTheOtherWay.AClaimedCaseWrittenTheOtherWay
