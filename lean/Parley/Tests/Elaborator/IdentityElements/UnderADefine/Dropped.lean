module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.RingNF

/-! Written from tests/elaborator/identity-elements/under-a-define.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.IdentityElements.UnderADefine.Dropped

theorem dropped (j : ℤ) (hH1 : 0 < j) (hH2 : (j + 0) * (j + 0 + 1) = 2) :
    j * (j + 1) + 1 = 3 := by
  -- 1. algebra, from H2
  linear_combination (norm := ring_nf) hH2

end Parley.Tests.Elaborator.IdentityElements.UnderADefine.Dropped
