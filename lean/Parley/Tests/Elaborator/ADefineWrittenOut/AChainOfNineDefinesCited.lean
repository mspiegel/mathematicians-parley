module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Tests.Elaborator.ADefineWrittenOut.AChainOfNineDefines

/-! Written from tests/elaborator/a-define-written-out.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADefineWrittenOut.AChainOfNineDefinesCited

theorem a_chain_of_nine_defines_cited :
    (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℤ) = 9 := by
  -- 1. thm:a-chain-of-nine-defines
  exact Parley.Tests.Elaborator.ADefineWrittenOut.AChainOfNineDefines.a_chain_of_nine_defines

end Parley.Tests.Elaborator.ADefineWrittenOut.AChainOfNineDefinesCited
