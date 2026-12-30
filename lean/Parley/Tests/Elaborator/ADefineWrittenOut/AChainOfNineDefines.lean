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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set

/-! Written from tests/elaborator/a-define-written-out.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADefineWrittenOut.AChainOfNineDefines

theorem a_chain_of_nine_defines :
    (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℤ) = 9 := by
  set! b : ℤ := (1 : ℤ) with hD1
  set! c : ℤ := b + 1 with hD2
  set! d : ℤ := c + 1 with hD3
  set! f : ℤ := d + 1 with hD4
  set! g : ℤ := f + 1 with hD5
  set! m : ℤ := g + 1 with hD6
  set! n : ℤ := m + 1 with hD7
  set! p : ℤ := n + 1 with hD8
  set! q : ℤ := p + 1 with hD9
  -- 1. calculation
  calc q = p + 1 := by simp (disch := omega) only [hD9]
    _ = n + 1 + 1 := congrArg (fun t : ℤ => t + 1) hD8
    _ = m + 1 + 1 + 1 := congrArg (fun t : ℤ => t + 1 + 1) hD7
    _ = g + 1 + 1 + 1 + 1 := congrArg (fun t : ℤ => t + 1 + 1 + 1) hD6
    _ = f + 1 + 1 + 1 + 1 + 1 := congrArg (fun t : ℤ => t + 1 + 1 + 1 + 1) hD5
    _ = d + 1 + 1 + 1 + 1 + 1 + 1 := congrArg (fun t : ℤ => t + 1 + 1 + 1 + 1 + 1) hD4
    _ = c + 1 + 1 + 1 + 1 + 1 + 1 + 1 := congrArg (fun t : ℤ => t + 1 + 1 + 1 + 1 + 1 + 1) hD3
    _ = b + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := congrArg (fun t : ℤ => t + 1 + 1 + 1 + 1 + 1 + 1 + 1) hD2
    _ = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := congrArg (fun t : ℤ => t + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) hD1
    _ = 9 := by norm_num

end Parley.Tests.Elaborator.ADefineWrittenOut.AChainOfNineDefines
