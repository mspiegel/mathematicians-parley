module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Stdlib.Sequences.LimitConstant

/-! Written from tests/elaborator/the-letter-i-of-a-define.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.TheLetterIOfADefine.LimitI

theorem limit_i (c : ℝ) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (c - c) < ε))) := by
  -- 1. thm:limit-constant
  exact (Parley.Stdlib.Sequences.LimitConstant.limit_constant (c := c))

end Parley.Tests.Elaborator.TheLetterIOfADefine.LimitI
