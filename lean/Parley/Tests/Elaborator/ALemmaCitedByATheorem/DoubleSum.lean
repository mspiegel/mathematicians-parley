module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic

/-! Written from tests/elaborator/a-lemma-cited-by-a-theorem.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALemmaCitedByATheorem.DoubleSum

lemma double_sum (a : ℤ) (b : ℤ) :
    2 * (a + b) = 2 * a + 2 * b := by
  -- 1. algebra
  ring1

end Parley.Tests.Elaborator.ALemmaCitedByATheorem.DoubleSum
