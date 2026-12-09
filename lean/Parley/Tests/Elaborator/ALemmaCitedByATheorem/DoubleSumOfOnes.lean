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
public import Parley.Tests.Elaborator.ALemmaCitedByATheorem.DoubleSum

/-! Written from tests/elaborator/a-lemma-cited-by-a-theorem.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALemmaCitedByATheorem.DoubleSumOfOnes

theorem double_sum_of_ones :
    (2 * (1 + 1) : ℤ) = 2 * 1 + 2 * 1 := by
  -- 1. lem:double-sum a := 1, b := 1
  exact (Parley.Tests.Elaborator.ALemmaCitedByATheorem.DoubleSum.double_sum (a := (1 : ℤ)) (b := (1 : ℤ)))

end Parley.Tests.Elaborator.ALemmaCitedByATheorem.DoubleSumOfOnes
