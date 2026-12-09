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

/-! Written from tests/elaborator/a-lemma-imported.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALemmaImported.DoubleSumOfTwos

theorem double_sum_of_twos :
    (2 * (2 + 2) : ℤ) = 2 * 2 + 2 * 2 := by
  -- 1. lem:double-sum a := 2, b := 2
  exact (Parley.Tests.Elaborator.ALemmaCitedByATheorem.DoubleSum.double_sum (a := (2 : ℤ)) (b := (2 : ℤ)))

end Parley.Tests.Elaborator.ALemmaImported.DoubleSumOfTwos
