module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-map-a-requires-line-gives.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AMapARequiresLineGives.OneMoreThanFour

theorem one_more_than_four (z : ℝ) (hH2 : z = 4) :
    z + 1 = 5 := by
  -- 1. algebra, from H2
  linear_combination hH2

end Parley.Tests.Elaborator.AMapARequiresLineGives.OneMoreThanFour
