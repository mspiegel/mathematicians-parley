module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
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
public import Parley.Items.Stdlib.Functions
public import Parley.Tests.Elaborator.AMapARequiresLineGives.AValueTaken
public import Parley.Tests.Elaborator.AMapARequiresLineGives.OneMoreThanFour

/-! Written from tests/elaborator/a-map-a-requires-line-gives.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AMapARequiresLineGives.AMapARequiresLineGives

theorem a_map_a_requires_line_gives (x : ℝ) (hH2 : x + 1 = 3) :
    x + 1 + 1 + 1 = 5 := by
  -- 1. membership
  -- 2. mun:function-into, from 1
  -- 3. thm:one-more-than-four z := x + 1 + 1
  have r33_1 : x + 1 + 1 = 4 := by exact (Parley.Tests.Elaborator.AMapARequiresLineGives.AValueTaken.a_value_taken (f := (fun y : ℝ => y + 1)) (x := x) hH2)
  exact (Parley.Tests.Elaborator.AMapARequiresLineGives.OneMoreThanFour.one_more_than_four (z := x + 1 + 1) r33_1)

end Parley.Tests.Elaborator.AMapARequiresLineGives.AMapARequiresLineGives
