module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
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
public import Mathlib.Tactic.Ring.Basic

/-! Written from tests/elaborator/a-letter-from-a-listed-set.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALetterFromAListedSet.AListedFraction

theorem a_listed_fraction (m : ℚ) (hH1 : m ∈ ({(-1 : ℚ), (1 / 2 : ℚ)} : Set ℚ)) :
    2 * m + m = 3 * m := by
  -- 1. algebra
  ring1

end Parley.Tests.Elaborator.ALetterFromAListedSet.AListedFraction
