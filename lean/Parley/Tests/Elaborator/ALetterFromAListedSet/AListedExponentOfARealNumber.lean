module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/elaborator/a-letter-from-a-listed-set.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALetterFromAListedSet.AListedExponentOfARealNumber

theorem a_listed_exponent_of_a_real_number (x : ℝ) (m : ℤ) (hH2 : m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ)) :
    True := by
  -- 1. mun:power-real
  exact trivial

end Parley.Tests.Elaborator.ALetterFromAListedSet.AListedExponentOfARealNumber
