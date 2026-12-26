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

/-! Written from tests/elaborator/defines-on-pairs.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.DefinesOnPairs.AValueAtAPair

theorem a_value_at_a_pair (v : ℤ × ℤ → ℤ) (hD1 : ∀ x : ℤ, ∀ y : ℤ, v (x, y) = 5 * x - 3 * y) :
    v ((2 : ℤ), (1 : ℤ)) = 7 := by
  -- 1. calculation
  calc v ((2 : ℤ), (1 : ℤ)) = 5 * 2 - 3 * 1 := by simp (disch := omega) only [hD1]
    _ = 7 := by norm_num

end Parley.Tests.Elaborator.DefinesOnPairs.AValueAtAPair
