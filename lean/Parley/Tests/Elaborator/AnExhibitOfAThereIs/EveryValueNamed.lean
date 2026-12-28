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

/-! Written from tests/elaborator/an-exhibit-of-a-there-is.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnExhibitOfAThereIs.EveryValueNamed

theorem every_value_named (a : ℤ) (k : ℤ) (b : ℤ) (hH4 : a * k = b) :
    (∃ y : ℤ, ∃ k : ℤ, a * k = y) := by
  -- 1. exhibit, from H4
  exact ⟨b, k, hH4⟩

end Parley.Tests.Elaborator.AnExhibitOfAThereIs.EveryValueNamed
