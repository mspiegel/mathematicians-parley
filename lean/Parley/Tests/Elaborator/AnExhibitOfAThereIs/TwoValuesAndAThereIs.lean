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

namespace Parley.Tests.Elaborator.AnExhibitOfAThereIs.TwoValuesAndAThereIs

theorem two_values_and_a_there_is (a : ℤ) (b : ℤ) (hH3 : ∃ k : ℤ, a * k = b) :
    (∃ x : ℤ, ∃ y : ℤ, ∃ k : ℤ, x * k = y) := by
  -- 1. exhibit, from H3
  exact ⟨a, b, hH3⟩

end Parley.Tests.Elaborator.AnExhibitOfAThereIs.TwoValuesAndAThereIs
