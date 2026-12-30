module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/an-exhibit-of-a-there-is.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnExhibitOfAThereIs.AValueNamedAsTheInnerLetter

theorem a_value_named_as_the_inner_letter (g : ℤ) (hH2 : ∃ n : ℤ, g < n * n) :
    (∃ m : ℤ, ∃ g : ℤ, m < g * g) := by
  -- 1. exhibit, from H2
  exact ⟨g, hH2⟩

end Parley.Tests.Elaborator.AnExhibitOfAThereIs.AValueNamedAsTheInnerLetter
