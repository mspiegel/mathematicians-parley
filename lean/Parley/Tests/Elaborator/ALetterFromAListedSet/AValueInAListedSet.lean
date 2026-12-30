module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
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
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/a-letter-from-a-listed-set.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALetterFromAListedSet.AValueInAListedSet

theorem a_value_in_a_listed_set {α : Type*} [Nonempty α] (D : Set α) (f : α → ℤ) (hH2 : Set.MapsTo f D ({(0 : ℤ), (1 : ℤ)} : Set ℤ)) (x : α) (hH3 : x ∈ D) (hH4 : f x ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ)) :
    2 * f x + f x = 3 * f x := by
  -- 1. algebra, from H4
  ring1

end Parley.Tests.Elaborator.ALetterFromAListedSet.AValueInAListedSet
