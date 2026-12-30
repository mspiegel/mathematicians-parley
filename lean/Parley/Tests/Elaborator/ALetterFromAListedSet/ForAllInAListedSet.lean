module

public import Groups
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/a-letter-from-a-listed-set.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALetterFromAListedSet.ForAllInAListedSet

theorem for_all_in_a_listed_set {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) :
    (∀ m ∈ ({(-1 : ℤ), (0 : ℤ), (1 : ℤ)} : Set ℤ), a ^ m * a = a * a ^ m) := by
  -- 1. proof
  intro m hK1
  -- 1.1. group algebra
  group_words

end Parley.Tests.Elaborator.ALetterFromAListedSet.ForAllInAListedSet
