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

namespace Parley.Tests.Elaborator.ALetterFromAListedSet.ThereIsOneInAListedSet

theorem there_is_one_in_a_listed_set {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (hH3 : ∃ m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), a ^ m = (1 : G)) :
    (∃ k ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ), a ^ k * a = a) := by
  -- 1. obtain m from H3
  obtain ⟨m, s1a, s1b⟩ := hH3
  -- 2. group algebra, from 1
  have s2 : a ^ m * a = a := LeanBridges.Groups.multiplied_equation (1 : G) a s1b (by group_words) (by group_words)
  -- 3. exhibit, from 1, 2
  exact ⟨m, s1a, s2⟩

end Parley.Tests.Elaborator.ALetterFromAListedSet.ThereIsOneInAListedSet
