module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups

/-! Written from tests/elaborator/a-letter-from-a-listed-set.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALetterFromAListedSet.AListedLetterCited

theorem a_listed_letter_cited {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (m : ℤ) (hH3 : m ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ)) :
    a ^ m ∈ (Set.univ : Set G) := by
  -- 1. mun:power-closed g := a, n := m, from H2
  exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := a) (Set.mem_univ _) (n := m))

end Parley.Tests.Elaborator.ALetterFromAListedSet.AListedLetterCited
