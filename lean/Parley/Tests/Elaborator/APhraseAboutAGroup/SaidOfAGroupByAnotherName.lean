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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Tests.Elaborator.APhraseAboutAGroup.CubesOfTheIdentity

/-! Written from tests/elaborator/a-phrase-about-a-group.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.APhraseAboutAGroup.SaidOfAGroupByAnotherName

theorem said_of_a_group_by_another_name {P : Type*} [Group P] (a : P) (hH2 : a ∈ (Set.univ : Set P)) (hH3 : ∀ g ∈ (Set.univ : Set P), ∀ n : ℤ, 0 < n → g ^ n = (1 : P) → g = (1 : P)) (hH4 : a ^ (3 : ℤ) = (1 : P)) :
    a = (1 : P) := by
  -- 1. thm:cubes-of-the-identity G := P, g := a, from H2, H3, H4
  exact (Parley.Tests.Elaborator.APhraseAboutAGroup.CubesOfTheIdentity.cubes_of_the_identity (G := P) (g := a) (Set.mem_univ _) hH3 hH4)

end Parley.Tests.Elaborator.APhraseAboutAGroup.SaidOfAGroupByAnotherName
