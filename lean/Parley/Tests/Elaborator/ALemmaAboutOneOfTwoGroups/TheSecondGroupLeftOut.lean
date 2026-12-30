module

public import Groups
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/a-lemma-about-one-of-two-groups.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALemmaAboutOneOfTwoGroups.TheSecondGroupLeftOut

lemma the_second_group_left_out {P : Type*} [Group P] {S : Type*} [Group S] (a : P) (hH2 : a ∈ (Set.univ : Set P)) (t : S) (hH4 : t ∈ (Set.univ : Set S)) (hH5 : t * t = (1 : S)) :
    a * (1 : P) = a := by
  -- 1. group algebra
  group_words

end Parley.Tests.Elaborator.ALemmaAboutOneOfTwoGroups.TheSecondGroupLeftOut
