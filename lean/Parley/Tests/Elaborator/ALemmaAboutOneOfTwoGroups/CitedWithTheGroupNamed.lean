module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Int.ModEq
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
public import Mathlib.Tactic.TypeStar
public import Parley.Tests.Elaborator.ALemmaAboutOneOfTwoGroups.TheSecondGroupLeftOut

/-! Written from tests/elaborator/a-lemma-about-one-of-two-groups.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALemmaAboutOneOfTwoGroups.CitedWithTheGroupNamed

theorem cited_with_the_group_named {P : Type*} [Group P] {T : Type*} [Group T] (a : P) (hH2 : a ∈ (Set.univ : Set P)) (t : T) (hH4 : t ∈ (Set.univ : Set T)) (hH5 : t * t = (1 : T)) :
    a * (1 : P) = a := by
  -- 1. lem:the-second-group-left-out S := T, from H2, H4, H5
  exact (Parley.Tests.Elaborator.ALemmaAboutOneOfTwoGroups.TheSecondGroupLeftOut.the_second_group_left_out (P := P) (S := T) (a := a) (Set.mem_univ _) (t := t) (Set.mem_univ _) hH5)

end Parley.Tests.Elaborator.ALemmaAboutOneOfTwoGroups.CitedWithTheGroupNamed
