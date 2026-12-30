module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Tests.Elaborator.ALemmaAboutAnAssumedSubgroup.ASquareInASubgroup

/-! Written from tests/elaborator/a-lemma-about-an-assumed-subgroup.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALemmaAboutAnAssumedSubgroup.ASquareInOneSubgroup

theorem a_square_in_one_subgroup {P : Type*} [Group P] (X : Subgroup P) (x : P) (hH3 : x ∈ (X : Set P)) :
    x * x ∈ (X : Set P) := by
  -- 1. lem:a-square-in-a-subgroup G := P, from H2, H3
  exact (Parley.Tests.Elaborator.ALemmaAboutAnAssumedSubgroup.ASquareInASubgroup.a_square_in_a_subgroup (G := P) (H := X) (h := x) hH3)

end Parley.Tests.Elaborator.ALemmaAboutAnAssumedSubgroup.ASquareInOneSubgroup
