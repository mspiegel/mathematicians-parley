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

/-! Written from tests/elaborator/a-bound-letter-is-its-binders.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ABoundLetterIsItsBinders.AnElementOfEveryGroup

theorem an_element_of_every_group.{u} {G : Type u} [Group G] (hH2 : ∀ K : Type u, ∀ _ : Group K, ∀ x ∈ (Set.univ : Set K), x * x = (1 : K)) (x : G) (hH3 : x ∈ (Set.univ : Set G)) :
    x * x = (1 : G) := by
  -- 1. instantiate K := G, i := e, x := x in H2, from H1, H3
  exact (hH2 G inferInstance x (Set.mem_univ _))

end Parley.Tests.Elaborator.ABoundLetterIsItsBinders.AnElementOfEveryGroup
