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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/group-membership.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.GroupMembership.AProductOfEveryElement

theorem a_product_of_every_element {G : Type*} [Group G] (x : G) (hH2 : x ∈ (Set.univ : Set G)) :
    (∀ y ∈ (Set.univ : Set G), x * y ∈ (Set.univ : Set G)) := by
  -- 1. membership
  intro y h_y; exact Set.mem_univ _

end Parley.Tests.Elaborator.GroupMembership.AProductOfEveryElement
