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

namespace Parley.Tests.Elaborator.GroupMembership.AFunctionValueInAProduct

theorem a_function_value_in_a_product {G : Type*} [Group G] (x : G) (hH2 : x ∈ (Set.univ : Set G)) (f : G → G) (hH3 : Set.MapsTo f (Set.univ : Set G) (Set.univ : Set G)) (hH4 : f x ∈ (Set.univ : Set G)) :
    f x * x ∈ (Set.univ : Set G) := by
  -- 1. membership, from H4
  exact Set.mem_univ _

end Parley.Tests.Elaborator.GroupMembership.AFunctionValueInAProduct
