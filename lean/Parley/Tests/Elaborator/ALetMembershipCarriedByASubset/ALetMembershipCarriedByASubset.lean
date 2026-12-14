module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Order.Field.Basic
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
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups

/-! Written from tests/elaborator/a-let-membership-carried-by-a-subset.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALetMembershipCarriedByASubset.ALetMembershipCarriedByASubset

theorem a_let_membership_carried_by_a_subset {G : Type*} [Group G] (H : Subgroup G) (x : G) (hH3 : x ∈ (H : Set G)) :
    x * x⁻¹ = (1 : G) := by
  -- 1. mun:subgroup-within, from H2
  have s1 : (H : Set G) ⊆ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_subgroup_within (G := G) (H := H))
  -- 2. axi:group-inverse a := x, from 1
  exact (Parley.Items.Stdlib.Groups.axi_group_inverse (G := G) (a := x) (Set.mem_univ _))

end Parley.Tests.Elaborator.ALetMembershipCarriedByASubset.ALetMembershipCarriedByASubset
