module

public import Groups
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
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups

/-! Written from tests/elaborator/a-subgroup-of-a-group-there-is.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASubgroupOfAGroupThereIs.ASubgroupGivenAsOne

theorem a_subgroup_given_as_one {G : Type*} [Group G] (hH2 : ∀ H ∈ 𝒫 (Set.univ : Set G), LeanBridges.Groups.IsSubgroup H → (1 : G) * (1 : G) ∈ H) (A : Subgroup G) :
    (1 : G) * (1 : G) ∈ (A : Set G) := by
  -- 1. mun:subgroup-within, from H3
  have s1 : (A : Set G) ⊆ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_subgroup_within (G := G) (H := A))
  -- 2. instantiate H := A in H2, from H3, 1
  exact (hH2 (A : Set G) s1 ⟨_, rfl⟩)

end Parley.Tests.Elaborator.ASubgroupOfAGroupThereIs.ASubgroupGivenAsOne
