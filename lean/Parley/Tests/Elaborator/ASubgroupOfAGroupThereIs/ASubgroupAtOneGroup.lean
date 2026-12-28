module

public import Groups
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/a-subgroup-of-a-group-there-is.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASubgroupOfAGroupThereIs.ASubgroupAtOneGroup

theorem a_subgroup_at_one_group.{u} {G : Type u} [Group G] (hH2 : ∀ K : Type u, ∀ _ : Group K, ∀ H ∈ 𝒫 (Set.univ : Set K), LeanBridges.Groups.IsSubgroup H → (1 : K) ∈ H) (A : Set G) (hH3 : A ⊆ (Set.univ : Set G)) (hH4 : LeanBridges.Groups.IsSubgroup A) :
    (1 : G) ∈ A := by
  -- 1. instantiate K := G, i := e in H2, from H1
  have s1 : ∀ H ∈ 𝒫 (Set.univ : Set G), LeanBridges.Groups.IsSubgroup H → (1 : G) ∈ H := by intro H h_H; exact (hH2 G inferInstance H h_H)
  -- 2. instantiate H := A in line 1, from H3, H4
  exact (s1 A hH3 hH4)

end Parley.Tests.Elaborator.ASubgroupOfAGroupThereIs.ASubgroupAtOneGroup
