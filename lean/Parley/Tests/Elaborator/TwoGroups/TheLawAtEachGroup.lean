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
public import Parley.Items.Stdlib.Groups

/-! Written from tests/elaborator/two-groups.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.TwoGroups.TheLawAtEachGroup

theorem the_law_at_each_group {G : Type*} [Group G] {K : Type*} [Group K] (g : G) (hH3 : g ∈ (Set.univ : Set G)) (k : K) (hH4 : k ∈ (Set.univ : Set K)) :
    (g * (1 : G) = g ∧ k * (1 : K) = k) := by
  -- 1. axi:group-identity, from H3
  have s1 : g * (1 : G) = g := by exact (Parley.Items.Stdlib.Groups.axi_group_identity (G := G) (a := g) (Set.mem_univ _))
  -- 2. axi:group-identity, from H4
  have s2 : k * (1 : K) = k := by exact (Parley.Items.Stdlib.Groups.axi_group_identity (G := K) (a := k) (Set.mem_univ _))
  -- 3. join 1, 2
  exact ⟨s1, s2⟩

end Parley.Tests.Elaborator.TwoGroups.TheLawAtEachGroup
