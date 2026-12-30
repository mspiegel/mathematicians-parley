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

namespace Parley.Tests.Elaborator.TwoGroups.OfOneGroup

theorem of_one_group {G : Type*} [Group G] (g : G) (hH2 : g ∈ (Set.univ : Set G)) :
    g * (1 : G) = g := by
  -- 1. axi:group-identity, from H2
  exact (Parley.Items.Stdlib.Groups.axi_group_identity (G := G) (a := g) (Set.mem_univ _))

end Parley.Tests.Elaborator.TwoGroups.OfOneGroup
