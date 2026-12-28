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

/-! Written from tests/elaborator/two-groups.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.TwoGroups.AMapThatKeepsProducts

theorem a_map_that_keeps_products {G : Type*} [Group G] {K : Type*} [Group K] (f : G → K) (hH3 : Set.MapsTo f (Set.univ : Set G) (Set.univ : Set K)) (hH4 : ∀ g ∈ (Set.univ : Set G), ∀ h ∈ (Set.univ : Set G), f (g * h) = f g * f h) (g : G) (hH5 : g ∈ (Set.univ : Set G)) :
    f (g * g) = f g * f g := by
  -- 1. instantiate g := g, h := g in H4, from H5
  exact (hH4 g (Set.mem_univ _) g (Set.mem_univ _))

end Parley.Tests.Elaborator.TwoGroups.AMapThatKeepsProducts
