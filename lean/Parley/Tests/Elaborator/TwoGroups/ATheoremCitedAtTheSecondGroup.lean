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
public import Parley.Tests.Elaborator.TwoGroups.OfOneGroup

/-! Written from tests/elaborator/two-groups.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.TwoGroups.ATheoremCitedAtTheSecondGroup

theorem a_theorem_cited_at_the_second_group {G : Type*} [Group G] {K : Type*} [Group K] (f : G → K) (hH3 : Set.MapsTo f (Set.univ : Set G) (Set.univ : Set K)) (g : G) (hH4 : g ∈ (Set.univ : Set G)) :
    f g * (1 : K) = f g := by
  -- 1. thm:of-one-group G := K, g := f(g), from H3, H4
  exact (Parley.Tests.Elaborator.TwoGroups.OfOneGroup.of_one_group (G := K) (g := f g) (Set.mem_univ _))

end Parley.Tests.Elaborator.TwoGroups.ATheoremCitedAtTheSecondGroup
