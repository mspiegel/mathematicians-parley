module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/two-groups.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.TwoGroups.OneMapIntoTheSecondGroup

theorem one_map_into_the_second_group {G : Type*} [Group G] {K : Type*} [Group K] (f : G → K) (hH3 : Set.MapsTo f (Set.univ : Set G) (Set.univ : Set K)) (g : G) (hH4 : g ∈ (Set.univ : Set G)) (hH5 : f g ^ (3 : ℤ) = (1 : K)) (hH6 : g ^ (3 : ℤ) = (1 : G)) :
    (f g ^ (3 : ℤ) = (1 : K) ∧ g ^ (3 : ℤ) = (1 : G)) := by
  -- 1. join H5, H6
  exact ⟨hH5, hH6⟩

end Parley.Tests.Elaborator.TwoGroups.OneMapIntoTheSecondGroup
