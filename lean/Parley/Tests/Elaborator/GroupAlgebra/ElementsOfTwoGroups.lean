module

public import Groups
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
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
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Functions

/-! Written from tests/elaborator/group-algebra.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.GroupAlgebra.ElementsOfTwoGroups

theorem elements_of_two_groups {G : Type*} [Group G] {K : Type*} [Group K] (f : G → K) (hH3 : Set.MapsTo f (Set.univ : Set G) (Set.univ : Set K)) (g : G) (hH4 : g ∈ (Set.univ : Set G)) (k : K) (hH5 : k ∈ (Set.univ : Set K)) :
    f g * k * (f g * k)⁻¹ * (1 : K) = (1 : K) := by
  -- 1. mun:function-value, from H4
  have s1 : f g ∈ (Set.univ : Set K) := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := (Set.univ : Set G)) (E := (Set.univ : Set K)) (f := f) (x := g) (Set.mem_univ _) (Set.mapsTo_univ _ _))
  -- 2. group algebra, from 1
  group_words

end Parley.Tests.Elaborator.GroupAlgebra.ElementsOfTwoGroups
