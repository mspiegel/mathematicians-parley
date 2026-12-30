module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/a-group-named-by-a-rule.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AGroupNamedByARule.ElementsWithAnInverseInASet

theorem elements_with_an_inverse_in_a_set {P : Type*} [Group P] (N : Set P) (hH2 : N ⊆ (Set.univ : Set P)) :
    {x ∈ (Set.univ : Set P) | x⁻¹ ∈ N} ⊆ (Set.univ : Set P) := by
  -- 1. mun:set-builder-subset
  exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun x : P => x⁻¹ ∈ N)) (X := (Set.univ : Set P)))

end Parley.Tests.Elaborator.AGroupNamedByARule.ElementsWithAnInverseInASet
