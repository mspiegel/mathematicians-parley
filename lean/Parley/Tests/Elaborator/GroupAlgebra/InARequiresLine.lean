module

public import Groups
public import Mathlib.Algebra.Group.Defs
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
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups

/-! Written from tests/elaborator/group-algebra.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.GroupAlgebra.InARequiresLine

theorem in_a_requires_line {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (b : G) (hH3 : b ∈ (Set.univ : Set G)) (hA1 : b * (a * b) * b⁻¹ ∈ (Set.univ : Set G)) (hA2 : b * a ∈ (Set.univ : Set G)) :
    b * (a * b) * b⁻¹ = b * a := by
  -- 1. thm:group-cancel g := a, a := b·(a·b)·b⁻¹, b := b·a, from A1, A2, H2
  have r182_1 : a * (b * (a * b) * b⁻¹) = a * (b * a) := by group_words
  exact (Parley.Items.Stdlib.Groups.thm_group_cancel (G := G) (a := b * (a * b) * b⁻¹) (b := b * a) (g := a) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) r182_1)

end Parley.Tests.Elaborator.GroupAlgebra.InARequiresLine
