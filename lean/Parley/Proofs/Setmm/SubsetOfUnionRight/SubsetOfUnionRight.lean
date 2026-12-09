module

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
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/setmm/subset-of-union-right.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.SubsetOfUnionRight.SubsetOfUnionRight

theorem subset_of_union_right {α : Type*} [Nonempty α] (A : Set α) (B : Set α) :
    A ⊆ B ∪ A := by
  -- the theorem. proof
  have hG : ∀ u ∈ A, u ∈ B ∪ A := by
    intro u hK1
    -- 1. mun:in-union-right, from K1
    exact (Parley.Items.Stdlib.Sets.mun_in_union_right (Y := B) (Z := A) (u := u) hK1)
  -- the suffices line. def:subset, from G
  exact ((Parley.Items.Stdlib.Sets.def_subset (X := A) (Y := B ∪ A))).mpr hG

end Parley.Proofs.Setmm.SubsetOfUnionRight.SubsetOfUnionRight
