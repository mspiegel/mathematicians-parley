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

/-! Written from proofs/setmm/subset-of-union.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.SubsetOfUnion.SubsetOfUnion

theorem subset_of_union {α : Type*} [Nonempty α] (A : Set α) (B : Set α) :
    A ⊆ A ∪ B := by
  -- the theorem. proof
  have hG : ∀ u ∈ A, u ∈ A ∪ B := by
    intro u hK1
    -- 1. mun:in-union-left, from K1
    exact (Parley.Items.Stdlib.Sets.mun_in_union_left (Y := A) (Z := B) (u := u) hK1)
  -- the suffices line. def:subset, from G
  exact ((Parley.Items.Stdlib.Sets.def_subset (X := A) (Y := A ∪ B))).mpr hG

end Parley.Proofs.Setmm.SubsetOfUnion.SubsetOfUnion
