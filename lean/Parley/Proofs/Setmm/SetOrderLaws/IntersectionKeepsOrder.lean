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

/-! Written from proofs/setmm/set-order-laws.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.SetOrderLaws.IntersectionKeepsOrder

theorem intersection_keeps_order {α : Type*} [Nonempty α] (A : Set α) (B : Set α) (C : Set α) (hH4 : A ⊆ B) :
    A ∩ C ⊆ B ∩ C := by
  -- the theorem. proof
  have hG : ∀ u ∈ A ∩ C, u ∈ B ∩ C := by
    intro u hK1
    -- 1. def:intersection, from K1
    have s1 : u ∈ A ∧ u ∈ C := ⟨by exact (((Parley.Items.Stdlib.Sets.def_intersection (Y := A) (Z := C) (u := u))).mp hK1).1, by exact (((Parley.Items.Stdlib.Sets.def_intersection (Y := A) (Z := C) (u := u))).mp hK1).2⟩
    -- 2. mun:in-subset X := A, Y := B, from H4, 1
    have s2 : u ∈ B := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := A) (Y := B) (u := u) hH4 s1.1)
    -- 3. join 1, 2
    have s3 : u ∈ B ∧ u ∈ C := ⟨s2, s1.2⟩
    -- 4. def:intersection, from 3
    exact ((Parley.Items.Stdlib.Sets.def_intersection (Y := B) (Z := C) (u := u))).mpr ⟨s3.1, s3.2⟩
  -- the suffices line. def:subset, from G
  exact ((Parley.Items.Stdlib.Sets.def_subset (X := A ∩ C) (Y := B ∩ C))).mpr hG

end Parley.Proofs.Setmm.SetOrderLaws.IntersectionKeepsOrder
