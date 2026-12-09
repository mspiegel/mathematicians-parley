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

/-! Written from proofs/hammack/difference-keeps-subset.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.DifferenceKeepsSubset.SubsetMinusASet

theorem subset_minus_a_set {α : Type*} [Nonempty α] (A : Set α) (B : Set α) (C : Set α) (hH4 : A ⊆ B) :
    A \ C ⊆ B \ C := by
  -- the theorem. proof
  have hG : ∀ t ∈ A \ C, t ∈ B \ C := by
    intro t hK1
    -- 1. def:difference u := t, Y := A, Z := C, from K1
    have s1a : t ∈ A := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := C) (u := t))).mp hK1).1
    have s1b : ¬ t ∈ C := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := C) (u := t))).mp hK1).2
    -- 2. mun:in-subset X := A, Y := B, u := t, from H4, 1
    have s2 : t ∈ B := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := A) (Y := B) (u := t) hH4 s1a)
    -- 3. def:difference u := t, Y := B, Z := C, from 1, 2
    exact ((Parley.Items.Stdlib.Sets.def_difference (Y := B) (Z := C) (u := t))).mpr ⟨s2, s1b⟩
  -- the suffices line. def:subset, from G
  exact ((Parley.Items.Stdlib.Sets.def_subset (X := A \ C) (Y := B \ C))).mpr hG

end Parley.Proofs.Hammack.DifferenceKeepsSubset.SubsetMinusASet
