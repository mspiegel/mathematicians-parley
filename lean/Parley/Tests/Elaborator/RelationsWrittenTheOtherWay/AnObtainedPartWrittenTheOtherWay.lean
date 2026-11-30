module

public import Functions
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
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Functions
public import Parley.Proofs.Setmm.ValueOfOnto.ValueOfOnto

/-! Written from tests/elaborator/relations-written-the-other-way.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RelationsWrittenTheOtherWay.AnObtainedPartWrittenTheOtherWay

theorem an_obtained_part_written_the_other_way {α β : Type*} [Nonempty α] [Nonempty β] (A : Set α) (B : Set β) (F : α → β) (hH3 : Set.MapsTo F A B ∧ Set.InjOn F A) (hH4 : B = F '' (A ∩ A)) (C : β) (hH5 : C ∈ B) :
    LeanBridges.Functions.inverse F A C ∈ A := by
  -- 1. obtain x: thm:value-of-onto y := C, from H4, H5
  obtain ⟨x, s1a, s1b_obtained⟩ := (Parley.Proofs.Setmm.ValueOfOnto.ValueOfOnto.value_of_onto (A := A) (B := B) (F := F) hH3.1 hH4.symm (y := C) hH5)
  have s1b : F x = C := s1b_obtained.symm
  -- 2. mun:inverse-value g := F, y := x, from H3, 1
  have s2 : x = LeanBridges.Functions.inverse F A (F x) := by exact (Parley.Items.Stdlib.Functions.mun_inverse_value (X := B) (Y := A) (g := F) (y := x) hH3 s1a).symm
  -- 3. substitute C = F(x) (line 1) into line 2
  have s3 : x = LeanBridges.Functions.inverse F A C := Eq.subst (motive := (fun t : β => x = LeanBridges.Functions.inverse F A t)) s1b s2
  -- 4. substitute F⁻¹(C) = x (line 3) into line 1
  exact Eq.subst (motive := (fun t : α => t ∈ A)) s3 s1a

end Parley.Tests.Elaborator.RelationsWrittenTheOtherWay.AnObtainedPartWrittenTheOtherWay
