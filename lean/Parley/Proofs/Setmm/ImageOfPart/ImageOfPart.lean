module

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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/setmm/image-of-part.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.ImageOfPart.ImageOfPart

theorem image_of_part {α β : Type*} [Nonempty α] [Nonempty β] (A : Set α) (B : Set β) (F : α → β) (hH3 : Set.MapsTo F A B) (X : Set α) (hH4 : X ⊆ A) :
    F '' (A ∩ X) ⊆ F '' (A ∩ A) := by
  -- the theorem. proof
  have hG : ∀ u ∈ F '' (A ∩ X), u ∈ F '' (A ∩ A) := by
    intro u hK1
    -- 1. obtain s: def:image Y := X, from H4, K1
    obtain ⟨s, s1a, s1b⟩ := ((Parley.Items.Stdlib.Functions.def_image (X := A) (Y := X) (f := F) (u := u) (W := Set.univ) hH4 (Set.mapsTo_univ _ _))).mp hK1
    -- 2. mun:in-subset, from H4, 1
    have s2 : s ∈ A := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := X) (Y := A) (u := s) hH4 s1a)
    -- 3. mun:value-in-image Y := A, from 2
    have r26_1 : A ⊆ A := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := A))
    have s3 : F s ∈ F '' (A ∩ A) := by exact (Parley.Items.Stdlib.Functions.mun_value_in_image (X := A) (Y := A) (f := F) (s := s) (W := B) r26_1 s2 hH3)
    -- 4. substitute u = F(s) (line 1) into line 3
    exact Eq.subst (motive := (fun t : β => t ∈ F '' (A ∩ A))) s1b.symm s3
  -- the suffices line. def:subset, from G
  exact ((Parley.Items.Stdlib.Sets.def_subset (X := F '' (A ∩ X)) (Y := F '' (A ∩ A)))).mpr hG

end Parley.Proofs.Setmm.ImageOfPart.ImageOfPart
