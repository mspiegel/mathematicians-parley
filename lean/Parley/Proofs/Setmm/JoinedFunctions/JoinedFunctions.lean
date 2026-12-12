module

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
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/setmm/joined-functions.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.JoinedFunctions.JoinedFunctions

theorem joined_functions {α β : Type*} [Nonempty α] [Nonempty β] (A : Set α) (B : Set α) (C : Set β) (D : Set β) (F : α → β) (hH5 : Set.MapsTo F A C) (G : α → β) (hH6 : Set.MapsTo G B D) (hH7 : A ∩ B = ∅) (H : α → β) (hD1 : ∀ x : α, x ∈ A ∪ B → H x = @ite _ (x ∈ A) (Classical.propDecidable (x ∈ A)) (F x) (G x)) :
    Set.MapsTo H (A ∪ B) (C ∪ D) := by
  -- the theorem. proof
  have hG1 : ∀ x ∈ A ∪ B, H x ∈ C ∪ D := by
    intro x hK1
    -- 1. def:union, from K1
    have s1 : x ∈ A ∨ x ∈ B := by exact ((Parley.Items.Stdlib.Sets.def_union (Y := A) (Z := B) (u := x))).mp hK1
    -- 2. cases, from 1
    rcases s1 with hC1 | hC2
    · skip
      -- 2.1. D1, from C1, K1
      have s2_1 : H x = F x := by simp (disch := omega) only [hD1 _ hK1, ↓ite_eq_left hC1]
      -- 2.2. mun:function-value f := F, from C1
      have s2_2 : F x ∈ C := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := A) (E := C) (f := F) (x := x) hC1 hH5)
      -- 2.3. substitute H(x) = F(x) (line 2.1) into line 2.2
      have s2_3 : H x ∈ C := Eq.subst (motive := (fun t : β => t ∈ C)) s2_1.symm s2_2
      -- 2.4. mun:in-union-left, from 2.3
      exact (Parley.Items.Stdlib.Sets.mun_in_union_left (Y := C) (Z := D) (u := H x) s2_3)
    · skip
      -- 2.5. calculation
      have s2_5 : B ∩ A = ∅ := by
        calc B ∩ A = A ∩ B := by exact (Parley.Items.Stdlib.Sets.mun_intersection_commutes (Y := B) (Z := A))
          _ = ∅ := hH7
      -- 2.6. mun:disjoint-member, from C2, 2.5
      have s2_6 : ¬ x ∈ A := by exact (Parley.Items.Stdlib.Sets.mun_disjoint_member (Y := B) (Z := A) (u := x) s2_5 hC2)
      -- 2.7. D1, from K1, 2.6
      have s2_7 : H x = G x := by simp (disch := omega) only [hD1 _ hK1, ↓ite_eq_right s2_6]
      -- 2.8. mun:function-value f := G, from C2
      have s2_8 : G x ∈ D := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := B) (E := D) (f := G) (x := x) hC2 hH6)
      -- 2.9. substitute H(x) = G(x) (line 2.7) into line 2.8
      have s2_9 : H x ∈ D := Eq.subst (motive := (fun t : β => t ∈ D)) s2_7.symm s2_8
      -- 2.10. mun:in-union-right, from 2.9
      exact (Parley.Items.Stdlib.Sets.mun_in_union_right (Y := C) (Z := D) (u := H x) s2_9)
  -- the suffices line. mun:function-into, from G1
  exact (Parley.Items.Stdlib.Functions.mun_function_into (E := H) (X := A ∪ B) (Y := C ∪ D) hG1)

end Parley.Proofs.Setmm.JoinedFunctions.JoinedFunctions
