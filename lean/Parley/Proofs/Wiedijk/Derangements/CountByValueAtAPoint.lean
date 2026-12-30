module

public import Functions
public import Sets
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.ENat.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/wiedijk/derangements.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Derangements.CountByValueAtAPoint

lemma count_by_value_at_a_point {α : Type*} [Nonempty α] (A : Set α) (Y : Set α) (T : Set (α → α)) (hH3 : T ⊆ LeanBridges.Functions.functions_from A A) (a : α) (hH4 : a ∈ A) (m : ℤ) (hH5 : 0 ≤ m) (hH6 : Y.Finite) (hH7 : ∀ σ ∈ T, σ a ∈ Y) (hH8 : ∀ b ∈ Y, {σ ∈ T | σ a = b}.encard = ((m.toNat : ℕ) : ℕ∞)) :
    T.encard = ((((Y.ncard : ℤ) * m).toNat : ℕ) : ℕ∞) := by
  -- 1. induction on W starting at ∅
  have r421_1 : Y.Finite := by exact hH6
  have s1 : ∀ W ∈ 𝒫 Y, {σ ∈ T | σ a ∈ W}.encard = ((((W.ncard : ℤ) * m).toNat : ℕ) : ℕ∞) := by
    refine LeanBridges.Sets.subset_induction hH6 ?_ ?_
    · skip
      -- 1.1. proof
      have s1_1 : ∀ σ ∈ T, ¬ σ a ∈ (∅ : Set α) := by
        intro σ hK1
        -- 1.1.1. mun:intersection-empty
        have s1_1_1 : Y ∩ ∅ = ∅ := by exact (Parley.Items.Stdlib.Sets.mun_intersection_empty (Y := Y))
        -- 1.1.2. instantiate σ := σ in H7, from K1
        have s1_1_2 : σ a ∈ Y := by exact (hH7 σ hK1)
        -- 1.1.3. mun:disjoint-member, from 1.1.1, 1.1.2
        exact (Parley.Items.Stdlib.Sets.mun_disjoint_member (Y := Y) (Z := ∅) (u := σ a) s1_1_1 s1_1_2)
      -- 1.2. mun:set-builder-empty, from 1.1
      have s1_2 : {σ ∈ T | σ a ∈ (∅ : Set α)} = ∅ := ((Parley.Items.Stdlib.Sets.mun_set_builder_empty (P := (fun σ : α → α => σ a ∈ (∅ : Set α))) (X := T))).mpr s1_1
      -- 1.3. mun:card-empty
      have s1_3 : ((∅ : Set α).ncard : ℤ) = 0 := by exact (Parley.Items.Stdlib.Counting.mun_card_empty (α := α))
      -- 1.4. calculation
      calc {σ ∈ T | σ a ∈ (∅ : Set α)}.encard = (((∅ : Set α).ncard : ℕ) : ℕ∞) := by (have hyp := congrArg (fun t : Set (α → α) => t.encard) s1_2; simp only [Set.encard_empty, Set.ncard_empty] at hyp ⊢; exact_mod_cast hyp)
        _ = ((0 : ℕ) : ℕ∞) := by (have hyp := s1_3; revert hyp; norm_num)
        _ = (((0 * m).toNat : ℕ) : ℕ∞) := congrArg (fun e : ℤ => ((e.toNat : ℕ) : ℕ∞)) (show (0 : ℤ) = 0 * m by ring1)
        _ = (((((∅ : Set α).ncard : ℤ) * m).toNat : ℕ) : ℕ∞) := congrArg (fun e : ℤ => ((e.toNat : ℕ) : ℕ∞)) (show 0 * m = ((∅ : Set α).ncard : ℤ) * m by exact congrArg (fun t : ℤ => t * m) s1_3.symm)
    · intro W hK2 hIH
      intro b hK3
      set! U : Set (α → α) := {σ ∈ T | σ a ∈ W} with hD1
      have hD1_finite : U.Finite := by rw [hD1]; exact Set.finite_of_encard_eq_coe hIH
      set! V : Set (α → α) := {σ ∈ T | σ a = b} with hD2
      -- 1.5. def:difference, from K3
      have s1_5a : b ∈ Y := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := Y) (Z := W) (u := b))).mp hK3).1
      have s1_5b : ¬ b ∈ W := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := Y) (Z := W) (u := b))).mp hK3).2
      -- 1.6. instantiate b := b in H8, from D2, 1.5
      have s1_6 : V.encard = ((m.toNat : ℕ) : ℕ∞) := by exact (hH8 b s1_5a)
      -- 1.7. mun:finite-part, from H6, K2
      have s1_7 : W.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := Y) (Y := W) hH6 hK2)
      -- 1.8. mun:card-nat0, from 1.7
      have s1_8 : 0 ≤ (W.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := W) s1_7)
      -- 1.9. proof
      have s1_9 : ∀ σ ∈ V, ¬ σ ∈ U := by
        intro σ hK4
        -- 1.9.1. def:set-builder, from D2, K4
        have s1_9_1a : σ ∈ T := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => σ a = b)) (X := T) (u := σ))).mp hK4).1
        have s1_9_1b : σ a = b := by
          have hI : σ a = b := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => σ a = b)) (X := T) (u := σ))).mp hK4).2)
          exact hI
        -- 1.9.2. substitute σ(a) = b (line 1.9.1) into line 1.5
        have s1_9_2 : ¬ σ a ∈ W := Eq.subst (motive := (fun t : α => ¬ t ∈ W)) s1_9_1b.symm s1_5b
        -- 1.9.3. contradiction
        intro hS1
        -- 1.9.3.1. def:set-builder, from D1, S1
        have s1_9_3_1 : σ a ∈ W := by
          have hI : σ a ∈ W := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => σ a ∈ W)) (X := T) (u := σ))).mp hS1).2)
          exact hI
        exact s1_9_2 s1_9_3_1
      -- 1.10. mun:disjoint-empty, from 1.9
      have s1_10 : U ∩ V = ∅ := by exact (Parley.Items.Stdlib.Sets.mun_disjoint_empty (Y := U) (Z := V) s1_9)
      -- 1.11. mun:card-disjoint-union, from D1, IH, 1.6, 1.10
      have r494_1 : 0 ≤ (W.ncard : ℤ) * m := mul_nonneg (s1_8) (hH5)
      have s1_11 : ((U ∪ V).ncard : ℤ) = (W.ncard : ℤ) * m + m := by exact (Parley.Items.Stdlib.Counting.mun_card_disjoint_union (X := U) (Y := V) (m := (W.ncard : ℤ) * m) r494_1 (n := m) hH5 hIH s1_6 s1_10)
      -- 1.12. proof
      have s1_12 : ∀ σ ∈ {σ ∈ T | σ a ∈ W ∪ ({b} : Set α)}, σ ∈ U ∪ V := by
        intro σ hK5
        -- 1.12.1. def:set-builder, from K5
        have s1_12_1a : σ ∈ T := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => σ a ∈ W ∪ ({b} : Set α))) (X := T) (u := σ))).mp hK5).1
        have s1_12_1b : σ a ∈ W ∪ ({b} : Set α) := by
          have hI : σ a ∈ W ∪ ({b} : Set α) := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => σ a ∈ W ∪ ({b} : Set α))) (X := T) (u := σ))).mp hK5).2)
          exact hI
        -- 1.12.2. def:union, from 1.12.1
        have s1_12_2 : σ a ∈ W ∨ σ a ∈ ({b} : Set α) := by exact ((Parley.Items.Stdlib.Sets.def_union (Y := W) (Z := ({b} : Set α)) (u := σ a))).mp s1_12_1b
        -- 1.12.3. cases, from 1.12.2
        rcases s1_12_2 with hC1 | hC2
        · skip
          -- 1.12.3.1. def:set-builder, from C1, D1, 1.12.1
          have s1_12_3_1 : σ ∈ U := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => σ a ∈ W)) (X := T) (u := σ))).mpr ⟨s1_12_1a, hC1⟩
          -- 1.12.3.2. mun:in-union-left, from 1.12.3.1
          exact (Parley.Items.Stdlib.Sets.mun_in_union_left (Y := U) (Z := V) (u := σ) s1_12_3_1)
        · skip
          -- 1.12.3.3. def:singleton, from C2
          have s1_12_3_3 : σ a = b := by exact ((Parley.Items.Stdlib.Sets.def_singleton (a := b) (x := σ a))).mp hC2
          -- 1.12.3.4. def:set-builder, from D2, 1.12.1, 1.12.3.3
          have s1_12_3_4 : σ ∈ V := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => σ a = b)) (X := T) (u := σ))).mpr ⟨s1_12_1a, s1_12_3_3⟩
          -- 1.12.3.5. mun:in-union-right, from 1.12.3.4
          exact (Parley.Items.Stdlib.Sets.mun_in_union_right (Y := U) (Z := V) (u := σ) s1_12_3_4)
      -- 1.13. proof
      have s1_13 : ∀ σ ∈ U ∪ V, σ ∈ {σ ∈ T | σ a ∈ W ∪ ({b} : Set α)} := by
        intro σ hK6
        -- 1.13.1. def:union, from K6
        have s1_13_1 : σ ∈ U ∨ σ ∈ V := by exact ((Parley.Items.Stdlib.Sets.def_union (Y := U) (Z := V) (u := σ))).mp hK6
        -- 1.13.2. cases, from 1.13.1
        rcases s1_13_1 with hC3 | hC4
        · skip
          -- 1.13.2.1. def:set-builder, from C3, D1
          have s1_13_2_1a : σ ∈ T := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => σ a ∈ W)) (X := T) (u := σ))).mp hC3).1
          have s1_13_2_1b : σ a ∈ W := by
            have hI : σ a ∈ W := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => σ a ∈ W)) (X := T) (u := σ))).mp hC3).2)
            exact hI
          -- 1.13.2.2. mun:in-union-left, from 1.13.2.1
          have s1_13_2_2 : σ a ∈ W ∪ ({b} : Set α) := by exact (Parley.Items.Stdlib.Sets.mun_in_union_left (Y := W) (Z := ({b} : Set α)) (u := σ a) s1_13_2_1b)
          -- 1.13.2.3. def:set-builder, from 1.13.2.1, 1.13.2.2
          exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => σ a ∈ W ∪ ({b} : Set α))) (X := T) (u := σ))).mpr ⟨s1_13_2_1a, s1_13_2_2⟩
        · skip
          -- 1.13.2.4. def:set-builder, from C4, D2
          have s1_13_2_4a : σ ∈ T := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => σ a = b)) (X := T) (u := σ))).mp hC4).1
          have s1_13_2_4b : σ a = b := by
            have hI : σ a = b := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => σ a = b)) (X := T) (u := σ))).mp hC4).2)
            exact hI
          -- 1.13.2.5. def:singleton, from 1.13.2.4
          have s1_13_2_5 : σ a ∈ ({b} : Set α) := ((Parley.Items.Stdlib.Sets.def_singleton (a := b) (x := σ a))).mpr s1_13_2_4b
          -- 1.13.2.6. mun:in-union-right, from 1.13.2.5
          have s1_13_2_6 : σ a ∈ W ∪ ({b} : Set α) := by exact (Parley.Items.Stdlib.Sets.mun_in_union_right (Y := W) (Z := ({b} : Set α)) (u := σ a) s1_13_2_5)
          -- 1.13.2.7. def:set-builder, from 1.13.2.4, 1.13.2.6
          exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => σ a ∈ W ∪ ({b} : Set α))) (X := T) (u := σ))).mpr ⟨s1_13_2_4a, s1_13_2_6⟩
      -- 1.14. axi:extensionality, from 1.12, 1.13
      have s1_14 : {σ ∈ T | σ a ∈ W ∪ ({b} : Set α)} = U ∪ V := by exact (Parley.Items.Stdlib.Sets.axi_extensionality (X := {σ ∈ T | σ a ∈ W ∪ ({b} : Set α)}) (Y := U ∪ V) s1_12 s1_13)
      -- 1.15. mun:card-add-one, from 1.5, 1.7
      have s1_15 : ((W ∪ ({b} : Set α)).ncard : ℤ) = (W.ncard : ℤ) + 1 := by exact (Parley.Items.Stdlib.Counting.mun_card_add_one (X := W) (a := b) s1_7 s1_5b)
      -- 1.16. calculation
      have r575_1 : 0 ≤ (W.ncard : ℤ) := by exact s1_8
      calc {σ ∈ T | σ a ∈ W ∪ ({b} : Set α)}.encard = (((U ∪ V).ncard : ℕ) : ℕ∞) := by (have hyp := congrArg (fun t : Set (α → α) => t.encard) s1_14; simp only [← Set.Finite.cast_ncard_eq (((hD1_finite).union (Set.finite_of_encard_eq_coe s1_6) : (U ∪ V : Set (α → α)).Finite))] at hyp ⊢; exact_mod_cast hyp)
        _ = ((((W.ncard : ℤ) * m + m).toNat : ℕ) : ℕ∞) := congrArg (fun e : ℤ => ((e.toNat : ℕ) : ℕ∞)) (show ((U ∪ V).ncard : ℤ) = (W.ncard : ℤ) * m + m by exact s1_11)
        _ = (((((W.ncard : ℤ) + 1) * m).toNat : ℕ) : ℕ∞) := congrArg (fun e : ℤ => ((e.toNat : ℕ) : ℕ∞)) (show (W.ncard : ℤ) * m + m = ((W.ncard : ℤ) + 1) * m by ring1)
        _ = (((((W ∪ ({b} : Set α)).ncard : ℤ) * m).toNat : ℕ) : ℕ∞) := congrArg (fun e : ℤ => ((e.toNat : ℕ) : ℕ∞)) (show ((W.ncard : ℤ) + 1) * m = ((W ∪ ({b} : Set α)).ncard : ℤ) * m by exact congrArg (fun t : ℤ => t * m) s1_15.symm)
  -- 2. mun:subset-self X := Y
  have s2 : Y ⊆ Y := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := Y))
  -- 3. instantiate W := Y in line 1, from 2
  have s3 : {σ ∈ T | σ a ∈ Y}.encard = ((((Y.ncard : ℤ) * m).toNat : ℕ) : ℕ∞) := by exact (s1 Y s2)
  -- 4. def:set-builder
  have s4 : ∀ σ ∈ {σ ∈ T | σ a ∈ Y}, σ ∈ T := by intro σ h_σ; (exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => σ a ∈ Y)) (X := T) (u := σ))).mp h_σ).1)
  -- 5. proof
  have s5 : ∀ σ ∈ T, σ ∈ {σ ∈ T | σ a ∈ Y} := by
    intro σ hK7
    -- 5.1. instantiate σ := σ in H7, from K7
    have s5_1 : σ a ∈ Y := by exact (hH7 σ hK7)
    -- 5.2. def:set-builder, from K7, 5.1
    exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => σ a ∈ Y)) (X := T) (u := σ))).mpr ⟨hK7, s5_1⟩
  -- 6. axi:extensionality, from 4, 5
  have s6 : {σ ∈ T | σ a ∈ Y} = T := by exact (Parley.Items.Stdlib.Sets.axi_extensionality (X := {σ ∈ T | σ a ∈ Y}) (Y := T) s4 s5)
  -- 7. substitute {σ ∈ T : σ(a) ∈ Y} = T (line 6) into line 3
  exact Eq.subst (motive := (fun t : Set (α → α) => t.encard = ((((Y.ncard : ℤ) * m).toNat : ℕ) : ℕ∞))) s6 s3

end Parley.Proofs.Wiedijk.Derangements.CountByValueAtAPoint
