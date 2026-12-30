module

public import Counting
public import Functions
public import Sets
public import Batteries.Tactic.Init
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.Derangements.CountByValueAtAPoint
public import Parley.Proofs.Wiedijk.Derangements.OneToOneImageSize
public import Parley.Proofs.Wiedijk.Derangements.OneToOneIsOnto
public import Parley.Proofs.Wiedijk.Derangements.SwapOneToOne

/-! Written from proofs/wiedijk/derangements.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Derangements.FunctionsAgreeingOffAPart

lemma functions_agreeing_off_a_part {α : Type*} [Nonempty α] (A : Set α) (hH2 : A.Finite) (F : Set (α → α)) (hH3 : F ⊆ LeanBridges.Functions.functions_from A A) (hH4 : ∀ σ ∈ F, Set.MapsTo σ A A ∧ Set.InjOn σ A) (hH5 : ∀ u : α → α, Set.MapsTo u A A → Set.MapsTo u A A ∧ Set.InjOn u A → ({σ ∈ F | ∀ x ∈ A, σ x = u x}.ncard : ℤ) = 1) :
    (∀ Z ∈ 𝒫 A, ∀ u : α → α, Set.MapsTo u A A → Set.MapsTo u A A ∧ Set.InjOn u A → ({σ ∈ F | ∀ x ∈ A \ Z, σ x = u x}.ncard : ℤ) = (LeanBridges.Counting.factorial (Z.ncard : ℤ) : ℤ)) := by
  -- 1. induction on Z starting at ∅
  have r620_1 : A.Finite := by exact hH2
  refine LeanBridges.Sets.subset_induction hH2 ?_ ?_
  · skip
    -- 1.1. mun:difference-empty
    have s1_1 : A \ ∅ = A := by exact (Parley.Items.Stdlib.Sets.mun_difference_empty (Y := A))
    -- 1.2. mun:card-empty
    have s1_2 : ((∅ : Set α).ncard : ℤ) = 0 := by exact (Parley.Items.Stdlib.Counting.mun_card_empty (α := α))
    -- 1.3. calculation
    have s1_3 : (LeanBridges.Counting.factorial ((∅ : Set α).ncard : ℤ) : ℤ) = 1 := by
      calc (LeanBridges.Counting.factorial ((∅ : Set α).ncard : ℤ) : ℤ) = (LeanBridges.Counting.factorial (0 : ℤ) : ℤ) := by
            have e_nat : (∅ : Set α).ncard = 0 := by exact_mod_cast s1_2
            exact congrArg (fun t : ℕ => (LeanBridges.Counting.factorial (t : ℤ) : ℤ)) e_nat
        _ = 1 := by exact Parley.Items.Stdlib.Counting.def_factorial_1
    -- 1.4. substitute
    have c1 : A = A \ ∅ := congrArg (fun t : Set α => t) s1_1.symm
    have row1 : ∀ u : α → α, Set.MapsTo u A A → Set.MapsTo u A A ∧ Set.InjOn u A → ({σ ∈ F | ∀ x ∈ A \ ∅, σ x = u x}.ncard : ℤ) = 1 := Eq.subst (motive := (fun t : Set α => ∀ u : α → α, Set.MapsTo u A A → Set.MapsTo u A A ∧ Set.InjOn u A → ({σ ∈ F | ∀ x ∈ t, σ x = u x}.ncard : ℤ) = 1)) c1 hH5
    have c2 : 1 = (LeanBridges.Counting.factorial ((∅ : Set α).ncard : ℤ) : ℤ) := congrArg (fun t : ℤ => t) s1_3.symm
    have row2 : ∀ u : α → α, Set.MapsTo u A A → Set.MapsTo u A A ∧ Set.InjOn u A → ({σ ∈ F | ∀ x ∈ A \ ∅, σ x = u x}.ncard : ℤ) = (LeanBridges.Counting.factorial ((∅ : Set α).ncard : ℤ) : ℤ) := Eq.subst (motive := (fun t : ℤ => ∀ u : α → α, Set.MapsTo u A A → Set.MapsTo u A A ∧ Set.InjOn u A → ({σ ∈ F | ∀ x ∈ A \ ∅, σ x = u x}.ncard : ℤ) = t)) c2 row1
    exact row2
  · intro Z hK1 hIH
    intro a hK2
    intro u hK3
    intro hA1
    set! T : Set (α → α) := {σ ∈ F | ∀ x ∈ A \ (Z ∪ ({a} : Set α)), σ x = u x} with hD1
    have hD1_finite : T.Finite := by rw [hD1]; exact ((LeanBridges.Functions.functions_from_finite (hH2) (hH2)).subset hH3).subset (fun _ hyp => hyp.1)
    set! W : Set α := u '' (A ∩ (Z ∪ ({a} : Set α))) with hD2
    have hD2_finite : W.Finite := by rw [hD2]; exact (((((hH2).subset hK1).union (Set.toFinite _)).subset (fun _ hyp => hyp.2))).image _
    -- 1.5. def:difference, from K2
    have s1_5a : a ∈ A := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := Z) (u := a))).mp hK2).1
    have s1_5b : ¬ a ∈ Z := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := Z) (u := a))).mp hK2).2
    -- 1.6. mun:in-union-singleton
    have s1_6 : a ∈ Z ∪ ({a} : Set α) := by exact (Parley.Items.Stdlib.Sets.mun_in_union_singleton (Y := Z) (a := a))
    -- 1.7. mun:singleton-subset, from 1.5
    have s1_7 : ({a} : Set α) ⊆ A := by exact (Parley.Items.Stdlib.Sets.mun_singleton_subset (X := A) (a := a) s1_5a)
    -- 1.8. mun:union-subset, from K1, 1.7
    have s1_8 : Z ∪ ({a} : Set α) ⊆ A := by exact (Parley.Items.Stdlib.Sets.mun_union_subset (X := Z) (Y := ({a} : Set α)) (Z := A) hK1 s1_7)
    -- 1.9. lem:one-to-one-is-onto, from A1, H2
    have s1_9 : Set.MapsTo u A A ∧ Set.InjOn u A ∧ Set.SurjOn u A A := by exact (Parley.Proofs.Wiedijk.Derangements.OneToOneIsOnto.one_to_one_is_onto (A := A) hH2 (f := u) hA1)
    -- 1.10. def:one-to-one-onto, from 1.9
    have s1_10 : Set.MapsTo u A A ∧ Set.SurjOn u A A := by exact (((Parley.Items.Stdlib.Functions.def_one_to_one_onto (X := A) (Y := A) (f := u) s1_9.1)).mp s1_9).2
    -- 1.11. def:onto, from 1.10
    have s1_11 : ∀ y ∈ A, ∃ x ∈ A, y = u x := by exact (((Parley.Items.Stdlib.Functions.def_onto (X := A) (Y := A) (f := u) s1_10.1)).mp s1_10).2
    -- 1.12. mun:in-union-left
    have s1_12 : ∀ x ∈ Z, x ∈ Z ∪ ({a} : Set α) := by intro x h_x; (exact (Parley.Items.Stdlib.Sets.mun_in_union_left (Y := Z) (Z := ({a} : Set α)) (u := x) h_x))
    -- 1.13. def:subset, from 1.12
    have s1_13 : Z ⊆ Z ∪ ({a} : Set α) := ((Parley.Items.Stdlib.Sets.def_subset (X := Z) (Y := Z ∪ ({a} : Set α)))).mpr s1_12
    -- 1.14. mun:difference-reverses, from 1.13
    have s1_14 : A \ (Z ∪ ({a} : Set α)) ⊆ A \ Z := by exact (Parley.Items.Stdlib.Sets.mun_difference_reverses (X := Z) (Y := Z ∪ ({a} : Set α)) (Z := A) s1_13)
    -- 1.15. mun:set-builder-subset, from D1
    have s1_15 : T ⊆ F := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun σ : α → α => ∀ x ∈ A \ (Z ∪ ({a} : Set α)), σ x = u x)) (X := F))
    -- 1.16. proof
    have s1_16 : ∀ σ ∈ T, σ a ∈ W := by
      intro σ hK4
      -- 1.16.1. def:set-builder u := σ, from D1, K4
      have s1_16_1a : σ ∈ F := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ∀ x ∈ A \ (Z ∪ ({a} : Set α)), σ x = u x)) (X := F) (u := σ))).mp hK4).1
      have s1_16_1b : ∀ x ∈ A \ (Z ∪ ({a} : Set α)), σ x = u x := by
        have hI : ∀ x ∈ A \ (Z ∪ ({a} : Set α)), σ x = u x := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ∀ x ∈ A \ (Z ∪ ({a} : Set α)), σ x = u x)) (X := F) (u := σ))).mp hK4).2)
        exact hI
      -- 1.16.2. instantiate σ := σ in H4, from 1.16.1
      have s1_16_2 : Set.MapsTo σ A A ∧ Set.InjOn σ A := by exact (hH4 σ s1_16_1a)
      -- 1.16.3. def:one-to-one, from 1.16.2
      have s1_16_3 : ∀ s ∈ A, ∀ t ∈ A, σ s = σ t → s = t := by exact (((Parley.Items.Stdlib.Functions.def_one_to_one (X := A) (Y := A) (f := σ) s1_16_2.1)).mp s1_16_2).2
      -- 1.16.4. mun:function-value f := σ, from 1.5, 1.16.2
      have s1_16_4 : σ a ∈ A := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := A) (E := A) (f := σ) (x := a) s1_5a s1_16_2.1)
      -- 1.16.5. instantiate y := σ(a) in line 1.11, from 1.16.4
      have s1_16_5 : ∃ x ∈ A, σ a = u x := by exact (s1_11 (σ a) s1_16_4)
      -- 1.16.6. obtain z from line 1.16.5
      obtain ⟨z, s1_16_6a, s1_16_6b⟩ := s1_16_5
      -- 1.16.7. contradiction
      have s1_16_7 : z ∈ Z ∪ ({a} : Set α) := by
        by_contra hS1
        -- 1.16.7.1. def:difference, from S1, 1.16.6
        have s1_16_7_1 : z ∈ A \ (Z ∪ ({a} : Set α)) := ((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := Z ∪ ({a} : Set α)) (u := z))).mpr ⟨s1_16_6a, hS1⟩
        -- 1.16.7.2. instantiate x := z in line 1.16.1, from 1.16.7.1
        have s1_16_7_2 : σ z = u z := by exact (s1_16_1b z s1_16_7_1)
        -- 1.16.7.3. calculation
        have s1_16_7_3 : σ z = σ a := by
          calc σ z = u z := s1_16_7_2
            _ = σ a := s1_16_6b.symm
        -- 1.16.7.4. instantiate s := z, t := a in line 1.16.3, from 1.5, 1.16.6, 1.16.7.3
        have s1_16_7_4 : z = a := by exact (s1_16_3 z s1_16_6a a s1_5a s1_16_7_3)
        -- 1.16.7.5. substitute z = a (line 1.16.7.4) into line 1.6
        have s1_16_7_5 : z ∈ Z ∪ ({a} : Set α) := Eq.subst (motive := (fun t : α => t ∈ Z ∪ ({a} : Set α))) s1_16_7_4.symm s1_6
        exact hS1 s1_16_7_5
      -- 1.16.8. mun:value-in-image f := u, from D2, 1.8, 1.16.7
      have s1_16_8 : u z ∈ W := by exact (Parley.Items.Stdlib.Functions.mun_value_in_image (X := A) (Y := Z ∪ ({a} : Set α)) (f := u) (s := z) (W := A) s1_8 s1_16_7 hK3)
      -- 1.16.9. substitute σ(a) = u(z) (line 1.16.6) into line 1.16.8
      exact Eq.subst (motive := (fun t : α => t ∈ W)) s1_16_6b.symm s1_16_8
    -- 1.17. proof
    have s1_17 : ∀ y ∈ W, ({σ ∈ T | σ a = y}.ncard : ℤ) = (LeanBridges.Counting.factorial (Z.ncard : ℤ) : ℤ) := by
      intro y hK5
      -- 1.17.1. obtain z: def:image f := u, u := y, from D2, K5, 1.8
      obtain ⟨z, s1_17_1a, s1_17_1b⟩ := ((Parley.Items.Stdlib.Functions.def_image (X := A) (Y := Z ∪ ({a} : Set α)) (f := u) (u := y) (W := A) s1_8 hK3)).mp hK5
      -- 1.17.2. mun:in-subset, from 1.8, 1.17.1
      have s1_17_2 : z ∈ A := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := Z ∪ ({a} : Set α)) (Y := A) (u := z) s1_8 s1_17_1a)
      set! r : α → α := fun x : α => @ite _ (x = a) (Classical.propDecidable (x = a)) z (@ite _ (x = z) (Classical.propDecidable (x = z)) a x) with hD3
      set! v : α → α := (u ∘ r) with hD4
      -- 1.17.3. lem:swap-one-to-one b := z, from D3, 1.5, 1.17.2
      have s1_17_3a : Set.MapsTo r A A ∧ Set.InjOn r A := by exact (Parley.Proofs.Wiedijk.Derangements.SwapOneToOne.swap_one_to_one (A := A) (a := a) s1_5a (b := z) s1_17_2 (s := (fun x : α => @ite _ (x = a) (Classical.propDecidable (x = a)) z (@ite _ (x = z) (Classical.propDecidable (x = z)) a x))) (fun _ _ => rfl)).1
      have s1_17_3b : r a = z := by exact (Parley.Proofs.Wiedijk.Derangements.SwapOneToOne.swap_one_to_one (A := A) (a := a) s1_5a (b := z) s1_17_2 (s := (fun x : α => @ite _ (x = a) (Classical.propDecidable (x = a)) z (@ite _ (x = z) (Classical.propDecidable (x = z)) a x))) (fun _ _ => rfl)).2
      -- 1.17.4. mun:composition-one-to-one, from A1, D4, 1.17.3
      have s1_17_4 : Set.MapsTo v A A ∧ Set.InjOn v A := by exact (Parley.Items.Stdlib.Functions.mun_composition_one_to_one (W := A) (X := A) (Y := A) (f := r) (g := u) s1_17_3a hA1)
      -- 1.17.5. instantiate u := v in IH, from 1.17.4
      have s1_17_5 : ({σ ∈ F | ∀ x ∈ A \ Z, σ x = v x}.ncard : ℤ) = (LeanBridges.Counting.factorial (Z.ncard : ℤ) : ℤ) := by exact (hIH v s1_17_4.1 s1_17_4)
      -- 1.17.6. calculation
      have s1_17_6 : v a = y := by
        calc v a = (u ∘ r) a := by simp (disch := omega) only [hD4]
          _ = u (r a) := by exact (Parley.Items.Stdlib.Functions.mun_composition_value (Y := A) (X := A) (f := r) (g := u) (x := a) (W := A) s1_5a s1_17_3a.1 hK3)
          _ = u z := congrArg (fun t : α => u t) s1_17_3b
          _ = y := s1_17_1b.symm
      -- 1.17.7. proof
      have s1_17_7 : ∀ x ∈ A \ (Z ∪ ({a} : Set α)), v x = u x := by
        intro x hK6
        -- 1.17.7.1. def:difference, from K6
        have s1_17_7_1a : x ∈ A := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := Z ∪ ({a} : Set α)) (u := x))).mp hK6).1
        have s1_17_7_1b : ¬ x ∈ Z ∪ ({a} : Set α) := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := Z ∪ ({a} : Set α)) (u := x))).mp hK6).2
        -- 1.17.7.2. contradiction
        have s1_17_7_2 : ¬ x = a := by
          intro hS2
          -- 1.17.7.2.1. substitute x = a (S2) into line 1.6
          have s1_17_7_2_1 : x ∈ Z ∪ ({a} : Set α) := Eq.subst (motive := (fun t : α => t ∈ Z ∪ ({a} : Set α))) hS2.symm s1_6
          exact s1_17_7_1b s1_17_7_2_1
        -- 1.17.7.3. contradiction
        have s1_17_7_3 : ¬ x = z := by
          intro hS3
          -- 1.17.7.3.1. substitute x = z (S3) into line 1.17.1
          have s1_17_7_3_1 : x ∈ Z ∪ ({a} : Set α) := Eq.subst (motive := (fun t : α => t ∈ Z ∪ ({a} : Set α))) hS3.symm s1_17_1a
          exact s1_17_7_1b s1_17_7_3_1
        -- 1.17.7.4. D3, from 1.17.7.1, 1.17.7.2, 1.17.7.3
        have s1_17_7_4 : r x = x := by simp (disch := omega) only [hD3, ↓ite_eq_right s1_17_7_2, ↓ite_eq_right s1_17_7_3]
        -- 1.17.7.5. calculation
        calc v x = (u ∘ r) x := by simp (disch := omega) only [hD4]
          _ = u (r x) := by exact (Parley.Items.Stdlib.Functions.mun_composition_value (Y := A) (X := A) (f := r) (g := u) (x := x) (W := A) s1_17_7_1a s1_17_3a.1 hK3)
          _ = u x := congrArg (fun t : α => u t) s1_17_7_4
      -- 1.17.8. proof
      have s1_17_8 : ∀ x ∈ A \ Z, x = a ∨ x ∈ A \ (Z ∪ ({a} : Set α)) := by
        intro x hK7
        -- 1.17.8.1. def:difference, from K7
        have s1_17_8_1a : x ∈ A := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := Z) (u := x))).mp hK7).1
        have s1_17_8_1b : ¬ x ∈ Z := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := Z) (u := x))).mp hK7).2
        -- 1.17.8.2. axi:excluded-middle P := x ∈ Z ∪ {a}
        have s1_17_8_2 : x ∈ Z ∪ ({a} : Set α) ∨ ¬ x ∈ Z ∪ ({a} : Set α) := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := x ∈ Z ∪ ({a} : Set α)))
        -- 1.17.8.3. cases, from 1.17.8.2
        rcases s1_17_8_2 with hC1 | hC2
        · skip
          -- 1.17.8.3.1. def:union, from C1
          have s1_17_8_3_1 : x ∈ Z ∨ x ∈ ({a} : Set α) := by exact ((Parley.Items.Stdlib.Sets.def_union (Y := Z) (Z := ({a} : Set α)) (u := x))).mp hC1
          -- 1.17.8.3.2. mun:disjunctive-syllogism-left, from 1.17.8.1, 1.17.8.3.1
          have s1_17_8_3_2 : x ∈ ({a} : Set α) := by exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism_left (P := x ∈ Z) (Q := x ∈ ({a} : Set α)) s1_17_8_3_1 s1_17_8_1b)
          -- 1.17.8.3.3. def:singleton, from 1.17.8.3.2
          have s1_17_8_3_3 : x = a := by exact ((Parley.Items.Stdlib.Sets.def_singleton (a := a) (x := x))).mp s1_17_8_3_2
          -- 1.17.8.3.4. mun:or-left, from 1.17.8.3.3
          exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := x = a) (Q := x ∈ A \ (Z ∪ ({a} : Set α))) s1_17_8_3_3)
        · skip
          -- 1.17.8.3.5. def:difference, from C2, 1.17.8.1
          have s1_17_8_3_5 : x ∈ A \ (Z ∪ ({a} : Set α)) := ((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := Z ∪ ({a} : Set α)) (u := x))).mpr ⟨s1_17_8_1a, hC2⟩
          -- 1.17.8.3.6. mun:or-right, from 1.17.8.3.5
          exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := x = a) (Q := x ∈ A \ (Z ∪ ({a} : Set α))) s1_17_8_3_5)
      -- 1.17.9. proof
      have s1_17_9 : ∀ σ ∈ {σ ∈ T | σ a = y}, σ ∈ {σ ∈ F | ∀ x ∈ A \ Z, σ x = v x} := by
        intro σ hK8
        -- 1.17.9.1. def:set-builder, from K8
        have s1_17_9_1a : σ ∈ T := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => σ a = y)) (X := T) (u := σ))).mp hK8).1
        have s1_17_9_1b : σ a = y := by
          have hI : σ a = y := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => σ a = y)) (X := T) (u := σ))).mp hK8).2)
          exact hI
        -- 1.17.9.2. def:set-builder u := σ, from D1, 1.17.9.1
        have s1_17_9_2a : σ ∈ F := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ∀ x ∈ A \ (Z ∪ ({a} : Set α)), σ x = u x)) (X := F) (u := σ))).mp s1_17_9_1a).1
        have s1_17_9_2b : ∀ x ∈ A \ (Z ∪ ({a} : Set α)), σ x = u x := by
          have hI : ∀ x ∈ A \ (Z ∪ ({a} : Set α)), σ x = u x := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ∀ x ∈ A \ (Z ∪ ({a} : Set α)), σ x = u x)) (X := F) (u := σ))).mp s1_17_9_1a).2)
          exact hI
        -- 1.17.9.3. proof
        have s1_17_9_3 : ∀ x ∈ A \ Z, σ x = v x := by
          intro x hK9
          -- 1.17.9.3.1. restate 1.17.8
          have s1_17_9_3_1 : x = a ∨ x ∈ A \ (Z ∪ ({a} : Set α)) := by exact (s1_17_8 x hK9)
          -- 1.17.9.3.2. cases, from 1.17.9.3.1
          rcases s1_17_9_3_1 with hC3 | hC4
          · skip
            -- 1.17.9.3.2.1. calculation
            calc σ x = σ a := congrArg (fun t : α => σ t) hC3
              _ = y := s1_17_9_1b
              _ = v a := s1_17_6.symm
              _ = v x := congrArg (fun t : α => v t) hC3.symm
          · skip
            -- 1.17.9.3.2.2. instantiate x := x in line 1.17.9.2, from C4
            have s1_17_9_3_2_2 : σ x = u x := by exact (s1_17_9_2b x hC4)
            -- 1.17.9.3.2.3. instantiate x := x in line 1.17.7, from C4
            have s1_17_9_3_2_3 : v x = u x := by exact (s1_17_7 x hC4)
            -- 1.17.9.3.2.4. transitivity, from 1.17.9.3.2.2, 1.17.9.3.2.3
            exact Eq.trans s1_17_9_3_2_2 s1_17_9_3_2_3.symm
        -- 1.17.9.4. def:set-builder, from 1.17.9.2, 1.17.9.3
        exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ∀ x ∈ A \ Z, σ x = v x)) (X := F) (u := σ))).mpr ⟨s1_17_9_2a, s1_17_9_3⟩
      -- 1.17.10. proof
      have s1_17_10 : ∀ σ ∈ {σ ∈ F | ∀ x ∈ A \ Z, σ x = v x}, σ ∈ {σ ∈ T | σ a = y} := by
        intro σ hK10
        -- 1.17.10.1. def:set-builder, from K10
        have s1_17_10_1a : σ ∈ F := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ∀ x ∈ A \ Z, σ x = v x)) (X := F) (u := σ))).mp hK10).1
        have s1_17_10_1b : ∀ x ∈ A \ Z, σ x = v x := by
          have hI : ∀ x ∈ A \ Z, σ x = v x := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ∀ x ∈ A \ Z, σ x = v x)) (X := F) (u := σ))).mp hK10).2)
          exact hI
        -- 1.17.10.2. instantiate x := a in line 1.17.10.1, from K2
        have s1_17_10_2 : σ a = v a := by exact (s1_17_10_1b a hK2)
        -- 1.17.10.3. transitivity, from 1.17.10.2, 1.17.6
        have s1_17_10_3 : σ a = y := by exact Eq.trans s1_17_10_2 s1_17_6
        -- 1.17.10.4. proof
        have s1_17_10_4 : ∀ x ∈ A \ (Z ∪ ({a} : Set α)), σ x = u x := by
          intro x hK11
          -- 1.17.10.4.1. mun:in-subset, from K11, 1.14
          have s1_17_10_4_1 : x ∈ A \ Z := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := A \ (Z ∪ ({a} : Set α))) (Y := A \ Z) (u := x) s1_14 hK11)
          -- 1.17.10.4.2. instantiate x := x in line 1.17.10.1, from 1.17.10.4.1
          have s1_17_10_4_2 : σ x = v x := by exact (s1_17_10_1b x s1_17_10_4_1)
          -- 1.17.10.4.3. restate 1.17.7
          have s1_17_10_4_3 : v x = u x := by exact (s1_17_7 x hK11)
          -- 1.17.10.4.4. transitivity, from 1.17.10.4.2, 1.17.10.4.3
          exact Eq.trans s1_17_10_4_2 s1_17_10_4_3
        -- 1.17.10.5. def:set-builder, from D1, 1.17.10.1, 1.17.10.4
        have s1_17_10_5 : σ ∈ T := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ∀ x ∈ A \ (Z ∪ ({a} : Set α)), σ x = u x)) (X := F) (u := σ))).mpr ⟨s1_17_10_1a, s1_17_10_4⟩
        -- 1.17.10.6. def:set-builder, from 1.17.10.3, 1.17.10.5
        exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => σ a = y)) (X := T) (u := σ))).mpr ⟨s1_17_10_5, s1_17_10_3⟩
      -- 1.17.11. axi:extensionality, from 1.17.9, 1.17.10
      have s1_17_11 : {σ ∈ T | σ a = y} = {σ ∈ F | ∀ x ∈ A \ Z, σ x = v x} := by exact (Parley.Items.Stdlib.Sets.axi_extensionality (X := {σ ∈ T | σ a = y}) (Y := {σ ∈ F | ∀ x ∈ A \ Z, σ x = v x}) s1_17_9 s1_17_10)
      -- 1.17.12. substitute {σ ∈ T : σ(a) = y} = {σ ∈ F : for all x ∈ A ∖ Z, σ(x) = v(x)} (line 1.17.11) into line 1.17.5
      exact Eq.subst (motive := (fun t : Set (α → α) => (t.ncard : ℤ) = (LeanBridges.Counting.factorial (Z.ncard : ℤ) : ℤ))) s1_17_11.symm s1_17_5
    -- 1.18. mun:subset-transitive, from H3, 1.15
    have s1_18 : T ⊆ LeanBridges.Functions.functions_from A A := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := T) (Y := F) (Z := LeanBridges.Functions.functions_from A A) s1_15 hH3)
    -- 1.19. mun:finite-part, from H2, K1
    have s1_19 : Z.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := A) (Y := Z) hH2 hK1)
    -- 1.20. mun:card-nat0, from 1.19
    have s1_20 : 0 ≤ (Z.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := Z) s1_19)
    -- 1.21. lem:one-to-one-image-size, from A1, D2, H2, 1.8
    have s1_21 : (W.ncard : ℤ) = ((Z ∪ ({a} : Set α)).ncard : ℤ) := by exact (Parley.Proofs.Wiedijk.Derangements.OneToOneImageSize.one_to_one_image_size (A := A) hH2 (f := u) hA1 (Y := Z ∪ ({a} : Set α)) s1_8)
    -- 1.22. mun:card-add-one, from 1.5, 1.19
    have s1_22 : ((Z ∪ ({a} : Set α)).ncard : ℤ) = (Z.ncard : ℤ) + 1 := by exact (Parley.Items.Stdlib.Counting.mun_card_add_one (X := Z) (a := a) s1_19 s1_5b)
    -- 1.23. mun:image-within, from D2
    have s1_23 : W ⊆ A := by exact (Parley.Items.Stdlib.Functions.mun_image_within (X := A) (W := A) (Y := Z ∪ ({a} : Set α)) (f := u) hK3)
    -- 1.24. mun:finite-part, from H2, 1.23
    have s1_24 : W.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := A) (Y := W) hH2 s1_23)
    -- 1.25. lem:count-by-value-at-a-point, from 1.5, 1.16, 1.17, 1.18, 1.24
    have r944_1 : 0 ≤ (LeanBridges.Counting.factorial (Z.ncard : ℤ) : ℤ) := Nat.cast_nonneg _
    have s1_25 : (T.ncard : ℤ) = (W.ncard : ℤ) * (LeanBridges.Counting.factorial (Z.ncard : ℤ) : ℤ) := by rw [Set.ncard_def, (Parley.Proofs.Wiedijk.Derangements.CountByValueAtAPoint.count_by_value_at_a_point (A := A) (Y := W) (T := T) s1_18 (a := a) s1_5a (m := (LeanBridges.Counting.factorial (Z.ncard : ℤ) : ℤ)) r944_1 s1_24 s1_16 (fun b h_mem => by simp only [← Set.Finite.cast_ncard_eq (((hD1_finite).subset (fun _ hyp => hyp.1) : ({σ ∈ T | σ a = b} : Set (α → α)).Finite)), Int.toNat_natCast]; exact_mod_cast s1_17 b h_mem)), ENat.toNat_coe, Int.toNat_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (r944_1))]
    -- 1.26. def:factorial, from 1.20
    have s1_26 : (LeanBridges.Counting.factorial ((Z.ncard : ℤ) + 1) : ℤ) = (LeanBridges.Counting.factorial (Z.ncard : ℤ) : ℤ) * ((Z.ncard : ℤ) + 1) := by exact (Parley.Items.Stdlib.Counting.def_factorial_3 (n := (Z.ncard : ℤ)) s1_20)
    -- 1.27. calculation
    have r951_1 : 0 ≤ (Z.ncard : ℤ) := by exact s1_20
    calc ({σ ∈ F | ∀ x ∈ A \ (Z ∪ ({a} : Set α)), σ x = u x}.ncard : ℤ) = (T.ncard : ℤ) := by simp (disch := omega) only [hD1]
      _ = (W.ncard : ℤ) * (LeanBridges.Counting.factorial (Z.ncard : ℤ) : ℤ) := s1_25
      _ = ((Z ∪ ({a} : Set α)).ncard : ℤ) * (LeanBridges.Counting.factorial (Z.ncard : ℤ) : ℤ) := by
          have e_nat : W.ncard = (Z ∪ ({a} : Set α)).ncard := by exact_mod_cast s1_21
          have e_w : (W.ncard : ℤ) = ((Z ∪ ({a} : Set α)).ncard : ℤ) := by have hyp := congrArg (fun x : ℕ => (x : ℤ)) e_nat; push_cast at hyp ⊢; linear_combination hyp
          exact congrArg (fun t : ℤ => t * (LeanBridges.Counting.factorial (Z.ncard : ℤ) : ℤ)) e_w
      _ = ((Z.ncard : ℤ) + 1) * (LeanBridges.Counting.factorial (Z.ncard : ℤ) : ℤ) := by
          have e_nat : (Z ∪ ({a} : Set α)).ncard = Z.ncard + 1 := by exact_mod_cast s1_22
          have e_w : ((Z ∪ ({a} : Set α)).ncard : ℤ) = (Z.ncard : ℤ) + 1 := by have hyp := congrArg (fun x : ℕ => (x : ℤ)) e_nat; push_cast at hyp ⊢; linear_combination hyp
          exact congrArg (fun t : ℤ => t * (LeanBridges.Counting.factorial (Z.ncard : ℤ) : ℤ)) e_w
      _ = (LeanBridges.Counting.factorial ((Z.ncard : ℤ) + 1) : ℤ) := by linear_combination (-1) * s1_26
      _ = (LeanBridges.Counting.factorial ((Z ∪ ({a} : Set α)).ncard : ℤ) : ℤ) := congrArg (fun t : ℤ => (LeanBridges.Counting.factorial t : ℤ)) s1_22.symm

end Parley.Proofs.Wiedijk.Derangements.FunctionsAgreeingOffAPart
