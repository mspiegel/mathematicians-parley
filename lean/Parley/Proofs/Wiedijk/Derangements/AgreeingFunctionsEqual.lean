module

public import Counting
public import Functions
public import Batteries.Tactic.Init
public import Batteries.Util.ExtendedBinder
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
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
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.Derangements.FunctionAmongTheFunctions
public import Parley.Proofs.Wiedijk.Derangements.FunctionsAgreeingOffAPart
public import Parley.Proofs.Wiedijk.Derangements.OneToOneCount

/-! Written from proofs/wiedijk/derangements.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Derangements.AgreeingFunctionsEqual

lemma agreeing_functions_equal {α : Type*} [Nonempty α] (A : Set α) (hH2 : A.Finite) (u : α → α) (hH3 : Set.MapsTo u A A ∧ Set.InjOn u A) (v : α → α) (hH4 : Set.MapsTo v A A ∧ Set.InjOn v A) (hH5 : ∀ x ∈ A, u x = v x) :
    LeanBridges.Functions.SameFunction u v A A := by
  set! J : Set (α → α) := {σ ∈ LeanBridges.Functions.functions_from A A | Set.MapsTo σ A A ∧ Set.InjOn σ A} with hD1
  have hD1_finite : J.Finite := by rw [hD1]; exact (LeanBridges.Functions.functions_from_finite (hH2) (hH2)).subset (fun _ hyp => hyp.1)
  set! S : Set ℤ := {m : ℤ | 0 < m ∧ (∃ F ∈ 𝒫 J, (∀ h ∈ J, ∃ σ ∈ F, ∀ x ∈ A, σ x = h x) ∧ m = (F.ncard : ℤ) + 1)} with hD2
  -- 1. lem:one-to-one-count, from D1, H2
  have s1 : (J.ncard : ℤ) = (LeanBridges.Counting.factorial (A.ncard : ℤ) : ℤ) := by exact (Parley.Proofs.Wiedijk.Derangements.OneToOneCount.one_to_one_count (A := A) hH2)
  -- 2. mun:card-nat0, from H2
  have s2 : 0 ≤ (A.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := A) hH2)
  -- 3. membership, from 1, 2
  have s3 : 0 ≤ (J.ncard : ℤ) := le_of_le_of_eq (Nat.cast_nonneg _) (s1).symm
  -- 4. mun:card-finite, from 1
  have r1092_1 : 0 ≤ (LeanBridges.Counting.factorial (A.ncard : ℤ) : ℤ) := Nat.cast_nonneg _
  have s4 : J.Finite := by exact (Parley.Items.Stdlib.Counting.mun_card_finite (X := J) (m := (LeanBridges.Counting.factorial (A.ncard : ℤ) : ℤ)) r1092_1 (by (have hyp := congrArg Int.toNat (s1); rw [Int.toNat_natCast] at hyp; rw [← Set.Finite.cast_ncard_eq ((hD1_finite : (J : Set (α → α)).Finite)), hyp])))
  -- 5. mun:subset-self X := J
  have s5 : J ⊆ J := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := J))
  -- 6. proof
  have s6 : ∀ h ∈ J, ∃ σ ∈ J, ∀ x ∈ A, σ x = h x := by
    intro h hK1
    -- 6.1. def:set-builder, from D1, K1
    have s6_1 : Set.MapsTo h A A ∧ Set.InjOn h A := by
      have hI : Set.MapsTo h A A ∧ Set.InjOn h A := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => Set.MapsTo σ A A ∧ Set.InjOn σ A)) (X := LeanBridges.Functions.functions_from A A) (u := h))).mp hK1).2)
      exact hI
    -- 6.2. proof
    have s6_2 : ∀ x ∈ A, h x = h x := by
      intro x hK2
      -- 6.2.1. mun:function-value, from K2, 6.1
      have s6_2_1 : h x ∈ A := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := A) (E := A) (f := h) (x := x) hK2 s6_1.1)
      -- 6.2.2. exhibit, from 6.2.1
      have s6_2_2 : ∃ y ∈ A, h x = y := ⟨h x, s6_2_1, rfl⟩
      -- 6.2.3. obtain y from line 6.2.2
      obtain ⟨y, s6_2_3a, s6_2_3b⟩ := s6_2_2
      -- 6.2.4. calculation
      calc h x = y := s6_2_3b
        _ = h x := s6_2_3b.symm
    -- 6.3. exhibit, from K1, 6.2
    exact ⟨h, hK1, s6_2⟩
  -- 7. mun:nat0-successor, from 3
  have s7 : 0 < (J.ncard : ℤ) + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := (J.ncard : ℤ)) s3)
  -- 8. exhibit, from 5, 6
  have s8 : ∃ F ∈ 𝒫 J, (∀ h ∈ J, ∃ σ ∈ F, ∀ x ∈ A, σ x = h x) ∧ (J.ncard : ℤ) + 1 = (F.ncard : ℤ) + 1 := ⟨J, s5, ⟨s6, rfl⟩⟩
  -- 9. def:set-builder, from D2, 7, 8
  have s9 : (J.ncard : ℤ) + 1 ∈ S := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun m : ℤ => ∃ F ∈ 𝒫 J, (∀ h ∈ J, ∃ σ ∈ F, ∀ x ∈ A, σ x = h x) ∧ m = (F.ncard : ℤ) + 1)) (X := {n : ℤ | 0 < n}) (u := (J.ncard : ℤ) + 1))).mpr ⟨s7, s8⟩
  -- 10. exhibit, from 9
  have s10 : ∃ s ∈ S, True := ⟨(J.ncard : ℤ) + 1, s9, trivial⟩
  -- 11. mun:set-builder-subset, from D2
  have s11 : S ⊆ {n : ℤ | 0 < n} := by
    simp only [hD2] at ⊢
    push_cast at ⊢
    have hI : {t : ℤ | 0 < t ∧ (∃ F ∈ 𝒫 J, (∀ h ∈ J, ∃ σ ∈ F, ∀ x ∈ A, σ x = h x) ∧ t = (F.ncard : ℤ) + 1)} ⊆ {n : ℤ | 0 < n} := by exact ((Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun m : ℤ => ∃ F ∈ 𝒫 J, (∀ h ∈ J, ∃ σ ∈ F, ∀ x ∈ A, σ x = h x) ∧ m = (F.ncard : ℤ) + 1)) (X := {n : ℤ | 0 < n})))
    exact hI
  -- 12. obtain d: axi:well-ordering, from 10, 11
  obtain ⟨d, s12a, s12b⟩ := (Parley.Items.Stdlib.Numbers.axi_well_ordering (S := S) s11 s10)
  -- 13. mun:in-subset, from 11, 12
  have s13 : 0 < d := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := S) (Y := {n : ℤ | 0 < n}) (u := d) s11 s12a)
  -- 14. obtain F: def:set-builder u := d, from D2, 12
  obtain ⟨_, F, s14a, s14b⟩ := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun m : ℤ => ∃ F ∈ 𝒫 J, (∀ h ∈ J, ∃ σ ∈ F, ∀ x ∈ A, σ x = h x) ∧ m = (F.ncard : ℤ) + 1)) (X := {n : ℤ | 0 < n}) (u := d))).mp s12a
  -- 15. def:subset, from 14
  have s15 : ∀ σ ∈ F, σ ∈ J := by exact ((Parley.Items.Stdlib.Sets.def_subset (X := F) (Y := J))).mp s14a
  -- 16. def:set-builder, from D1
  have s16 : ∀ σ ∈ J, σ ∈ LeanBridges.Functions.functions_from A A ∧ Set.MapsTo σ A A ∧ Set.InjOn σ A := by intro σ h_σ; (exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => Set.MapsTo σ A A ∧ Set.InjOn σ A)) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp h_σ)
  -- 17. proof
  have s17 : ∀ σ ∈ F, Set.MapsTo σ A A ∧ Set.InjOn σ A := by
    intro σ hK3
    -- 17.1. restate 15
    have s17_1 : σ ∈ J := by exact (s15 σ hK3)
    -- 17.2. instantiate σ := σ in line 16, from 17.1
    have s17_2 : σ ∈ LeanBridges.Functions.functions_from A A ∧ Set.MapsTo σ A A ∧ Set.InjOn σ A := by exact (s16 σ s17_1)
    -- 17.3. restate 17.2
    exact s17_2.2
  -- 18. proof
  have s18 : ∀ σ ∈ F, ∀ τ ∈ F, (∀ x ∈ A, σ x = τ x) → σ = τ := by
    intro σ hK4
    intro τ hK5
    intro hA1
    by_contra hS1
    -- 18.1. mun:remove-member, from K4, S1
    have s18_1 : σ ∈ F \ ({τ} : Set (α → α)) := ((Parley.Items.Stdlib.Sets.mun_remove_member (Y := F) (a := τ) (u := σ))).mpr ⟨hK4, hS1⟩
    -- 18.2. mun:difference-subset
    have s18_2 : F \ ({τ} : Set (α → α)) ⊆ F := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := F) (Y := ({τ} : Set (α → α))))
    -- 18.3. mun:subset-transitive, from 14, 18.2
    have s18_3 : F \ ({τ} : Set (α → α)) ⊆ J := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := F \ ({τ} : Set (α → α))) (Y := F) (Z := J) s18_2 s14a)
    -- 18.4. proof
    have s18_4 : ∀ h ∈ J, ∃ ρ ∈ F \ ({τ} : Set (α → α)), ∀ x ∈ A, ρ x = h x := by
      intro h hK6
      -- 18.4.1. instantiate h := h in line 14, from K6
      have s18_4_1 : ∃ ρ ∈ F, ∀ x ∈ A, ρ x = h x := by exact (s14b.1 h hK6)
      -- 18.4.2. obtain ρ from line 18.4.1
      obtain ⟨ρ, s18_4_2a, s18_4_2b⟩ := s18_4_1
      -- 18.4.3. axi:excluded-middle P := ρ = τ
      have s18_4_3 : ρ = τ ∨ ¬ ρ = τ := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := ρ = τ))
      -- 18.4.4. cases, from 18.4.3
      rcases s18_4_3 with hC1 | hC2
      · skip
        -- 18.4.4.1. proof
        have s18_4_4_1 : ∀ x ∈ A, σ x = h x := by
          intro x hK7
          -- 18.4.4.1.1. calculation
          have r1210_1 : Set.MapsTo τ A A ∧ Set.InjOn τ A := by exact (s17 τ hK5)
          calc σ x = τ x := by exact (hA1 x hK7)
            _ = ρ x := congrArg (fun t : α → α => t x) hC1.symm
            _ = h x := (s18_4_2b x hK7)
        -- 18.4.4.2. exhibit, from 18.1, 18.4.4.1
        exact ⟨σ, s18_1, s18_4_4_1⟩
      · skip
        -- 18.4.4.3. mun:remove-member, from C2, 18.4.2
        have s18_4_4_3 : ρ ∈ F \ ({τ} : Set (α → α)) := ((Parley.Items.Stdlib.Sets.mun_remove_member (Y := F) (a := τ) (u := ρ))).mpr ⟨s18_4_2a, hC2⟩
        -- 18.4.4.4. exhibit, from 18.4.2, 18.4.4.3
        exact ⟨ρ, s18_4_4_3, s18_4_2b⟩
    -- 18.5. mun:finite-part, from 4, 14
    have s18_5 : F.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := J) (Y := F) s4 s14a)
    -- 18.6. mun:singleton-subset, from K5
    have s18_6 : ({τ} : Set (α → α)) ⊆ F := by exact (Parley.Items.Stdlib.Sets.mun_singleton_subset (X := F) (a := τ) hK5)
    -- 18.7. mun:card-singleton
    have s18_7 : (({τ} : Set (α → α)).ncard : ℤ) = 1 := by exact (Parley.Items.Stdlib.Counting.mun_card_singleton (x := τ))
    -- 18.8. calculation
    have s18_8 : ((F \ ({τ} : Set (α → α))).ncard : ℤ) = (F.ncard : ℤ) - 1 := by
      calc ((F \ ({τ} : Set (α → α))).ncard : ℤ) = (F.ncard : ℤ) - (({τ} : Set (α → α)).ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_difference (X := F) (Y := ({τ} : Set (α → α))) s18_5 s18_6)
        _ = (F.ncard : ℤ) - 1 := by
            have e_nat : ({τ} : Set (α → α)).ncard = 1 := by exact_mod_cast s18_7
            have e_w : (({τ} : Set (α → α)).ncard : ℤ) = 1 := by have hyp := congrArg (fun x : ℕ => (x : ℤ)) e_nat; push_cast at hyp ⊢; linear_combination hyp
            exact congrArg (fun t : ℤ => (F.ncard : ℤ) - t) e_w
    -- 18.9. mun:finite-part, from 18.2, 18.5
    have s18_9 : (F \ ({τ} : Set (α → α))).Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := F) (Y := F \ ({τ} : Set (α → α))) s18_5 s18_2)
    -- 18.10. mun:card-nat0, from 18.9
    have s18_10 : 0 ≤ ((F \ ({τ} : Set (α → α))).ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := F \ ({τ} : Set (α → α))) s18_9)
    -- 18.11. mun:nat0-successor, from 18.10
    have s18_11 : 0 < ((F \ ({τ} : Set (α → α))).ncard : ℤ) + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := ((F \ ({τ} : Set (α → α))).ncard : ℤ)) s18_10)
    -- 18.12. exhibit, from 18.3, 18.4
    have s18_12 : ∃ G ∈ 𝒫 J, (∀ h ∈ J, ∃ σ ∈ G, ∀ x ∈ A, σ x = h x) ∧ ((F \ ({τ} : Set (α → α))).ncard : ℤ) + 1 = (G.ncard : ℤ) + 1 := ⟨F \ ({τ} : Set (α → α)), s18_3, ⟨s18_4, rfl⟩⟩
    -- 18.13. def:set-builder, from D2, 18.11, 18.12
    have s18_13 : ((F \ ({τ} : Set (α → α))).ncard : ℤ) + 1 ∈ S := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun m : ℤ => ∃ F ∈ 𝒫 J, (∀ h ∈ J, ∃ σ ∈ F, ∀ x ∈ A, σ x = h x) ∧ m = (F.ncard : ℤ) + 1)) (X := {n : ℤ | 0 < n}) (u := ((F \ ({τ} : Set (α → α))).ncard : ℤ) + 1))).mpr ⟨s18_11, s18_12⟩
    -- 18.14. instantiate s := |F ∖ {τ}| + 1 in line 12, from 18.13
    have s18_14 : d ≤ ((F \ ({τ} : Set (α → α))).ncard : ℤ) + 1 := by exact (s12b (((F \ ({τ} : Set (α → α))).ncard : ℤ) + 1) s18_13)
    -- 18.15. mun:card-nat0, from 18.5
    have s18_15 : 0 ≤ (F.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := F) s18_5)
    -- 18.16. restate 14
    have s18_16 : d = (F.ncard : ℤ) + 1 := by exact s14b.2
    -- 18.17. inequalities, from 18.15
    have s18_17 : (F.ncard : ℤ) - 1 + 1 < (F.ncard : ℤ) + 1 := by linarith
    -- 18.18. calculation
    have s18_18 : ((F \ ({τ} : Set (α → α))).ncard : ℤ) + 1 < d := by
      calc ((F \ ({τ} : Set (α → α))).ncard : ℤ) + 1 = (F.ncard : ℤ) - 1 + 1 := congrArg (fun t : ℤ => t + 1) s18_8
        _ < (F.ncard : ℤ) + 1 := s18_17
        _ = d := s18_16.symm
    -- 18.19. inequalities, from 18.18
    have r1276_1 : 0 < d := by exact s13
    have r1276_2 : 0 ≤ ((F \ ({τ} : Set (α → α))).ncard : ℤ) := by exact s18_10
    have s18_19 : ¬ d ≤ ((F \ ({τ} : Set (α → α))).ncard : ℤ) + 1 := by linarith only [s18_18]
    exact s18_19 s18_14
  -- 19. mun:set-builder-subset, from D1
  have s19 : J ⊆ LeanBridges.Functions.functions_from A A := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun σ : α → α => Set.MapsTo σ A A ∧ Set.InjOn σ A)) (X := LeanBridges.Functions.functions_from A A))
  -- 20. mun:subset-transitive, from 14, 19
  have s20 : F ⊆ LeanBridges.Functions.functions_from A A := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := F) (Y := J) (Z := LeanBridges.Functions.functions_from A A) s14a s19)
  -- 21. proof
  have s21 : ∀ w : α → α, Set.MapsTo w A A → Set.MapsTo w A A ∧ Set.InjOn w A → ({σ ∈ F | ∀ x ∈ A, σ x = w x}.ncard : ℤ) = 1 := by
    intro w hK8
    intro hA2
    -- 21.1. lem:function-among-the-functions
    have s21_1 : Set.MapsTo w A A := by exact (Parley.Proofs.Wiedijk.Derangements.FunctionAmongTheFunctions.function_among_the_functions (A := A) (w := w) hK8)
    -- 21.2. def:set-builder u := w, from A2, D1, 21.1
    have s21_2 : LeanBridges.Functions.heldTo w A ∈ J := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => Set.MapsTo σ A A ∧ Set.InjOn σ A)) (X := LeanBridges.Functions.functions_from A A) (u := LeanBridges.Functions.heldTo w A))).mpr ⟨by reads_held s21_1, by reads_held hA2⟩
    -- 21.3. instantiate h := w in line 14, from 21.2
    have s21_3 : ∃ ρ ∈ F, ∀ x ∈ A, ρ x = w x := by
      have hI : ∃ σ ∈ F, ∀ x ∈ A, σ x = w x := by reads_held ((s14b.1 (LeanBridges.Functions.heldTo w A) s21_2))
      exact hI
    -- 21.4. obtain ρ from line 21.3
    obtain ⟨ρ, s21_4a, s21_4b⟩ := s21_3
    set! G : Set (α → α) := {σ ∈ F | ∀ x ∈ A, σ x = w x} with hD3
    have hD3_finite : G.Finite := by rw [hD3]; exact ((s4).subset s14a).subset (fun _ hyp => hyp.1)
    -- 21.5. proof
    have s21_5 : ∀ σ ∈ G, σ ∈ ({ρ} : Set (α → α)) := by
      intro σ hK9
      -- 21.5.1. def:set-builder, from D3, K9
      have s21_5_1a : σ ∈ F := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ∀ x ∈ A, σ x = w x)) (X := F) (u := σ))).mp hK9).1
      have s21_5_1b : ∀ x ∈ A, σ x = w x := by
        have hI : ∀ x ∈ A, σ x = w x := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ∀ x ∈ A, σ x = w x)) (X := F) (u := σ))).mp hK9).2)
        exact hI
      -- 21.5.2. proof
      have s21_5_2 : ∀ x ∈ A, σ x = ρ x := by
        intro x hK10
        -- 21.5.2.1. calculation
        calc σ x = w x := (s21_5_1b x hK10)
          _ = ρ x := (s21_4b x hK10).symm
      -- 21.5.3. instantiate σ := σ, τ := ρ in line 18, from 21.4, 21.5.1, 21.5.2
      have s21_5_3 : σ = ρ := by exact (s18 σ s21_5_1a ρ s21_4a s21_5_2)
      -- 21.5.4. def:singleton, from 21.5.3
      exact ((Parley.Items.Stdlib.Sets.def_singleton (a := ρ) (x := σ))).mpr s21_5_3
    -- 21.6. def:subset, from 21.5
    have s21_6 : G ⊆ ({ρ} : Set (α → α)) := ((Parley.Items.Stdlib.Sets.def_subset (X := G) (Y := ({ρ} : Set (α → α))))).mpr s21_5
    -- 21.7. def:set-builder, from D3, 21.4
    have s21_7 : ρ ∈ G := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ∀ x ∈ A, σ x = w x)) (X := F) (u := ρ))).mpr ⟨s21_4a, s21_4b⟩
    -- 21.8. mun:singleton-subset, from 21.7
    have s21_8 : ({ρ} : Set (α → α)) ⊆ G := by exact (Parley.Items.Stdlib.Sets.mun_singleton_subset (X := G) (a := ρ) s21_7)
    -- 21.9. mun:subset-antisymmetric, from 21.6, 21.8
    have s21_9 : G = ({ρ} : Set (α → α)) := by exact (Parley.Items.Stdlib.Sets.mun_subset_antisymmetric (X := G) (Y := ({ρ} : Set (α → α))) s21_6 s21_8)
    -- 21.10. calculation
    calc ({σ ∈ F | ∀ x ∈ A, σ x = w x}.ncard : ℤ) = (G.ncard : ℤ) := by simp (disch := omega) only [hD3]
      _ = (({ρ} : Set (α → α)).ncard : ℤ) := congrArg (fun t : Set (α → α) => (t.ncard : ℤ)) s21_9
      _ = 1 := by exact (Parley.Items.Stdlib.Counting.mun_card_singleton (x := ρ))
  -- 22. lem:functions-agreeing-off-a-part, from H2, 17, 20, 21
  have s22 : ∀ Z ∈ 𝒫 A, ∀ w : α → α, Set.MapsTo w A A → Set.MapsTo w A A ∧ Set.InjOn w A → ({σ ∈ F | ∀ x ∈ A \ Z, σ x = w x}.ncard : ℤ) = (LeanBridges.Counting.factorial (Z.ncard : ℤ) : ℤ) := by exact (Parley.Proofs.Wiedijk.Derangements.FunctionsAgreeingOffAPart.functions_agreeing_off_a_part (A := A) hH2 (F := F) s20 s17 s21)
  -- 23. mun:subset-self X := A
  have s23 : A ⊆ A := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := A))
  -- 24. instantiate Z := A, w := u in line 22, from H3, 23
  have s24 : ({σ ∈ F | ∀ x ∈ A \ A, σ x = u x}.ncard : ℤ) = (LeanBridges.Counting.factorial (A.ncard : ℤ) : ℤ) := by exact (s22 A s23 u hH3.1 hH3)
  -- 25. mun:set-builder-subset
  have s25 : {σ ∈ F | ∀ x ∈ A \ A, σ x = u x} ⊆ F := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun σ : α → α => ∀ x ∈ A \ A, σ x = u x)) (X := F))
  -- 26. mun:card-subset, from 25
  have s26 : ({σ ∈ F | ∀ x ∈ A \ A, σ x = u x}.ncard : ℤ) ≤ (F.ncard : ℤ) := by (have hyp := (Parley.Items.Stdlib.Counting.mun_card_subset (A := {σ ∈ F | ∀ x ∈ A \ A, σ x = u x}) (B := F) s25); simp only [← Set.Finite.cast_ncard_eq ((((s4).subset s14a).subset s25 : ({σ ∈ F | ∀ x ∈ A \ A, σ x = u x} : Set (α → α)).Finite)), ← Set.Finite.cast_ncard_eq (((s4).subset s14a : (F : Set (α → α)).Finite))] at hyp ⊢; exact_mod_cast hyp)
  -- 27. mun:finite-part, from 4, 14
  have s27 : F.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := J) (Y := F) s4 s14a)
  -- 28. mun:card-nat0, from 27
  have s28 : 0 ≤ (F.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := F) s27)
  -- 29. calculation
  have s29 : (J.ncard : ℤ) ≤ (F.ncard : ℤ) := by
    calc (J.ncard : ℤ) = (LeanBridges.Counting.factorial (A.ncard : ℤ) : ℤ) := s1
      _ = ({σ ∈ F | ∀ x ∈ A \ A, σ x = u x}.ncard : ℤ) := s24.symm
      _ ≤ (F.ncard : ℤ) := s26
  -- 30. mun:card-difference, from 4, 14
  have s30 : ((J \ F).ncard : ℤ) = (J.ncard : ℤ) - (F.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_difference (X := J) (Y := F) s4 s14a)
  -- 31. mun:difference-subset
  have s31 : J \ F ⊆ J := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := J) (Y := F))
  -- 32. mun:finite-part, from 4, 31
  have s32 : (J \ F).Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := J) (Y := J \ F) s4 s31)
  -- 33. mun:card-nat0, from 32
  have s33 : 0 ≤ ((J \ F).ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := J \ F) s32)
  -- 34. inequalities
  have r1386_1 : 0 ≤ (J.ncard : ℤ) := by exact s3
  have r1386_2 : 0 ≤ (F.ncard : ℤ) := by exact s28
  have s34 : (J.ncard : ℤ) - (F.ncard : ℤ) ≤ 0 := by linarith only [s29]
  -- 35. substitute |J ∖ F| = |J| − |F| (line 30) into line 34
  have s35 : ((J \ F).ncard : ℤ) ≤ 0 := Eq.subst (motive := (fun t : ℤ => t ≤ 0)) s30.symm s34
  -- 36. inequalities, from 33
  have s36 : 0 ≤ ((J \ F).ncard : ℤ) := by linarith only [s33]
  -- 37. antisymmetry, from 35, 36
  have r1399_1 : 0 ≤ ((J \ F).ncard : ℤ) := by exact s33
  have s37 : ((J \ F).ncard : ℤ) = 0 := le_antisymm s35 s36
  -- 38. mun:card-zero, from 37
  have s38 : J \ F = ∅ := by exact (Parley.Items.Stdlib.Counting.mun_card_zero (X := J \ F) (by (have hyp := s37; rw [← Set.Finite.cast_ncard_eq ((s32 : (J \ F : Set (α → α)).Finite))]; exact_mod_cast hyp)))
  -- 39. mun:nothing-left-outside, from 38
  have s39 : J ⊆ F := ((Parley.Items.Stdlib.Sets.mun_nothing_left_outside (X := F) (Y := J))).mpr s38
  -- 40. lem:function-among-the-functions w := u
  have s40 : Set.MapsTo u A A := by exact (Parley.Proofs.Wiedijk.Derangements.FunctionAmongTheFunctions.function_among_the_functions (A := A) (w := u) hH3.1)
  -- 41. lem:function-among-the-functions w := v
  have s41 : Set.MapsTo v A A := by exact (Parley.Proofs.Wiedijk.Derangements.FunctionAmongTheFunctions.function_among_the_functions (A := A) (w := v) hH4.1)
  -- 42. def:set-builder, from D1, H3, 40
  have s42 : LeanBridges.Functions.heldTo u A ∈ J := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => Set.MapsTo σ A A ∧ Set.InjOn σ A)) (X := LeanBridges.Functions.functions_from A A) (u := LeanBridges.Functions.heldTo u A))).mpr ⟨by reads_held s40, by reads_held hH3⟩
  -- 43. def:set-builder u := v, from D1, H4, 41
  have s43 : LeanBridges.Functions.heldTo v A ∈ J := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => Set.MapsTo σ A A ∧ Set.InjOn σ A)) (X := LeanBridges.Functions.functions_from A A) (u := LeanBridges.Functions.heldTo v A))).mpr ⟨by reads_held s41, by reads_held hH4⟩
  -- 44. mun:in-subset, from 39, 42
  have s44 : LeanBridges.Functions.heldTo u A ∈ F := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := J) (Y := F) (u := LeanBridges.Functions.heldTo u A) s39 s42)
  -- 45. mun:in-subset, from 39, 43
  have s45 : LeanBridges.Functions.heldTo v A ∈ F := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := J) (Y := F) (u := LeanBridges.Functions.heldTo v A) s39 s43)
  -- 46. instantiate σ := u, τ := v in line 18, from H5, 44, 45
  have hI : LeanBridges.Functions.SameFunction u v A A := by reads_held ((s18 (LeanBridges.Functions.heldTo u A) s44 (LeanBridges.Functions.heldTo v A) s45 (by reads_held hH5)))
  exact hI

end Parley.Proofs.Wiedijk.Derangements.AgreeingFunctionsEqual
