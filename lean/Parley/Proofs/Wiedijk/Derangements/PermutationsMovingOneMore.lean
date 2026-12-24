module

public import Functions
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Sets

/-! Written from proofs/wiedijk/derangements.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Derangements.PermutationsMovingOneMore

lemma permutations_moving_one_more {α : Type*} [Nonempty α] (A : Set α) (hH2 : A.Finite) (B : Set α) (hH3 : B ⊆ A) (S : Set α) (hH4 : S ⊆ A) (a : α) (hH5 : a ∈ A) :
    ({σ ∈ LeanBridges.Functions.functions_from A A | ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B ∪ ({a} : Set α), ¬ σ x = x)}.ncard : ℤ) = ({σ ∈ LeanBridges.Functions.functions_from A A | ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x)}.ncard : ℤ) - ({σ ∈ LeanBridges.Functions.functions_from A A | ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S ∪ ({a} : Set α), σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x)}.ncard : ℤ) := by
  set N : Set (α → α) := {σ ∈ LeanBridges.Functions.functions_from A A | ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B ∪ ({a} : Set α), ¬ σ x = x)} with hD1
  have hD1_finite : N.Finite := by rw [hD1]; exact (LeanBridges.Functions.functions_from_finite (hH2) (hH2)).subset (fun _ h => h.1)
  set X : Set (α → α) := {σ ∈ LeanBridges.Functions.functions_from A A | ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x)} with hD2
  have hD2_finite : X.Finite := by rw [hD2]; exact (LeanBridges.Functions.functions_from_finite (hH2) (hH2)).subset (fun _ h => h.1)
  set Y : Set (α → α) := {σ ∈ LeanBridges.Functions.functions_from A A | ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S ∪ ({a} : Set α), σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x)} with hD3
  have hD3_finite : Y.Finite := by rw [hD3]; exact (LeanBridges.Functions.functions_from_finite (hH2) (hH2)).subset (fun _ h => h.1)
  -- 1. mun:card-nat0, from H2
  have s1 : 0 ≤ (A.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := A) hH2)
  -- 2. thm:count-functions, from H2
  have r2131_1 : 0 ≤ (A.ncard : ℤ) := by exact s1
  have s2 : ((LeanBridges.Functions.functions_from A A).ncard : ℤ) = (A.ncard : ℤ) ^ A.ncard := by exact (Parley.Items.Stdlib.Counting.thm_count_functions (X := A) (Y := A) hH2 hH2)
  -- 3. membership, from 1
  have s3 : 0 ≤ (A.ncard : ℤ) ^ A.ncard := pow_nonneg (s1) _
  -- 4. mun:card-finite, from 2, 3
  have s4 : (LeanBridges.Functions.functions_from A A).Finite := by exact (Parley.Items.Stdlib.Counting.mun_card_finite (X := LeanBridges.Functions.functions_from A A) (m := (A.ncard : ℤ) ^ A.ncard) s3 (by (have h := congrArg Int.toNat (s2); rw [Int.toNat_natCast] at h; rw [← Set.Finite.cast_ncard_eq ((LeanBridges.Functions.functions_from_finite (hH2) (hH2) : (LeanBridges.Functions.functions_from A A : Set (α → α)).Finite)), h])))
  -- 5. mun:in-union-singleton
  have s5 : a ∈ B ∪ ({a} : Set α) := by exact (Parley.Items.Stdlib.Sets.mun_in_union_singleton (Y := B) (a := a))
  -- 6. proof
  have s6 : ∀ σ ∈ Y, σ ∈ X := by
    intro σ hK1
    -- 6.1. def:set-builder, from D3, K1
    have s6_1a : σ ∈ LeanBridges.Functions.functions_from A A := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S ∪ ({a} : Set α), σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK1).1
    have s6_1b : ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S ∪ ({a} : Set α), σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x) := ⟨⟨((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S ∪ ({a} : Set α), σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK1).2).1.1, ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S ∪ ({a} : Set α), σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK1).2).1.2⟩, ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S ∪ ({a} : Set α), σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK1).2).2⟩
    -- 6.2. restate 6.1
    have s6_2 : ∀ x ∈ S ∪ ({a} : Set α), σ x = x := by exact s6_1b.1.2
    -- 6.3. proof
    have s6_3 : ∀ x ∈ S, σ x = x := by
      intro x hK2
      -- 6.3.1. mun:in-union-left, from K2
      have s6_3_1 : x ∈ S ∪ ({a} : Set α) := by exact (Parley.Items.Stdlib.Sets.mun_in_union_left (Y := S) (Z := ({a} : Set α)) (u := x) hK2)
      -- 6.3.2. instantiate x := x in line 6.2, from 6.3.1
      exact (s6_2 x s6_3_1)
    -- 6.4. join 6.1, 6.3
    have s6_4 : ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x) := ⟨⟨s6_1b.1.1, s6_3⟩, s6_1b.2⟩
    -- 6.5. def:set-builder, from D2, 6.1, 6.4
    exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mpr ⟨s6_1a, ⟨s6_1b.1.1, s6_4.1.2⟩, s6_1b.2⟩
  -- 7. def:subset, from 6
  have s7 : Y ⊆ X := ((Parley.Items.Stdlib.Sets.def_subset (X := Y) (Y := X))).mpr s6
  -- 8. proof
  have s8 : ∀ σ ∈ N, σ ∈ X \ Y := by
    intro σ hK3
    -- 8.1. def:set-builder, from D1, K3
    have s8_1a : σ ∈ LeanBridges.Functions.functions_from A A := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B ∪ ({a} : Set α), ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK3).1
    have s8_1b : ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B ∪ ({a} : Set α), ¬ σ x = x) := ⟨⟨((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B ∪ ({a} : Set α), ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK3).2).1.1, ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B ∪ ({a} : Set α), ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK3).2).1.2⟩, ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B ∪ ({a} : Set α), ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK3).2).2⟩
    -- 8.2. restate 8.1
    have s8_2 : ∀ x ∈ B ∪ ({a} : Set α), ¬ σ x = x := by exact s8_1b.2
    -- 8.3. proof
    have s8_3 : ∀ x ∈ B, ¬ σ x = x := by
      intro x hK4
      -- 8.3.1. mun:in-union-left, from K4
      have s8_3_1 : x ∈ B ∪ ({a} : Set α) := by exact (Parley.Items.Stdlib.Sets.mun_in_union_left (Y := B) (Z := ({a} : Set α)) (u := x) hK4)
      -- 8.3.2. instantiate x := x in line 8.2, from 8.3.1
      exact (s8_2 x s8_3_1)
    -- 8.4. join 8.1, 8.3
    have s8_4 : ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x) := ⟨⟨s8_1b.1.1, s8_1b.1.2⟩, s8_3⟩
    -- 8.5. def:set-builder, from D2, 8.1, 8.4
    have s8_5 : σ ∈ X := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mpr ⟨s8_1a, ⟨s8_1b.1.1, s8_1b.1.2⟩, s8_4.2⟩
    -- 8.6. instantiate x := a in line 8.2, from 5
    have s8_6 : ¬ σ a = a := by exact (s8_2 a s5)
    -- 8.7. contradiction
    have s8_7 : ¬ σ ∈ Y := by
      intro hS1
      -- 8.7.1. def:set-builder, from D3, S1
      have s8_7_1a : σ ∈ LeanBridges.Functions.functions_from A A := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S ∪ ({a} : Set α), σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hS1).1
      have s8_7_1b : ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S ∪ ({a} : Set α), σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x) := ⟨⟨((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S ∪ ({a} : Set α), σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hS1).2).1.1, ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S ∪ ({a} : Set α), σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hS1).2).1.2⟩, ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S ∪ ({a} : Set α), σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hS1).2).2⟩
      -- 8.7.2. mun:in-union-singleton
      have s8_7_2 : a ∈ S ∪ ({a} : Set α) := by exact (Parley.Items.Stdlib.Sets.mun_in_union_singleton (Y := S) (a := a))
      -- 8.7.3. restate 8.7.1
      have s8_7_3 : ∀ x ∈ S ∪ ({a} : Set α), σ x = x := by exact s8_7_1b.1.2
      -- 8.7.4. instantiate x := a in line 8.7.3, from 8.7.2
      have s8_7_4 : σ a = a := by exact (s8_7_3 a s8_7_2)
      exact s8_6 s8_7_4
    -- 8.8. def:difference, from 8.5, 8.7
    exact ((Parley.Items.Stdlib.Sets.def_difference (Y := X) (Z := Y) (u := σ))).mpr ⟨s8_5, s8_7⟩
  -- 9. proof
  have s9 : ∀ σ ∈ X \ Y, σ ∈ N := by
    intro σ hK5
    -- 9.1. def:difference, from K5
    have s9_1a : σ ∈ X := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := X) (Z := Y) (u := σ))).mp hK5).1
    have s9_1b : ¬ σ ∈ Y := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := X) (Z := Y) (u := σ))).mp hK5).2
    -- 9.2. def:set-builder, from D2, 9.1
    have s9_2a : σ ∈ LeanBridges.Functions.functions_from A A := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp s9_1a).1
    have s9_2b : ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x) := ⟨⟨((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp s9_1a).2).1.1, ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp s9_1a).2).1.2⟩, ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp s9_1a).2).2⟩
    -- 9.3. restate 9.2
    have s9_3 : ∀ x ∈ S, σ x = x := by exact s9_2b.1.2
    -- 9.4. restate 9.2
    have s9_4 : ∀ x ∈ B, ¬ σ x = x := by exact s9_2b.2
    -- 9.5. contradiction
    have s9_5 : ¬ σ a = a := by
      intro hS2
      -- 9.5.1. proof
      have s9_5_1 : ∀ x ∈ S ∪ ({a} : Set α), σ x = x := by
        intro x hK6
        -- 9.5.1.1. def:union, from K6
        have s9_5_1_1 : x ∈ S ∨ x ∈ ({a} : Set α) := by exact ((Parley.Items.Stdlib.Sets.def_union (Y := S) (Z := ({a} : Set α)) (u := x))).mp hK6
        -- 9.5.1.2. cases, from 9.5.1.1
        rcases s9_5_1_1 with hC1 | hC2
        · skip
          -- 9.5.1.2.1. instantiate x := x in line 9.3, from C1
          exact (s9_3 x hC1)
        · skip
          -- 9.5.1.2.2. def:singleton, from C2
          have s9_5_1_2_2 : x = a := by exact ((Parley.Items.Stdlib.Sets.def_singleton (a := a) (x := x))).mp hC2
          -- 9.5.1.2.3. calculation
          calc σ x = σ a := congrArg (fun t : α => σ t) s9_5_1_2_2
            _ = a := hS2
            _ = x := s9_5_1_2_2.symm
      -- 9.5.2. join 9.2, 9.5.1
      have s9_5_2 : ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S ∪ ({a} : Set α), σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x) := ⟨⟨s9_2b.1.1, s9_5_1⟩, s9_2b.2⟩
      -- 9.5.3. def:set-builder, from D3, 9.2, 9.5.2
      have s9_5_3 : σ ∈ Y := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S ∪ ({a} : Set α), σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mpr ⟨s9_2a, ⟨s9_2b.1.1, s9_5_2.1.2⟩, s9_2b.2⟩
      exact s9_1b s9_5_3
    -- 9.6. proof
    have s9_6 : ∀ x ∈ B ∪ ({a} : Set α), ¬ σ x = x := by
      intro x hK7
      -- 9.6.1. def:union, from K7
      have s9_6_1 : x ∈ B ∨ x ∈ ({a} : Set α) := by exact ((Parley.Items.Stdlib.Sets.def_union (Y := B) (Z := ({a} : Set α)) (u := x))).mp hK7
      -- 9.6.2. cases, from 9.6.1
      rcases s9_6_1 with hC3 | hC4
      · skip
        -- 9.6.2.1. instantiate x := x in line 9.4, from C3
        exact (s9_4 x hC3)
      · skip
        -- 9.6.2.2. def:singleton, from C4
        have s9_6_2_2 : x = a := by exact ((Parley.Items.Stdlib.Sets.def_singleton (a := a) (x := x))).mp hC4
        -- 9.6.2.3. substitute x = a (line 9.6.2.2) into line 9.5
        exact Eq.subst (motive := (fun t : α => ¬ σ t = t)) s9_6_2_2.symm s9_5
    -- 9.7. join 9.2, 9.6
    have s9_7 : ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B ∪ ({a} : Set α), ¬ σ x = x) := ⟨⟨s9_2b.1.1, s9_2b.1.2⟩, s9_6⟩
    -- 9.8. def:set-builder, from D1, 9.2, 9.7
    exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B ∪ ({a} : Set α), ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mpr ⟨s9_2a, ⟨s9_2b.1.1, s9_2b.1.2⟩, s9_7.2⟩
  -- 10. axi:extensionality, from 8, 9
  have s10 : N = X \ Y := by exact (Parley.Items.Stdlib.Sets.axi_extensionality (X := N) (Y := X \ Y) s8 s9)
  -- 11. mun:set-builder-subset, from D2
  have s11 : X ⊆ LeanBridges.Functions.functions_from A A := by
    simp only [hD2] at ⊢
    push_cast at ⊢
    (have h := (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A)); push_cast at h; exact h)
  -- 12. mun:finite-part, from 4, 11
  have s12 : X.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := LeanBridges.Functions.functions_from A A) (Y := X) s4 s11)
  -- 13. calculation
  calc (N.ncard : ℤ) = ((X \ Y).ncard : ℤ) := congrArg (fun t : Set (α → α) => (t.ncard : ℤ)) s10
    _ = (X.ncard : ℤ) - (Y.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_difference (X := X) (Y := Y) s12 s7)

end Parley.Proofs.Wiedijk.Derangements.PermutationsMovingOneMore
