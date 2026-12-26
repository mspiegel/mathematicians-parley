module

public import Counting
public import Functions
public import Sets
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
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
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.Derangements.PermutationsFixingAPart
public import Parley.Proofs.Wiedijk.Derangements.PermutationsMovingOneMore
public import Parley.Proofs.Wiedijk.Derangements.TableEnd
public import Parley.Proofs.Wiedijk.Derangements.TableStart
public import Parley.Proofs.Wiedijk.Derangements.TableStep

/-! Written from proofs/wiedijk/derangements.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Derangements.PermutationsMovingEveryMember

lemma permutations_moving_every_member {α : Type*} [Nonempty α] (A : Set α) (hH2 : A.Finite) :
    ({σ ∈ LeanBridges.Functions.functions_from A A | ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ (∅ : Set α), σ x = x)) ∧ (∀ x ∈ A, ¬ σ x = x)}.ncard : ℚ) = (LeanBridges.Counting.factorial (A.ncard : ℤ) : ℚ) * (∑ k ∈ Finset.Icc (0 : ℤ) (A.ncard : ℤ), ((-1) ^ k.toNat / (LeanBridges.Counting.factorial k : ℚ) : ℚ)) := by
  set T : ℤ → ℤ → ℤ := fun b : ℤ => fun m : ℤ => ∑ j ∈ Finset.Icc (0 : ℤ) b, ((-1) ^ j.toNat * (LeanBridges.Counting.choose b j : ℤ) * (LeanBridges.Counting.factorial (m + (b - j)) : ℤ) : ℤ) with hD1
  -- 1. proof
  have s1 : ∀ Y ∈ 𝒫 A, 0 ≤ (Y.ncard : ℤ) := by
    intro Y hK1
    -- 1.1. mun:finite-part, from H2, K1
    have s1_1 : Y.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := A) (Y := Y) hH2 hK1)
    -- 1.2. mun:card-nat0, from 1.1
    exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := Y) s1_1)
  -- 2. induction on B starting at ∅
  have r2343_1 : A.Finite := by exact hH2
  have s2 : ∀ B ∈ 𝒫 A, ∀ S ∈ 𝒫 (A \ B), ∀ r : ℤ, 0 ≤ r → (((A \ B) \ S).ncard : ℤ) = r → ({σ ∈ LeanBridges.Functions.functions_from A A | ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x)}.ncard : ℤ) = T (B.ncard : ℤ) r := by
    refine LeanBridges.Sets.subset_induction hH2 ?_ ?_
    · skip
      -- 2.1. mun:difference-empty
      have s2_1 : A \ ∅ = A := by exact (Parley.Items.Stdlib.Sets.mun_difference_empty (Y := A))
      -- 2.2. mun:empty-subset
      have s2_2 : ∅ ⊆ A := by exact (Parley.Items.Stdlib.Sets.mun_empty_subset (X := A))
      -- 2.3. instantiate Y := ∅ in line 1, from 2.2
      have s2_3 : 0 ≤ ((∅ : Set α).ncard : ℤ) := by exact (s1 (∅ : Set α) s2_2)
      -- 2.4. proof
      have r2357_1 : 0 ≤ ((∅ : Set α).ncard : ℤ) := by exact s2_3
      intro S hK2
      intro r hK3
      intro hA1
      -- 2.4.1. substitute A ∖ ∅ = A (line 2.1) into K2
      have s2_4_1 : S ⊆ A := Eq.subst (motive := (fun t : Set α => S ∈ 𝒫 t)) s2_1 hK2
      set P : Set (α → α) := {σ ∈ LeanBridges.Functions.functions_from A A | (Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)} with hD2
      have hD2_finite : P.Finite := by rw [hD2]; exact (LeanBridges.Functions.functions_from_finite (hH2) (hH2)).subset (fun _ hyp => hyp.1)
      -- 2.4.2. lem:permutations-fixing-a-part, from D2, H2, 2.4.1
      have s2_4_2 : (P.ncard : ℤ) = (LeanBridges.Counting.factorial ((A \ S).ncard : ℤ) : ℤ) := by exact (Parley.Proofs.Wiedijk.Derangements.PermutationsFixingAPart.permutations_fixing_a_part (A := A) hH2 (S := S) s2_4_1)
      set M : Set (α → α) := {σ ∈ LeanBridges.Functions.functions_from A A | ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ (∅ : Set α), ¬ σ x = x)} with hD3
      have hD3_finite : M.Finite := by rw [hD3]; exact (LeanBridges.Functions.functions_from_finite (hH2) (hH2)).subset (fun _ hyp => hyp.1)
      -- 2.4.3. proof
      have s2_4_3 : ∀ σ ∈ M, σ ∈ P := by
        intro σ hK4
        -- 2.4.3.1. def:set-builder, from D3, K4
        have s2_4_3_1a : σ ∈ LeanBridges.Functions.functions_from A A := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ (∅ : Set α), ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK4).1
        have s2_4_3_1b : ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ (∅ : Set α), ¬ σ x = x) := ⟨⟨((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ (∅ : Set α), ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK4).2).1.1, ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ (∅ : Set α), ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK4).2).1.2⟩, ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ (∅ : Set α), ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK4).2).2⟩
        -- 2.4.3.2. restate 2.4.3.1
        have s2_4_3_2 : (Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x) := ⟨s2_4_3_1b.1.1, s2_4_3_1b.1.2⟩
        -- 2.4.3.3. def:set-builder, from D2, 2.4.3.1, 2.4.3.2
        exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => (Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mpr ⟨s2_4_3_1a, s2_4_3_1b.1.1, s2_4_3_1b.1.2⟩
      -- 2.4.4. proof
      have s2_4_4 : ∀ σ ∈ P, σ ∈ M := by
        intro σ hK5
        -- 2.4.4.1. def:set-builder, from D2, K5
        have s2_4_4_1a : σ ∈ LeanBridges.Functions.functions_from A A := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => (Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK5).1
        have s2_4_4_1b : (Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x) := ⟨((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => (Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK5).2).1, ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => (Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK5).2).2⟩
        -- 2.4.4.2. proof
        have s2_4_4_2 : ∀ x ∈ (∅ : Set α), ¬ σ x = x := by
          intro x hK6
          -- 2.4.4.2.1. mun:intersection-empty
          have s2_4_4_2_1 : A ∩ ∅ = ∅ := by exact (Parley.Items.Stdlib.Sets.mun_intersection_empty (Y := A))
          -- 2.4.4.2.2. mun:in-subset, from K6, 2.2
          have s2_4_4_2_2 : x ∈ A := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := ∅) (Y := A) (u := x) s2_2 hK6)
          -- 2.4.4.2.3. mun:disjoint-member, from 2.4.4.2.1, 2.4.4.2.2
          have s2_4_4_2_3 : ¬ x ∈ (∅ : Set α) := by exact (Parley.Items.Stdlib.Sets.mun_disjoint_member (Y := A) (Z := ∅) (u := x) s2_4_4_2_1 s2_4_4_2_2)
          exact absurd hK6 s2_4_4_2_3
        -- 2.4.4.3. join 2.4.4.1, 2.4.4.2
        have s2_4_4_3 : ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ (∅ : Set α), ¬ σ x = x) := ⟨s2_4_4_1b, s2_4_4_2⟩
        -- 2.4.4.4. def:set-builder, from D3, 2.4.4.1, 2.4.4.3
        exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ (∅ : Set α), ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mpr ⟨s2_4_4_1a, ⟨s2_4_4_1b.1, s2_4_4_1b.2⟩, s2_4_4_3.2⟩
      -- 2.4.5. axi:extensionality, from 2.4.3, 2.4.4
      have s2_4_5 : M = P := by exact (Parley.Items.Stdlib.Sets.axi_extensionality (X := M) (Y := P) s2_4_3 s2_4_4)
      -- 2.4.6. substitute A ∖ ∅ = A (line 2.1) into A1
      have s2_4_6 : ((A \ S).ncard : ℤ) = r := Eq.subst (motive := (fun t : Set α => ((t \ S).ncard : ℤ) = r)) s2_1 hA1
      -- 2.4.7. lem:table-start m := r, from D1
      have s2_4_7 : T 0 r = (LeanBridges.Counting.factorial r : ℤ) := by exact (Parley.Proofs.Wiedijk.Derangements.TableStart.table_start (m := r) hK3 (T := (fun b : ℤ => (fun m : ℤ => ∑ j ∈ Finset.Icc (0 : ℤ) b, ((-1) ^ j.toNat * (LeanBridges.Counting.choose b j : ℤ) * (LeanBridges.Counting.factorial (m + (b - j)) : ℤ) : ℤ)))) (fun _ _ _ _ => rfl))
      -- 2.4.8. mun:card-empty
      have s2_4_8 : ((∅ : Set α).ncard : ℤ) = 0 := by exact (Parley.Items.Stdlib.Counting.mun_card_empty (α := α))
      -- 2.4.9. calculation
      calc ({σ ∈ LeanBridges.Functions.functions_from A A | ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ (∅ : Set α), ¬ σ x = x)}.ncard : ℤ) = (M.ncard : ℤ) := by simp (disch := omega) only [hD3]
        _ = (P.ncard : ℤ) := congrArg (fun t : Set (α → α) => (t.ncard : ℤ)) s2_4_5
        _ = (LeanBridges.Counting.factorial ((A \ S).ncard : ℤ) : ℤ) := s2_4_2
        _ = (LeanBridges.Counting.factorial r : ℤ) := congrArg (fun t : ℤ => (LeanBridges.Counting.factorial t : ℤ)) s2_4_6
        _ = T 0 r := s2_4_7.symm
        _ = T ((∅ : Set α).ncard : ℤ) r := congrArg (fun t : ℤ => T t r) s2_4_8.symm
    · intro B hK7 hIH
      intro a hK8
      -- 2.5. def:difference, from K8
      have s2_5a : a ∈ A := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := B) (u := a))).mp hK8).1
      have s2_5b : ¬ a ∈ B := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := B) (u := a))).mp hK8).2
      -- 2.6. mun:singleton-subset, from 2.5
      have s2_6 : ({a} : Set α) ⊆ A := by exact (Parley.Items.Stdlib.Sets.mun_singleton_subset (X := A) (a := a) s2_5a)
      -- 2.7. mun:union-subset, from K7, 2.6
      have s2_7 : B ∪ ({a} : Set α) ⊆ A := by exact (Parley.Items.Stdlib.Sets.mun_union_subset (X := B) (Y := ({a} : Set α)) (Z := A) hK7 s2_6)
      -- 2.8. instantiate Y := B in line 1, from K7
      have s2_8 : 0 ≤ (B.ncard : ℤ) := by exact (s1 B hK7)
      -- 2.9. instantiate Y := B ∪ {a} in line 1, from 2.7
      have s2_9 : 0 ≤ ((B ∪ ({a} : Set α)).ncard : ℤ) := by exact (s1 (B ∪ ({a} : Set α)) s2_7)
      -- 2.10. mun:finite-part, from H2, K7
      have s2_10 : B.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := A) (Y := B) hH2 hK7)
      -- 2.11. mun:card-add-one, from 2.5, 2.10
      have s2_11 : ((B ∪ ({a} : Set α)).ncard : ℤ) = (B.ncard : ℤ) + 1 := by exact (Parley.Items.Stdlib.Counting.mun_card_add_one (X := B) (a := a) s2_10 s2_5b)
      -- 2.12. proof
      have r2462_1 : 0 ≤ ((B ∪ ({a} : Set α)).ncard : ℤ) := by exact s2_9
      intro S hK9
      intro r hK10
      intro hA2
      set Q : Set α := (A \ B) \ S with hD4
      have hD4_finite : Q.Finite := by rw [hD4]; exact ((hH2).subset (fun _ hyp => hyp.1)).subset (fun _ hyp => hyp.1)
      -- 2.12.1. mun:difference-subset
      have s2_12_1 : A \ B ⊆ A := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := A) (Y := B))
      -- 2.12.2. mun:difference-subset, from D4
      have s2_12_2 : Q ⊆ A \ B := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := A \ B) (Y := S))
      -- 2.12.3. mun:subset-transitive, from 2.12.1, 2.12.2
      have s2_12_3 : Q ⊆ A := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := Q) (Y := A \ B) (Z := A) s2_12_2 s2_12_1)
      -- 2.12.4. mun:difference-subset
      have s2_12_4 : Q \ ({a} : Set α) ⊆ Q := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := Q) (Y := ({a} : Set α)))
      -- 2.12.5. mun:subset-transitive, from 2.12.3, 2.12.4
      have s2_12_5 : Q \ ({a} : Set α) ⊆ A := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := Q \ ({a} : Set α)) (Y := Q) (Z := A) s2_12_4 s2_12_3)
      -- 2.12.6. mun:finite-part, from H2, 2.12.5
      have s2_12_6 : (Q \ ({a} : Set α)).Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := A) (Y := Q \ ({a} : Set α)) hH2 s2_12_5)
      -- 2.12.7. proof
      have s2_12_7 : ∀ x ∈ S, x ∈ A ∧ ¬ x ∈ B ∪ ({a} : Set α) := by
        intro x hK11
        -- 2.12.7.1. mun:in-subset, from K9, K11
        have s2_12_7_1 : x ∈ A \ (B ∪ ({a} : Set α)) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := S) (Y := A \ (B ∪ ({a} : Set α))) (u := x) hK9 hK11)
        -- 2.12.7.2. def:difference, from 2.12.7.1
        have s2_12_7_2a : x ∈ A := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := B ∪ ({a} : Set α)) (u := x))).mp s2_12_7_1).1
        have s2_12_7_2b : ¬ x ∈ B ∪ ({a} : Set α) := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := B ∪ ({a} : Set α)) (u := x))).mp s2_12_7_1).2
        -- 2.12.7.3. restate 2.12.7.2
        exact ⟨s2_12_7_2a, s2_12_7_2b⟩
      -- 2.12.8. proof
      have s2_12_8 : ∀ x ∈ S, x ∈ A \ B := by
        intro x hK12
        -- 2.12.8.1. restate 2.12.7
        have s2_12_8_1 : x ∈ A ∧ ¬ x ∈ B ∪ ({a} : Set α) := by exact (s2_12_7 x hK12)
        -- 2.12.8.2. contradiction
        have s2_12_8_2 : ¬ x ∈ B := by
          intro hS1
          -- 2.12.8.2.1. mun:in-union-left, from S1
          have s2_12_8_2_1 : x ∈ B ∪ ({a} : Set α) := by exact (Parley.Items.Stdlib.Sets.mun_in_union_left (Y := B) (Z := ({a} : Set α)) (u := x) hS1)
          exact s2_12_8_1.2 s2_12_8_2_1
        -- 2.12.8.3. def:difference, from 2.12.8.1, 2.12.8.2
        exact ((Parley.Items.Stdlib.Sets.def_difference (Y := A) (Z := B) (u := x))).mpr ⟨s2_12_8_1.1, s2_12_8_2⟩
      -- 2.12.9. def:subset, from 2.12.8
      have s2_12_9 : S ⊆ A \ B := ((Parley.Items.Stdlib.Sets.def_subset (X := S) (Y := A \ B))).mpr s2_12_8
      -- 2.12.10. mun:subset-transitive, from 2.12.1, 2.12.9
      have s2_12_10 : S ⊆ A := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := S) (Y := A \ B) (Z := A) s2_12_9 s2_12_1)
      -- 2.12.11. mun:in-union-singleton
      have s2_12_11 : a ∈ B ∪ ({a} : Set α) := by exact (Parley.Items.Stdlib.Sets.mun_in_union_singleton (Y := B) (a := a))
      -- 2.12.12. contradiction
      have s2_12_12 : ¬ a ∈ S := by
        intro hS2
        -- 2.12.12.1. instantiate x := a in line 2.12.7, from S2
        have s2_12_12_1 : a ∈ A ∧ ¬ a ∈ B ∪ ({a} : Set α) := by exact (s2_12_7 a hS2)
        -- 2.12.12.2. restate 2.12.12.1
        have s2_12_12_2 : ¬ a ∈ B ∪ ({a} : Set α) := by exact s2_12_12_1.2
        exact s2_12_12_2 s2_12_11
      -- 2.12.13. mun:singleton-subset, from K8
      have s2_12_13 : ({a} : Set α) ⊆ A \ B := by exact (Parley.Items.Stdlib.Sets.mun_singleton_subset (X := A \ B) (a := a) hK8)
      -- 2.12.14. mun:union-subset, from 2.12.9, 2.12.13
      have s2_12_14 : S ∪ ({a} : Set α) ⊆ A \ B := by exact (Parley.Items.Stdlib.Sets.mun_union_subset (X := S) (Y := ({a} : Set α)) (Z := A \ B) s2_12_9 s2_12_13)
      -- 2.12.15. def:difference, from D4, K8, 2.12.12
      have s2_12_15 : a ∈ Q := ((Parley.Items.Stdlib.Sets.def_difference (Y := A \ B) (Z := S) (u := a))).mpr ⟨hK8, s2_12_12⟩
      -- 2.12.16. mun:remove-and-restore, from 2.12.15
      have s2_12_16 : Q \ ({a} : Set α) ∪ ({a} : Set α) = Q := by exact (Parley.Items.Stdlib.Sets.mun_remove_and_restore (Y := Q) (a := a) s2_12_15)
      -- 2.12.17. mun:not-in-difference
      have s2_12_17 : ¬ a ∈ Q \ ({a} : Set α) := by exact (Parley.Items.Stdlib.Sets.mun_not_in_difference (X := Q) (a := a))
      -- 2.12.18. calculation
      have s2_12_18 : (Q.ncard : ℤ) = ((Q \ ({a} : Set α)).ncard : ℤ) + 1 := by
        calc (Q.ncard : ℤ) = ((Q \ ({a} : Set α) ∪ ({a} : Set α)).ncard : ℤ) := congrArg (fun t : Set α => (t.ncard : ℤ)) s2_12_16.symm
          _ = ((Q \ ({a} : Set α)).ncard : ℤ) + 1 := by exact (Parley.Items.Stdlib.Counting.mun_card_add_one (X := Q \ ({a} : Set α)) (a := a) s2_12_6 s2_12_17)
      -- 2.12.19. mun:difference-by-union, from D4
      have s2_12_19 : (A \ B) \ (S ∪ ({a} : Set α)) = Q \ ({a} : Set α) := by exact (Parley.Items.Stdlib.Sets.mun_difference_by_union (X := A \ B) (Y := S) (Z := ({a} : Set α)))
      -- 2.12.20. mun:difference-by-union
      have s2_12_20 : A \ (B ∪ ({a} : Set α)) = (A \ B) \ ({a} : Set α) := by exact (Parley.Items.Stdlib.Sets.mun_difference_by_union (X := A) (Y := B) (Z := ({a} : Set α)))
      -- 2.12.21. mun:union-commutes
      have s2_12_21 : ({a} : Set α) ∪ S = S ∪ ({a} : Set α) := by exact (Parley.Items.Stdlib.Sets.mun_union_commutes (Y := ({a} : Set α)) (Z := S))
      -- 2.12.22. calculation
      have s2_12_22 : (A \ (B ∪ ({a} : Set α))) \ S = Q \ ({a} : Set α) := by
        calc (A \ (B ∪ ({a} : Set α))) \ S = ((A \ B) \ ({a} : Set α)) \ S := congrArg (fun t : Set α => t \ S) s2_12_20
          _ = (A \ B) \ (({a} : Set α) ∪ S) := by exact (Parley.Items.Stdlib.Sets.mun_difference_by_union (X := A \ B) (Y := ({a} : Set α)) (Z := S)).symm
          _ = (A \ B) \ (S ∪ ({a} : Set α)) := congrArg (fun t : Set α => (A \ B) \ t) s2_12_21
          _ = Q \ ({a} : Set α) := s2_12_19
      -- 2.12.23. substitute (A ∖ (B ∪ {a})) ∖ S = Q ∖ {a} (line 2.12.22) into A2
      have s2_12_23 : ((Q \ ({a} : Set α)).ncard : ℤ) = r := Eq.subst (motive := (fun t : Set α => (t.ncard : ℤ) = r)) s2_12_22 hA2
      -- 2.12.24. calculation
      have s2_12_24 : (((A \ B) \ S).ncard : ℤ) = r + 1 := by
        calc (((A \ B) \ S).ncard : ℤ) = (Q.ncard : ℤ) := by simp (disch := omega) only [hD4]
          _ = ((Q \ ({a} : Set α)).ncard : ℤ) + 1 := s2_12_18
          _ = r + 1 := congrArg (fun t : ℤ => t + 1) s2_12_23
      -- 2.12.25. instantiate S := S, r := r + 1 in IH, from 2.12.9, 2.12.24
      have r2583_1 : 0 ≤ (B.ncard : ℤ) := by exact s2_8
      have s2_12_25 : ({σ ∈ LeanBridges.Functions.functions_from A A | ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x)}.ncard : ℤ) = T (B.ncard : ℤ) (r + 1) := by exact (hIH S s2_12_9 (r + 1) (add_nonneg (hK10) (by norm_num)) s2_12_24)
      -- 2.12.26. calculation
      have s2_12_26 : (((A \ B) \ (S ∪ ({a} : Set α))).ncard : ℤ) = r := by
        calc (((A \ B) \ (S ∪ ({a} : Set α))).ncard : ℤ) = ((Q \ ({a} : Set α)).ncard : ℤ) := congrArg (fun t : Set α => (t.ncard : ℤ)) s2_12_19
          _ = r := s2_12_23
      -- 2.12.27. instantiate S := S ∪ {a}, r := r in IH, from 2.12.14, 2.12.26
      have r2592_1 : 0 ≤ (B.ncard : ℤ) := by exact s2_8
      have s2_12_27 : ({σ ∈ LeanBridges.Functions.functions_from A A | ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S ∪ ({a} : Set α), σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x)}.ncard : ℤ) = T (B.ncard : ℤ) r := by exact (hIH (S ∪ ({a} : Set α)) s2_12_14 r hK10 s2_12_26)
      -- 2.12.28. membership, from 2.8
      have s2_12_28 : 0 ≤ (B.ncard : ℤ) + 1 := add_nonneg (s2_8) (by norm_num)
      -- 2.12.29. lem:table-step, from D1, 2.8, 2.12.28
      have s2_12_29 : T ((B.ncard : ℤ) + 1) r = T (B.ncard : ℤ) (r + 1) - T (B.ncard : ℤ) r := by exact (Parley.Proofs.Wiedijk.Derangements.TableStep.table_step (b := (B.ncard : ℤ)) s2_8 (m := r) hK10 (T := (fun b : ℤ => (fun m : ℤ => ∑ j ∈ Finset.Icc (0 : ℤ) b, ((-1) ^ j.toNat * (LeanBridges.Counting.choose b j : ℤ) * (LeanBridges.Counting.factorial (m + (b - j)) : ℤ) : ℤ)))) (fun _ _ _ _ => rfl))
      -- 2.12.30. calculation
      have r2602_1 : 0 ≤ (B.ncard : ℤ) := by exact s2_8
      have r2602_2 : 0 ≤ ((B ∪ ({a} : Set α)).ncard : ℤ) := by exact s2_9
      calc ({σ ∈ LeanBridges.Functions.functions_from A A | ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B ∪ ({a} : Set α), ¬ σ x = x)}.ncard : ℤ) = ({σ ∈ LeanBridges.Functions.functions_from A A | ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x)}.ncard : ℤ) - ({σ ∈ LeanBridges.Functions.functions_from A A | ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S ∪ ({a} : Set α), σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x)}.ncard : ℤ) := by exact (Parley.Proofs.Wiedijk.Derangements.PermutationsMovingOneMore.permutations_moving_one_more (A := A) hH2 (B := B) hK7 (S := S) s2_12_10 (a := a) s2_5a)
        _ = T (B.ncard : ℤ) (r + 1) - ({σ ∈ LeanBridges.Functions.functions_from A A | ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S ∪ ({a} : Set α), σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x)}.ncard : ℤ) := congrArg (fun t : ℤ => t - ({σ ∈ LeanBridges.Functions.functions_from A A | ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S ∪ ({a} : Set α), σ x = x)) ∧ (∀ x ∈ B, ¬ σ x = x)}.ncard : ℤ)) s2_12_25
        _ = T (B.ncard : ℤ) (r + 1) - T (B.ncard : ℤ) r := congrArg (fun t : ℤ => T (B.ncard : ℤ) (r + 1) - t) s2_12_27
        _ = T ((B.ncard : ℤ) + 1) r := s2_12_29.symm
        _ = T ((B ∪ ({a} : Set α)).ncard : ℤ) r := congrArg (fun t : ℤ => T t r) s2_11.symm
  -- 3. mun:subset-self X := A
  have s3 : A ⊆ A := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := A))
  -- 4. mun:card-nat0, from H2
  have s4 : 0 ≤ (A.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := A) hH2)
  -- 5. mun:empty-subset
  have s5 : ∅ ⊆ A \ A := by exact (Parley.Items.Stdlib.Sets.mun_empty_subset (X := A \ A))
  -- 6. mun:difference-empty
  have s6 : (A \ A) \ ∅ = A \ A := by exact (Parley.Items.Stdlib.Sets.mun_difference_empty (Y := A \ A))
  -- 7. mun:difference-self
  have s7 : A \ A = ∅ := by exact (Parley.Items.Stdlib.Sets.mun_difference_self (Y := A))
  -- 8. calculation
  have s8 : (((A \ A) \ ∅).ncard : ℤ) = 0 := by
    calc (((A \ A) \ ∅).ncard : ℤ) = ((A \ A).ncard : ℤ) := congrArg (fun t : Set α => (t.ncard : ℤ)) s6
      _ = ((∅ : Set α).ncard : ℤ) := congrArg (fun t : Set α => (t.ncard : ℤ)) s7
      _ = 0 := by exact Parley.Items.Stdlib.Counting.mun_card_empty
  -- 9. instantiate B := A, S := ∅, r := 0 in line 2, from 3, 5, 8
  have r2633_1 : 0 ≤ (A.ncard : ℤ) := by exact s4
  have s9 : ({σ ∈ LeanBridges.Functions.functions_from A A | ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ (∅ : Set α), σ x = x)) ∧ (∀ x ∈ A, ¬ σ x = x)}.ncard : ℤ) = T (A.ncard : ℤ) 0 := by exact (s2 A s3 (∅ : Set α) s5 (0 : ℤ) (by norm_num) s8)
  -- 10. lem:table-end, from D1, 4
  have s10 : (T (A.ncard : ℤ) 0 : ℚ) = (LeanBridges.Counting.factorial (A.ncard : ℤ) : ℚ) * (∑ k ∈ Finset.Icc (0 : ℤ) (A.ncard : ℤ), ((-1) ^ k.toNat / (LeanBridges.Counting.factorial k : ℚ) : ℚ)) := by exact (Parley.Proofs.Wiedijk.Derangements.TableEnd.table_end (n := (A.ncard : ℤ)) s4 (m := (0 : ℤ)) (by norm_num) (by norm_num) (T := (fun b : ℤ => (fun m : ℤ => ∑ j ∈ Finset.Icc (0 : ℤ) b, ((-1) ^ j.toNat * (LeanBridges.Counting.choose b j : ℤ) * (LeanBridges.Counting.factorial (m + (b - j)) : ℤ) : ℤ)))) (fun _ _ _ _ => rfl))
  -- 11. transitivity, from 9, 10
  exact Eq.trans (show ({σ ∈ LeanBridges.Functions.functions_from A A | ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ (∅ : Set α), σ x = x)) ∧ (∀ x ∈ A, ¬ σ x = x)}.ncard : ℚ) = (T (A.ncard : ℤ) 0 : ℚ) by exact_mod_cast s9) s10

end Parley.Proofs.Wiedijk.Derangements.PermutationsMovingEveryMember
