module

public import Counting
public import Functions
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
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
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.Derangements.OneToOneIsOnto
public import Parley.Proofs.Wiedijk.Derangements.PermutationsMovingEveryMember

/-! Written from proofs/wiedijk/derangements.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Derangements.Derangements

theorem derangements {α : Type*} [Nonempty α] (A : Set α) (n : ℤ) (hH2 : 0 ≤ n) (hH3 : A.encard = ((n.toNat : ℕ) : ℕ∞)) :
    ({σ ∈ LeanBridges.Functions.functions_from A A | (Set.MapsTo σ A A ∧ Set.InjOn σ A ∧ Set.SurjOn σ A A) ∧ (∀ x ∈ A, ¬ σ x = x)}.ncard : ℚ) = (LeanBridges.Counting.factorial n : ℚ) * (∑ k ∈ Finset.Icc (0 : ℤ) n, ((-1) ^ k.toNat / (LeanBridges.Counting.factorial k : ℚ) : ℚ)) := by
  set! D : Set (α → α) := {σ ∈ LeanBridges.Functions.functions_from A A | (Set.MapsTo σ A A ∧ Set.InjOn σ A ∧ Set.SurjOn σ A A) ∧ (∀ x ∈ A, ¬ σ x = x)} with hD1
  have hD1_finite : D.Finite := by rw [hD1]; exact (LeanBridges.Functions.functions_from_finite (Set.finite_of_encard_eq_coe hH3) (Set.finite_of_encard_eq_coe hH3)).subset (fun _ hyp => hyp.1)
  change (D.ncard : ℚ) = (LeanBridges.Counting.factorial n : ℚ) * (∑ k ∈ Finset.Icc (0 : ℤ) n, ((-1) ^ k.toNat / (LeanBridges.Counting.factorial k : ℚ) : ℚ))
  set! M : Set (α → α) := {σ ∈ LeanBridges.Functions.functions_from A A | ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ (∅ : Set α), σ x = x)) ∧ (∀ x ∈ A, ¬ σ x = x)} with hD2
  have hD2_finite : M.Finite := by rw [hD2]; exact (LeanBridges.Functions.functions_from_finite (Set.finite_of_encard_eq_coe hH3) (Set.finite_of_encard_eq_coe hH3)).subset (fun _ hyp => hyp.1)
  -- 1. mun:card-finite, from H3
  have s1 : A.Finite := by exact (Parley.Items.Stdlib.Counting.mun_card_finite (X := A) (m := (A.ncard : ℤ)) (Nat.cast_nonneg _) (by rw [Int.toNat_natCast, Set.Finite.cast_ncard_eq ((Set.finite_of_encard_eq_coe hH3 : (A : Set α).Finite))]))
  -- 2. proof
  have s2 : ∀ σ ∈ D, σ ∈ M := by
    intro σ hK1
    -- 2.1. def:set-builder, from D1, K1
    have s2_1a : σ ∈ LeanBridges.Functions.functions_from A A := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => (Set.MapsTo σ A A ∧ Set.InjOn σ A ∧ Set.SurjOn σ A A) ∧ (∀ x ∈ A, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK1).1
    have s2_1b : (Set.MapsTo σ A A ∧ Set.InjOn σ A ∧ Set.SurjOn σ A A) ∧ (∀ x ∈ A, ¬ σ x = x) := ⟨((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => (Set.MapsTo σ A A ∧ Set.InjOn σ A ∧ Set.SurjOn σ A A) ∧ (∀ x ∈ A, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK1).2).1, ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => (Set.MapsTo σ A A ∧ Set.InjOn σ A ∧ Set.SurjOn σ A A) ∧ (∀ x ∈ A, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK1).2).2⟩
    -- 2.2. restate 2.1
    have s2_2 : Set.MapsTo σ A A ∧ Set.InjOn σ A ∧ Set.SurjOn σ A A := by exact s2_1b.1
    -- 2.3. def:one-to-one-onto, from 2.2
    have s2_3 : Set.MapsTo σ A A ∧ Set.InjOn σ A := by exact (((Parley.Items.Stdlib.Functions.def_one_to_one_onto (X := A) (Y := A) (f := σ) s2_2.1)).mp s2_2).1
    -- 2.4. proof
    have s2_4 : ∀ x ∈ (∅ : Set α), σ x = x := by
      intro x hK2
      -- 2.4.1. mun:intersection-empty
      have s2_4_1 : A ∩ ∅ = ∅ := by exact (Parley.Items.Stdlib.Sets.mun_intersection_empty (Y := A))
      -- 2.4.2. mun:empty-subset
      have s2_4_2 : ∅ ⊆ A := by exact (Parley.Items.Stdlib.Sets.mun_empty_subset (X := A))
      -- 2.4.3. mun:in-subset, from K2, 2.4.2
      have s2_4_3 : x ∈ A := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := ∅) (Y := A) (u := x) s2_4_2 hK2)
      -- 2.4.4. mun:disjoint-member, from 2.4.1, 2.4.3
      have s2_4_4 : ¬ x ∈ (∅ : Set α) := by exact (Parley.Items.Stdlib.Sets.mun_disjoint_member (Y := A) (Z := ∅) (u := x) s2_4_1 s2_4_3)
      exact absurd hK2 s2_4_4
    -- 2.5. join 2.1, 2.3, 2.4
    have s2_5 : ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ (∅ : Set α), σ x = x)) ∧ (∀ x ∈ A, ¬ σ x = x) := ⟨⟨s2_3, s2_4⟩, s2_1b.2⟩
    -- 2.6. def:set-builder, from D2, 2.1, 2.5
    exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ (∅ : Set α), σ x = x)) ∧ (∀ x ∈ A, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mpr ⟨s2_1a, ⟨s2_5.1.1, s2_5.1.2⟩, s2_1b.2⟩
  -- 3. proof
  have s3 : ∀ σ ∈ M, σ ∈ D := by
    intro σ hK3
    -- 3.1. def:set-builder, from D2, K3
    have s3_1a : σ ∈ LeanBridges.Functions.functions_from A A := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ (∅ : Set α), σ x = x)) ∧ (∀ x ∈ A, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK3).1
    have s3_1b : ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ (∅ : Set α), σ x = x)) ∧ (∀ x ∈ A, ¬ σ x = x) := ⟨⟨((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ (∅ : Set α), σ x = x)) ∧ (∀ x ∈ A, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK3).2).1.1, ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ (∅ : Set α), σ x = x)) ∧ (∀ x ∈ A, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK3).2).1.2⟩, ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ((Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ (∅ : Set α), σ x = x)) ∧ (∀ x ∈ A, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK3).2).2⟩
    -- 3.2. restate 3.1
    have s3_2 : Set.MapsTo σ A A ∧ Set.InjOn σ A := by exact s3_1b.1.1
    -- 3.3. lem:one-to-one-is-onto, from 1, 3.2
    have s3_3 : Set.MapsTo σ A A ∧ Set.InjOn σ A ∧ Set.SurjOn σ A A := by exact (Parley.Proofs.Wiedijk.Derangements.OneToOneIsOnto.one_to_one_is_onto (A := A) s1 (f := σ) s3_2)
    -- 3.4. join 3.1, 3.3
    have s3_4 : (Set.MapsTo σ A A ∧ Set.InjOn σ A ∧ Set.SurjOn σ A A) ∧ (∀ x ∈ A, ¬ σ x = x) := ⟨s3_3, s3_1b.2⟩
    -- 3.5. def:set-builder, from D1, 3.1, 3.4
    exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => (Set.MapsTo σ A A ∧ Set.InjOn σ A ∧ Set.SurjOn σ A A) ∧ (∀ x ∈ A, ¬ σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mpr ⟨s3_1a, s3_4.1, s3_1b.2⟩
  -- 4. axi:extensionality, from 2, 3
  have s4 : D = M := by exact (Parley.Items.Stdlib.Sets.axi_extensionality (X := D) (Y := M) s2 s3)
  -- 5. calculation
  calc (D.ncard : ℚ) = (M.ncard : ℚ) := congrArg (fun t : Set (α → α) => (t.ncard : ℚ)) s4
    _ = (LeanBridges.Counting.factorial (A.ncard : ℤ) : ℚ) * (∑ k ∈ Finset.Icc (0 : ℤ) (A.ncard : ℤ), ((-1) ^ k.toNat / (LeanBridges.Counting.factorial k : ℚ) : ℚ)) := by exact (Parley.Proofs.Wiedijk.Derangements.PermutationsMovingEveryMember.permutations_moving_every_member (A := A) s1)
    _ = (LeanBridges.Counting.factorial n : ℚ) * (∑ k ∈ Finset.Icc (0 : ℤ) n, ((-1) ^ k.toNat / (LeanBridges.Counting.factorial k : ℚ) : ℚ)) := congrArg (fun t : ℤ => (LeanBridges.Counting.factorial t : ℚ) * (∑ k ∈ Finset.Icc (0 : ℤ) t, ((-1) ^ k.toNat / (LeanBridges.Counting.factorial k : ℚ) : ℚ))) (by rw [Set.ncard_def, hH3, ENat.toNat_coe, Int.toNat_of_nonneg hH2])

end Parley.Proofs.Wiedijk.Derangements.Derangements
