module

public import Counting
public import Functions
public import Batteries.Util.ExtendedBinder
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sets
public import Parley.Proofs.Wiedijk.Derangements.AgreeingFunctionsEqual
public import Parley.Proofs.Wiedijk.Derangements.DifferenceOfADifference
public import Parley.Proofs.Wiedijk.Derangements.FunctionAmongTheFunctions
public import Parley.Proofs.Wiedijk.Derangements.FunctionsAgreeingOffAPart

/-! Written from proofs/wiedijk/derangements.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Derangements.PermutationsFixingAPart

lemma permutations_fixing_a_part {α : Type*} [Nonempty α] (A : Set α) (hH2 : A.Finite) (S : Set α) (hH3 : S ⊆ A) :
    ({σ ∈ LeanBridges.Functions.functions_from A A | (Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)}.ncard : ℤ) = (LeanBridges.Counting.factorial ((A \ S).ncard : ℤ) : ℤ) := by
  set! J : Set (α → α) := {σ ∈ LeanBridges.Functions.functions_from A A | Set.MapsTo σ A A ∧ Set.InjOn σ A} with hD1
  have hD1_finite : J.Finite := by rw [hD1]; exact (LeanBridges.Functions.functions_from_finite (hH2) (hH2)).subset (fun _ hyp => hyp.1)
  set! i : α → α := fun x : α => x with hD2
  set! P : Set (α → α) := {σ ∈ LeanBridges.Functions.functions_from A A | (Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)} with hD3
  have hD3_finite : P.Finite := by rw [hD3]; exact (LeanBridges.Functions.functions_from_finite (hH2) (hH2)).subset (fun _ hyp => hyp.1)
  -- 1. def:set-builder, from D1
  have s1 : ∀ σ ∈ J, σ ∈ LeanBridges.Functions.functions_from A A ∧ Set.MapsTo σ A A ∧ Set.InjOn σ A := by intro σ h_σ; (exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => Set.MapsTo σ A A ∧ Set.InjOn σ A)) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp h_σ)
  -- 2. proof
  have s2 : ∀ σ ∈ J, Set.MapsTo σ A A ∧ Set.InjOn σ A := by
    intro σ hK1
    -- 2.1. restate 1
    have s2_1 : σ ∈ LeanBridges.Functions.functions_from A A ∧ Set.MapsTo σ A A ∧ Set.InjOn σ A := by exact (s1 σ hK1)
    -- 2.2. restate 2.1
    exact s2_1.2
  -- 3. mun:set-builder-subset, from D1
  have s3 : J ⊆ LeanBridges.Functions.functions_from A A := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun σ : α → α => Set.MapsTo σ A A ∧ Set.InjOn σ A)) (X := LeanBridges.Functions.functions_from A A))
  -- 4. proof
  have s4 : ∀ w : α → α, Set.MapsTo w A A → Set.MapsTo w A A ∧ Set.InjOn w A → ({σ ∈ J | ∀ x ∈ A, σ x = w x}.ncard : ℤ) = 1 := by
    intro w hK2
    intro hA1
    set! G : Set (α → α) := {σ ∈ J | ∀ x ∈ A, σ x = w x} with hD4
    have hD4_finite : G.Finite := by rw [hD4]; exact (hD1_finite).subset (fun _ hyp => hyp.1)
    -- 4.1. lem:function-among-the-functions
    have s4_1 : Set.MapsTo w A A := by exact (Parley.Proofs.Wiedijk.Derangements.FunctionAmongTheFunctions.function_among_the_functions (A := A) (w := w) hK2)
    -- 4.2. def:set-builder u := w, from A1, D1, 4.1
    have s4_2 : LeanBridges.Functions.heldTo w A ∈ J := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => Set.MapsTo σ A A ∧ Set.InjOn σ A)) (X := LeanBridges.Functions.functions_from A A) (u := LeanBridges.Functions.heldTo w A))).mpr ⟨by reads_held s4_1, by reads_held hA1⟩
    -- 4.3. proof
    have s4_3 : ∀ σ ∈ G, σ ∈ ({LeanBridges.Functions.heldTo w A} : Set (α → α)) := by
      intro σ hK3
      -- 4.3.1. def:set-builder, from D4, K3
      have s4_3_1a : σ ∈ J := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ∀ x ∈ A, σ x = w x)) (X := J) (u := σ))).mp hK3).1
      have s4_3_1b : ∀ x ∈ A, σ x = w x := by
        have hI : ∀ x ∈ A, σ x = w x := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ∀ x ∈ A, σ x = w x)) (X := J) (u := σ))).mp hK3).2)
        exact hI
      -- 4.3.2. instantiate σ := σ in line 2, from 4.3.1
      have s4_3_2 : Set.MapsTo σ A A ∧ Set.InjOn σ A := by exact (s2 σ s4_3_1a)
      -- 4.3.3. lem:agreeing-functions-equal, from A1, H2, 4.3.1, 4.3.2
      have s4_3_3 : σ = LeanBridges.Functions.heldTo w A := (LeanBridges.Functions.heldTo_self ((hK3).1).1).symm.trans (LeanBridges.Functions.heldTo_eq.mpr (Parley.Proofs.Wiedijk.Derangements.AgreeingFunctionsEqual.agreeing_functions_equal (A := A) hH2 (u := σ) s4_3_2 (v := w) hA1 s4_3_1b))
      -- 4.3.4. def:singleton, from 4.3.3
      exact ((Parley.Items.Stdlib.Sets.def_singleton (a := LeanBridges.Functions.heldTo w A) (x := σ))).mpr s4_3_3
    -- 4.4. def:subset, from 4.3
    have s4_4 : G ⊆ ({LeanBridges.Functions.heldTo w A} : Set (α → α)) := ((Parley.Items.Stdlib.Sets.def_subset (X := G) (Y := ({LeanBridges.Functions.heldTo w A} : Set (α → α))))).mpr s4_3
    -- 4.5. proof
    have s4_5 : ∀ x ∈ A, w x = w x := by
      intro x hK4
      -- 4.5.1. mun:function-value, from K4
      have s4_5_1 : w x ∈ A := by exact (Parley.Items.Stdlib.Functions.mun_function_value (D := A) (E := A) (f := w) (x := x) hK4 hK2)
      -- 4.5.2. exhibit, from 4.5.1
      have s4_5_2 : ∃ y ∈ A, w x = y := ⟨w x, s4_5_1, rfl⟩
      -- 4.5.3. obtain y from line 4.5.2
      obtain ⟨y, s4_5_3a, s4_5_3b⟩ := s4_5_2
      -- 4.5.4. calculation
      calc w x = y := s4_5_3b
        _ = w x := s4_5_3b.symm
    -- 4.6. def:set-builder u := w, from D4, 4.2, 4.5
    have s4_6 : LeanBridges.Functions.heldTo w A ∈ G := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ∀ x ∈ A, σ x = w x)) (X := J) (u := LeanBridges.Functions.heldTo w A))).mpr ⟨s4_2, by reads_held s4_5⟩
    -- 4.7. mun:singleton-subset, from 4.6
    have s4_7 : ({LeanBridges.Functions.heldTo w A} : Set (α → α)) ⊆ G := by exact (Parley.Items.Stdlib.Sets.mun_singleton_subset (X := G) (a := LeanBridges.Functions.heldTo w A) s4_6)
    -- 4.8. mun:subset-antisymmetric, from 4.4, 4.7
    have s4_8 : G = ({LeanBridges.Functions.heldTo w A} : Set (α → α)) := by exact (Parley.Items.Stdlib.Sets.mun_subset_antisymmetric (X := G) (Y := ({LeanBridges.Functions.heldTo w A} : Set (α → α))) s4_4 s4_7)
    -- 4.9. calculation
    calc ({σ ∈ J | ∀ x ∈ A, σ x = w x}.ncard : ℤ) = (G.ncard : ℤ) := by simp (disch := omega) only [hD4]
      _ = (({LeanBridges.Functions.heldTo w A} : Set (α → α)).ncard : ℤ) := congrArg (fun t : Set (α → α) => (t.ncard : ℤ)) s4_8
      _ = 1 := by exact (Parley.Items.Stdlib.Counting.mun_card_singleton (x := LeanBridges.Functions.heldTo w A))
  -- 5. lem:functions-agreeing-off-a-part, from H2, 2, 3, 4
  have s5 : ∀ Z ∈ 𝒫 A, ∀ w : α → α, Set.MapsTo w A A → Set.MapsTo w A A ∧ Set.InjOn w A → ({σ ∈ J | ∀ x ∈ A \ Z, σ x = w x}.ncard : ℤ) = (LeanBridges.Counting.factorial (Z.ncard : ℤ) : ℤ) := by exact (Parley.Proofs.Wiedijk.Derangements.FunctionsAgreeingOffAPart.functions_agreeing_off_a_part (A := A) hH2 (F := J) s3 s2 s4)
  -- 6. proof
  have s6 : ∀ x ∈ A, i x ∈ A := by
    intro x hK5
    -- 6.1. D2, from K5
    have s6_1 : i x = x := by simp (disch := omega) only [hD2]
    -- 6.2. substitute i(x) = x (line 6.1) into K5
    exact Eq.subst (motive := (fun t : α => t ∈ A)) s6_1.symm hK5
  -- 7. mun:function-into, from 6
  have s7 : Set.MapsTo i A A := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := i) (X := A) (Y := A) s6)
  -- 8. proof
  have s8 : ∀ s ∈ A, ∀ t ∈ A, i s = i t → s = t := by
    intro s hK6
    intro t hK7
    intro hA2
    -- 8.1. calculation
    have r1587_1 : s ∈ A := by exact hK6
    have r1587_2 : t ∈ A := by exact hK7
    calc s = i s := by simp (disch := omega) only [hD2]
      _ = i t := hA2
      _ = t := by simp (disch := omega) only [hD2]
  -- 9. def:one-to-one, from 7, 8
  have s9 : Set.MapsTo i A A ∧ Set.InjOn i A := ((Parley.Items.Stdlib.Functions.def_one_to_one (X := A) (Y := A) (f := i) s7)).mpr ⟨s7, s8⟩
  -- 10. mun:difference-subset
  have s10 : A \ S ⊆ A := by exact (Parley.Items.Stdlib.Sets.mun_difference_subset (X := A) (Y := S))
  -- 11. lem:difference-of-a-difference, from H3
  have s11 : A \ (A \ S) = S := by exact (Parley.Proofs.Wiedijk.Derangements.DifferenceOfADifference.difference_of_a_difference (A := A) (S := S) hH3)
  -- 12. instantiate Z := A ∖ S, w := i in line 5, from 9, 10
  have s12 : ({σ ∈ J | ∀ x ∈ A \ (A \ S), σ x = i x}.ncard : ℤ) = (LeanBridges.Counting.factorial ((A \ S).ncard : ℤ) : ℤ) := by exact (s5 (A \ S) s10 i s9.1 s9)
  -- 13. substitute A ∖ (A ∖ S) = S (line 11) into line 12
  have s13 : ({σ ∈ J | ∀ x ∈ S, σ x = i x}.ncard : ℤ) = (LeanBridges.Counting.factorial ((A \ S).ncard : ℤ) : ℤ) := Eq.subst (motive := (fun t : Set α => ({σ ∈ J | ∀ x ∈ t, σ x = i x}.ncard : ℤ) = (LeanBridges.Counting.factorial ((A \ S).ncard : ℤ) : ℤ))) s11 s12
  -- 14. proof
  have s14 : ∀ σ ∈ P, σ ∈ {σ ∈ J | ∀ x ∈ S, σ x = i x} := by
    intro σ hK8
    -- 14.1. def:set-builder, from D3, K8
    have s14_1a : σ ∈ LeanBridges.Functions.functions_from A A := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => (Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK8).1
    have s14_1b : (Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x) := ⟨((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => (Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK8).2).1, ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => (Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mp hK8).2).2⟩
    -- 14.2. def:set-builder, from D1, 14.1
    have s14_2 : σ ∈ J := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => Set.MapsTo σ A A ∧ Set.InjOn σ A)) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mpr ⟨s14_1a, s14_1b.1⟩
    -- 14.3. proof
    have s14_3 : ∀ x ∈ S, σ x = i x := by
      intro x hK9
      -- 14.3.1. mun:in-subset, from H3, K9
      have s14_3_1 : x ∈ A := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := S) (Y := A) (u := x) hH3 hK9)
      -- 14.3.2. calculation
      have r1627_1 : x ∈ A := by exact s14_3_1
      calc σ x = x := by exact (s14_1b.2 x hK9)
        _ = i x := by simp (disch := omega) only [hD2]
    -- 14.4. def:set-builder, from 14.2, 14.3
    exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ∀ x ∈ S, σ x = i x)) (X := J) (u := σ))).mpr ⟨s14_2, s14_3⟩
  -- 15. proof
  have s15 : ∀ σ ∈ {σ ∈ J | ∀ x ∈ S, σ x = i x}, σ ∈ P := by
    intro σ hK10
    -- 15.1. def:set-builder, from K10
    have s15_1a : σ ∈ J := by exact (((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ∀ x ∈ S, σ x = i x)) (X := J) (u := σ))).mp hK10).1
    have s15_1b : ∀ x ∈ S, σ x = i x := by
      have hI : ∀ x ∈ S, σ x = i x := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => ∀ x ∈ S, σ x = i x)) (X := J) (u := σ))).mp hK10).2)
      exact hI
    -- 15.2. instantiate σ := σ in line 1, from 15.1
    have s15_2 : σ ∈ LeanBridges.Functions.functions_from A A ∧ Set.MapsTo σ A A ∧ Set.InjOn σ A := by exact (s1 σ s15_1a)
    -- 15.3. proof
    have s15_3 : ∀ x ∈ S, σ x = x := by
      intro x hK11
      -- 15.3.1. mun:in-subset, from H3, K11
      have s15_3_1 : x ∈ A := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := S) (Y := A) (u := x) hH3 hK11)
      -- 15.3.2. calculation
      have r1653_1 : x ∈ A := by exact s15_3_1
      calc σ x = i x := by exact (s15_1b x hK11)
        _ = x := by simp (disch := omega) only [hD2]
    -- 15.4. join 15.2, 15.3
    have s15_4 : (Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x) := ⟨s15_2.2, s15_3⟩
    -- 15.5. def:set-builder, from D3, 15.2, 15.4
    exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun σ : α → α => (Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x))) (X := LeanBridges.Functions.functions_from A A) (u := σ))).mpr ⟨s15_2.1, s15_2.2, s15_4.2⟩
  -- 16. axi:extensionality, from 14, 15
  have s16 : P = {σ ∈ J | ∀ x ∈ S, σ x = i x} := by exact (Parley.Items.Stdlib.Sets.axi_extensionality (X := P) (Y := {σ ∈ J | ∀ x ∈ S, σ x = i x}) s14 s15)
  -- 17. calculation
  calc ({σ ∈ LeanBridges.Functions.functions_from A A | (Set.MapsTo σ A A ∧ Set.InjOn σ A) ∧ (∀ x ∈ S, σ x = x)}.ncard : ℤ) = (P.ncard : ℤ) := by simp (disch := omega) only [hD3]
    _ = ({σ ∈ J | ∀ x ∈ S, σ x = i x}.ncard : ℤ) := congrArg (fun t : Set (α → α) => (t.ncard : ℤ)) s16
    _ = (LeanBridges.Counting.factorial ((A \ S).ncard : ℤ) : ℤ) := s13

end Parley.Proofs.Wiedijk.Derangements.PermutationsFixingAPart
