module

public import Sets
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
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
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sets

/-! Written from corpus/stdlib/counting.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Counting.SizeOfImage

theorem size_of_image {α β : Type*} [Nonempty α] [Nonempty β] (X : Set α) (W : Set β) (f : α → β) (hH3 : Set.MapsTo f X W) (hH4 : X.Finite) :
    (f '' (X ∩ X)).Finite ∧ ((f '' (X ∩ X)).ncard : ℤ) ≤ (X.ncard : ℤ) := by
  -- 1. induction on Y starting at ∅
  have r67_1 : X.Finite := by exact hH4
  have s1 : ∀ Y ∈ 𝒫 X, (f '' (X ∩ Y)).Finite ∧ ((f '' (X ∩ Y)).ncard : ℤ) ≤ (Y.ncard : ℤ) := by
    refine LeanBridges.Sets.subset_induction hH4 ?_ ?_
    · skip
      -- 1.1. mun:empty-subset
      have s1_1 : ∅ ⊆ X := by exact (Parley.Items.Stdlib.Sets.mun_empty_subset (X := X))
      -- 1.2. proof
      have s1_2 : ∀ u ∈ f '' (X ∩ ∅), u ∈ (∅ : Set β) := by
        intro u hK1
        -- 1.2.1. obtain s: def:image Y := ∅, from K1, 1.1
        obtain ⟨s, s1_2_1a, s1_2_1b⟩ := ((Parley.Items.Stdlib.Functions.def_image (X := X) (Y := ∅) (f := f) (u := u) (W := Set.univ) s1_1 (Set.mapsTo_univ _ _))).mp hK1
        -- 1.2.2. inspection
        have s1_2_2 : ¬ s ∈ (∅ : Set α) := Set.notMem_empty _
        exact absurd s1_2_1a s1_2_2
      -- 1.3. def:subset, from 1.2
      have s1_3 : f '' (X ∩ ∅) ⊆ ∅ := ((Parley.Items.Stdlib.Sets.def_subset (X := f '' (X ∩ ∅)) (Y := ∅))).mpr s1_2
      -- 1.4. mun:subset-empty, from 1.3
      have s1_4 : f '' (X ∩ ∅) = ∅ := by exact ((Parley.Items.Stdlib.Sets.mun_subset_empty (Y := f '' (X ∩ ∅)))).mp s1_3
      -- 1.5. mun:card-empty
      have s1_5 : ((∅ : Set α).ncard : ℤ) = 0 := by exact (Parley.Items.Stdlib.Counting.mun_card_empty (α := α))
      -- 1.6. mun:card-finite m := 0, from 1.5
      have s1_6 : (∅ : Set α).Finite := by exact (Parley.Items.Stdlib.Counting.mun_card_finite (X := ∅) (m := (0 : ℤ)) (by norm_num) (by (have hyp := s1_5; rw [← Set.Finite.cast_ncard_eq ((hH4).subset s1_1)]; exact_mod_cast hyp)))
      -- 1.7. substitute f[∅] = ∅ (line 1.4) into line 1.6
      have s1_7 : (f '' (X ∩ ∅)).Finite := Eq.subst (motive := (fun t : Set β => t.Finite)) s1_4.symm Set.finite_empty
      -- 1.8. substitute f[∅] = ∅ (line 1.4)
      have s1_8 : ((f '' (X ∩ ∅)).ncard : ℤ) = ((∅ : Set α).ncard : ℤ) := by simpa only [Set.ncard_empty] using congrArg (fun t : Set β => (t.ncard : ℤ)) s1_4
      -- 1.9. inequalities
      have r103_1 : 0 ≤ ((∅ : Set α).ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := ∅) s1_6)
      have s1_9 : ((f '' (X ∩ ∅)).ncard : ℤ) ≤ ((∅ : Set α).ncard : ℤ) := by linarith only [s1_8]
      -- 1.10. join 1.7, 1.9
      exact ⟨s1_7, s1_9⟩
    · intro Y hK hIH
      intro a hK2
      -- 1.11. def:difference, from K2
      have s1_11a : a ∈ X := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := X) (Z := Y) (u := a))).mp hK2).1
      have s1_11b : ¬ a ∈ Y := by exact (((Parley.Items.Stdlib.Sets.def_difference (Y := X) (Z := Y) (u := a))).mp hK2).2
      -- 1.12. mun:singleton-subset, from 1.11
      have s1_12 : ({a} : Set α) ⊆ X := by exact (Parley.Items.Stdlib.Sets.mun_singleton_subset (X := X) (a := a) s1_11a)
      -- 1.13. mun:union-subset, from K, 1.12
      have s1_13 : Y ∪ ({a} : Set α) ⊆ X := by exact (Parley.Items.Stdlib.Sets.mun_union_subset (X := Y) (Y := ({a} : Set α)) (Z := X) hK s1_12)
      -- 1.14. proof
      have s1_14 : ∀ u ∈ f '' (X ∩ (Y ∪ ({a} : Set α))), u ∈ f '' (X ∩ Y) ∪ ({f a} : Set β) := by
        intro u hK3
        -- 1.14.1. obtain s: def:image Y := Y ∪ {a}, from K3, 1.13
        obtain ⟨s, s1_14_1a, s1_14_1b⟩ := ((Parley.Items.Stdlib.Functions.def_image (X := X) (Y := Y ∪ ({a} : Set α)) (f := f) (u := u) (W := Set.univ) s1_13 (Set.mapsTo_univ _ _))).mp hK3
        -- 1.14.2. def:union, from 1.14.1
        have s1_14_2 : s ∈ Y ∨ s ∈ ({a} : Set α) := by exact ((Parley.Items.Stdlib.Sets.def_union (Y := Y) (Z := ({a} : Set α)) (u := s))).mp s1_14_1a
        -- 1.14.3. cases, from 1.14.2
        rcases s1_14_2 with hC1 | hC2
        · skip
          -- 1.14.3.1. def:image, from C1, K, 1.14.1
          have s1_14_3_1 : u ∈ f '' (X ∩ Y) := ((Parley.Items.Stdlib.Functions.def_image (X := X) (Y := Y) (f := f) (u := u) (W := W) hK hH3)).mpr ⟨s, hC1, s1_14_1b⟩
          -- 1.14.3.2. mun:in-union-left, from 1.14.3.1
          exact (Parley.Items.Stdlib.Sets.mun_in_union_left (Y := f '' (X ∩ Y)) (Z := ({f a} : Set β)) (u := u) s1_14_3_1)
        · skip
          -- 1.14.3.3. def:singleton, from C2
          have s1_14_3_3 : s = a := by exact ((Parley.Items.Stdlib.Sets.def_singleton (a := a) (x := s))).mp hC2
          -- 1.14.3.4. substitute s = a (line 1.14.3.3) into line 1.14.1
          have s1_14_3_4 : u = f a := Eq.subst (motive := (fun t : α => u = f t)) s1_14_3_3 s1_14_1b
          -- 1.14.3.5. def:singleton, from 1.14.3.4
          have s1_14_3_5 : u ∈ ({f a} : Set β) := ((Parley.Items.Stdlib.Sets.def_singleton (a := f a) (x := u))).mpr s1_14_3_4
          -- 1.14.3.6. mun:in-union-right, from 1.14.3.5
          exact (Parley.Items.Stdlib.Sets.mun_in_union_right (Y := f '' (X ∩ Y)) (Z := ({f a} : Set β)) (u := u) s1_14_3_5)
      -- 1.15. def:subset, from 1.14
      have s1_15 : f '' (X ∩ (Y ∪ ({a} : Set α))) ⊆ f '' (X ∩ Y) ∪ ({f a} : Set β) := ((Parley.Items.Stdlib.Sets.def_subset (X := f '' (X ∩ (Y ∪ ({a} : Set α)))) (Y := f '' (X ∩ Y) ∪ ({f a} : Set β)))).mpr s1_14
      -- 1.16. mun:card-singleton
      have s1_16 : (({f a} : Set β).ncard : ℤ) = 1 := by exact (Parley.Items.Stdlib.Counting.mun_card_singleton (x := f a))
      -- 1.17. mun:card-finite, from 1.16
      have s1_17 : ({f a} : Set β).Finite := by exact (Parley.Items.Stdlib.Counting.mun_card_finite (X := ({f a} : Set β)) (m := (({f a} : Set β).ncard : ℤ)) (Nat.cast_nonneg _) (by rw [Int.toNat_natCast, Set.Finite.cast_ncard_eq ((Set.finite_of_ncard_ne_zero (fun h0 => by have hyp := s1_16; rw [h0] at hyp; exact ne_of_lt ((by norm_num : 0 < 1)) (by exact_mod_cast hyp)) : (({f a} : Set β) : Set β).Finite))]))
      -- 1.18. restate IH
      have s1_18a : (f '' (X ∩ Y)).Finite := by exact hIH.1
      have s1_18b : ((f '' (X ∩ Y)).ncard : ℤ) ≤ (Y.ncard : ℤ) := by exact hIH.2
      -- 1.19. mun:union-finite, from 1.17, 1.18
      have s1_19 : (f '' (X ∩ Y) ∪ ({f a} : Set β)).Finite := by exact (Parley.Items.Stdlib.Counting.mun_union_finite (X := f '' (X ∩ Y)) (Y := ({f a} : Set β)) s1_18a s1_17)
      -- 1.20. mun:finite-part, from 1.15, 1.19
      have s1_20 : (f '' (X ∩ (Y ∪ ({a} : Set α)))).Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := f '' (X ∩ Y) ∪ ({f a} : Set β)) (Y := f '' (X ∩ (Y ∪ ({a} : Set α)))) s1_19 s1_15)
      -- 1.21. mun:finite-part, from H4, K
      have s1_21 : Y.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := X) (Y := Y) hH4 hK)
      -- 1.22. mun:card-nat0, from 1.18
      have s1_22 : 0 ≤ ((f '' (X ∩ Y)).ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := f '' (X ∩ Y)) s1_18a)
      -- 1.23. axi:excluded-middle P := f(a) ∈ f[Y]
      have s1_23 : f a ∈ f '' (X ∩ Y) ∨ ¬ f a ∈ f '' (X ∩ Y) := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := f a ∈ f '' (X ∩ Y)))
      -- 1.24. cases, from 1.23
      have s1_24 : ((f '' (X ∩ Y) ∪ ({f a} : Set β)).ncard : ℤ) ≤ ((f '' (X ∩ Y)).ncard : ℤ) + 1 := by
        rcases s1_23 with hC3 | hC4
        · skip
          -- 1.24.1. mun:singleton-subset, from C3
          have s1_24_1 : ({f a} : Set β) ⊆ f '' (X ∩ Y) := by exact (Parley.Items.Stdlib.Sets.mun_singleton_subset (X := f '' (X ∩ Y)) (a := f a) hC3)
          -- 1.24.2. mun:subset-self
          have s1_24_2 : f '' (X ∩ Y) ⊆ f '' (X ∩ Y) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := f '' (X ∩ Y)))
          -- 1.24.3. mun:union-subset, from 1.24.1, 1.24.2
          have s1_24_3 : f '' (X ∩ Y) ∪ ({f a} : Set β) ⊆ f '' (X ∩ Y) := by exact (Parley.Items.Stdlib.Sets.mun_union_subset (X := f '' (X ∩ Y)) (Y := ({f a} : Set β)) (Z := f '' (X ∩ Y)) s1_24_2 s1_24_1)
          -- 1.24.4. inequalities
          have r206_1 : 0 ≤ ((f '' (X ∩ Y)).ncard : ℤ) := by exact s1_22
          have s1_24_4 : ((f '' (X ∩ Y)).ncard : ℤ) ≤ ((f '' (X ∩ Y)).ncard : ℤ) + 1 := by linarith
          -- 1.24.5. calculation
          calc ((f '' (X ∩ Y) ∪ ({f a} : Set β)).ncard : ℤ) ≤ ((f '' (X ∩ Y)).ncard : ℤ) := by (have hyp := (Parley.Items.Stdlib.Counting.mun_card_subset (A := f '' (X ∩ Y) ∪ ({f a} : Set β)) (B := f '' (X ∩ Y)) s1_24_3); simp only [← Set.Finite.cast_ncard_eq ((s1_19 : (f '' (X ∩ Y) ∪ ({f a} : Set β) : Set β).Finite)), ← Set.Finite.cast_ncard_eq ((s1_18a : (f '' (X ∩ Y) : Set β).Finite))] at hyp ⊢; exact_mod_cast hyp)
            _ ≤ ((f '' (X ∩ Y)).ncard : ℤ) + 1 := s1_24_4
        · skip
          -- 1.24.6. mun:card-add-one, from C4, 1.18
          have s1_24_6 : ((f '' (X ∩ Y) ∪ ({f a} : Set β)).ncard : ℤ) = ((f '' (X ∩ Y)).ncard : ℤ) + 1 := by exact (Parley.Items.Stdlib.Counting.mun_card_add_one (X := f '' (X ∩ Y)) (a := f a) s1_18a hC4)
          -- 1.24.7. inequalities
          have r222_1 : 0 ≤ ((f '' (X ∩ Y)).ncard : ℤ) := by exact s1_22
          linarith only [s1_24_6]
      -- 1.25. inequalities
      have r228_1 : 0 ≤ ((f '' (X ∩ Y)).ncard : ℤ) := by exact s1_22
      have r228_2 : 0 ≤ (Y.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := Y) s1_21)
      have s1_25 : ((f '' (X ∩ Y)).ncard : ℤ) + 1 ≤ (Y.ncard : ℤ) + 1 := by linarith only [s1_18b]
      -- 1.26. calculation
      have s1_26 : ((f '' (X ∩ (Y ∪ ({a} : Set α)))).ncard : ℤ) ≤ ((Y ∪ ({a} : Set α)).ncard : ℤ) := by
        calc ((f '' (X ∩ (Y ∪ ({a} : Set α)))).ncard : ℤ) ≤ ((f '' (X ∩ Y) ∪ ({f a} : Set β)).ncard : ℤ) := by (have hyp := (Parley.Items.Stdlib.Counting.mun_card_subset (A := f '' (X ∩ (Y ∪ ({a} : Set α)))) (B := f '' (X ∩ Y) ∪ ({f a} : Set β)) s1_15); simp only [← Set.Finite.cast_ncard_eq ((s1_20 : (f '' (X ∩ (Y ∪ ({a} : Set α))) : Set β).Finite)), ← Set.Finite.cast_ncard_eq ((s1_19 : (f '' (X ∩ Y) ∪ ({f a} : Set β) : Set β).Finite))] at hyp ⊢; exact_mod_cast hyp)
          _ ≤ ((f '' (X ∩ Y)).ncard : ℤ) + 1 := s1_24
          _ ≤ (Y.ncard : ℤ) + 1 := s1_25
          _ = ((Y ∪ ({a} : Set α)).ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_add_one (X := Y) (a := a) s1_21 s1_11b).symm
      -- 1.27. join 1.20, 1.26
      exact ⟨s1_20, s1_26⟩
  -- 2. mun:subset-self
  have s2 : X ⊆ X := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := X))
  -- 3. instantiate Y := X in line 1, from 2
  have s3a : (f '' (X ∩ X)).Finite := by exact (s1 X s2).1
  have s3b : ((f '' (X ∩ X)).ncard : ℤ) ≤ (X.ncard : ℤ) := by exact (s1 X s2).2
  exact ⟨s3a, s3b⟩

end Parley.Stdlib.Counting.SizeOfImage
