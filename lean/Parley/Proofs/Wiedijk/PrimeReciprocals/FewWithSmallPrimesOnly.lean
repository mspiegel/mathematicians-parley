module

public import Functions
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Setmm.SizeOfUnion.SizeOfUnion
public import Parley.Proofs.Wiedijk.Subsets.SubsetsCount
public import Parley.Stdlib.Counting.SizeOfImage
public import Parley.Stdlib.Divisibility.SquareTimesDistinctPrimes

/-! Written from proofs/wiedijk/prime-reciprocals.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.PrimeReciprocals.FewWithSmallPrimesOnly

lemma few_with_small_primes_only (q : ℤ) (hH1 : 0 < q) (K : ℤ) (hH2 : 0 < K) :
    ({m ∈ (Set.Icc (1 : ℤ) (q ^ 2) : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K}.ncard : ℤ) ≤ q * 2 ^ K.toNat := by
  set U : ℤ → Set ℤ := fun j : ℤ => {m ∈ (Set.Icc (1 : ℤ) (q ^ 2) : Set ℤ) | ∃ Y ∈ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ), ∃ s : ℤ, s ∈ Finset.Icc 1 j ∧ m = (∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2} with hD2
  -- 1. mun:range-size
  have s1 : ((Set.Icc (1 : ℤ) K : Set ℤ).ncard : ℤ) = K := by exact (Parley.Items.Stdlib.Counting.mun_range_size (n := K) (le_of_lt hH2))
  -- 2. thm:subsets-count, from 1
  have s2 : ((𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)).ncard : ℤ) = 2 ^ K.toNat := by exact (Parley.Proofs.Wiedijk.Subsets.SubsetsCount.subsets_count (A := (Set.Icc (1 : ℤ) K : Set ℤ)) (n := K) (le_of_lt hH2) (by (have hyp := congrArg Int.toNat (s1); rw [Int.toNat_natCast] at hyp; rw [← Set.Finite.cast_ncard_eq ((Set.finite_of_ncard_ne_zero (fun h0 => by have hyp := s1; rw [h0] at hyp; exact ne_of_lt ((hH2 : 0 < K)) (by exact_mod_cast hyp)) : ((Set.Icc (1 : ℤ) K : Set ℤ) : Set ℤ).Finite)), hyp])))
  -- 3. mun:range-finite
  have s3 : (Set.Icc (1 : ℤ) K : Set ℤ).Finite := by exact (Parley.Items.Stdlib.Sums.mun_range_finite (a := (1 : ℤ)) (b := K))
  -- 4. mun:card-finite, from 2
  have s4 : (𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)).Finite := by exact (Parley.Items.Stdlib.Counting.mun_card_finite (X := 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) (m := (2 ^ K.toNat : ℤ)) (pow_nonneg (by norm_num) _) (by (have hyp := congrArg Int.toNat (s2); rw [Int.toNat_natCast] at hyp; rw [← Set.Finite.cast_ncard_eq ((Set.finite_of_ncard_ne_zero (fun h0 => by have hyp := s2; rw [h0] at hyp; exact ne_of_lt ((pow_pos (by norm_num) _ : 0 < 2 ^ K.toNat)) (by exact_mod_cast hyp)) : (𝒫 (Set.Icc (1 : ℤ) K : Set ℤ) : Set (Set ℤ)).Finite)), hyp])))
  -- 5. mun:range-in-integers
  have s5 : (Set.Icc (1 : ℤ) K : Set ℤ) ⊆ (Set.univ : Set ℤ) := by exact (Parley.Items.Stdlib.Sums.mun_range_in_integers (a := (1 : ℤ)) (b := K))
  -- 6. mun:range-finite
  have s6 : (Set.Icc (1 : ℤ) (q ^ 2) : Set ℤ).Finite := by exact (Parley.Items.Stdlib.Sums.mun_range_finite (a := (1 : ℤ)) (b := q ^ 2))
  -- 7. induction on j starting at 0
  have s7 : ∀ j : ℤ, 0 ≤ j → ((U j).ncard : ℤ) ≤ j * 2 ^ K.toNat := by
    intro j h_j
    replace h_j : 0 ≤ j := by omega
    induction j, h_j using LeanBridges.Functions.le_induction with
    | base =>
      -- 7.1. proof
      have s7_1 : ∀ m : ℤ, m ∈ Finset.Icc 1 (q ^ 2) → ¬ (∃ Y ∈ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ), ∃ s : ℤ, s ∈ Finset.Icc 1 0 ∧ m = (∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2) := by
        intro m hK1
        have hK1_bounds := Finset.mem_Icc.mp hK1
        intro (hS1 : ∃ Y ∈ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ), ∃ s : ℤ, s ∈ Finset.Icc 1 0 ∧ m = (∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2)
        -- 7.1.1. obtain Y, s from S1
        obtain ⟨Y, s7_1_1a, s, s7_1_1b, s7_1_1c⟩ := hS1
        -- 7.1.2. def:range, from 7.1.1
        have s7_1_2 : 0 < s ∧ s ≤ 0 := ⟨by exact (((Parley.Items.Stdlib.Sums.def_range (k := s) (n := (0 : ℤ)))).mp s7_1_1b).1, by exact (((Parley.Items.Stdlib.Sums.def_range (k := s) (n := (0 : ℤ)))).mp s7_1_1b).2⟩
        -- 7.1.3. inequalities, from 7.1.2
        have s7_1_3 : ¬ s ≤ 0 := by linarith only [s7_1_2.1]
        exact s7_1_3 s7_1_2.2
      -- 7.2. mun:set-builder-empty, from 7.1
      have s7_2 : {m ∈ (Set.Icc (1 : ℤ) (q ^ 2) : Set ℤ) | ∃ Y ∈ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ), ∃ s : ℤ, s ∈ Finset.Icc 1 0 ∧ m = (∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2} = ∅ := ((Parley.Items.Stdlib.Sets.mun_set_builder_empty (P := (fun m : ℤ => ∃ Y ∈ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ), ∃ s : ℤ, s ∈ Finset.Icc 1 0 ∧ m = (∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2)) (X := (Set.Icc (1 : ℤ) (q ^ 2) : Set ℤ)))).mpr (by simpa only [Finset.mem_Icc, Set.mem_Icc] using s7_1)
      -- 7.3. calculation
      have s7_3 : ((U (0 : ℤ)).ncard : ℤ) = 0 * 2 ^ K.toNat := by
        calc ((U (0 : ℤ)).ncard : ℤ) = ({m ∈ (Set.Icc (1 : ℤ) (q ^ 2) : Set ℤ) | ∃ Y ∈ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ), ∃ s : ℤ, s ∈ Finset.Icc 1 0 ∧ m = (∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2}.ncard : ℤ) := by simp (disch := omega) only [hD2]
          _ = ((∅ : Set ℤ).ncard : ℤ) := congrArg (fun t : Set ℤ => (t.ncard : ℤ)) s7_2
          _ = 0 := by exact Parley.Items.Stdlib.Counting.mun_card_empty
          _ = 0 * 2 ^ K.toNat := by ring1
      -- 7.4. inequalities
      linarith only [s7_3]
    | succ j hK2 hIH =>
      set g : Set ℤ → ℤ := fun Y : Set ℤ => (∏ᶠ y ∈ Y, (y : ℤ)) * (j + 1) ^ 2 with hD3
      -- 7.5. proof
      have s7_5 : ∀ Y ∈ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ), True := by
        intro Y hK3
        -- 7.5.1. restate K3
        have s7_5_1 : Y ⊆ (Set.Icc (1 : ℤ) K : Set ℤ) := by exact hK3
        -- 7.5.2. mun:finite-part, from 3, 7.5.1
        have s7_5_2 : Y.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := (Set.Icc (1 : ℤ) K : Set ℤ)) (Y := Y) s3 s7_5_1)
        -- 7.5.3. mun:subset-transitive, from 5, 7.5.1
        have s7_5_3 : Y ⊆ (Set.univ : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := Y) (Y := (Set.Icc (1 : ℤ) K : Set ℤ)) (Z := (Set.univ : Set ℤ)) s7_5_1 s5)
        -- 7.5.4. mun:product-integer, from 7.5.2, 7.5.3
        -- 7.5.5. membership, from D3, 7.5.4
        have r781_1 : Y ⊆ (Set.Icc (1 : ℤ) K : Set ℤ) := by exact hK3
        exact trivial
      -- 7.6. mun:function-into E := g, from 7.5
      have s7_6 : Set.MapsTo g (𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) (Set.univ : Set ℤ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := g) (X := 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) (Y := (Set.univ : Set ℤ)) (by intro x _; exact Set.mem_univ _))
      -- 7.7. mun:subset-self
      have s7_7 : 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ) ⊆ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)))
      -- 7.8. thm:size-of-image, from 4, 7.6
      have s7_8a : (g '' ((𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) ∩ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ))).Finite := by exact (Parley.Stdlib.Counting.SizeOfImage.size_of_image (X := 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) (W := (Set.univ : Set ℤ)) (f := g) (Set.mapsTo_univ _ _) s4).1
      have s7_8b : ((g '' ((𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) ∩ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ))).ncard : ℤ) ≤ ((𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)).ncard : ℤ) := by exact (Parley.Stdlib.Counting.SizeOfImage.size_of_image (X := 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) (W := (Set.univ : Set ℤ)) (f := g) (Set.mapsTo_univ _ _) s4).2
      -- 7.9. substitute |𝒫{1, …, K}| = 2ᴷ (line 2) into line 7.8
      have s7_9 : ((g '' ((𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) ∩ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ))).ncard : ℤ) ≤ 2 ^ K.toNat := by
        have e_nat : (𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)).ncard = 2 ^ K.toNat := by exact_mod_cast s2
        have e_w : ((𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)).ncard : ℤ) = 2 ^ K.toNat := by have hyp := congrArg (fun x : ℕ => (x : ℤ)) e_nat; push_cast at hyp ⊢; linear_combination hyp
        exact Eq.subst (motive := (fun t : ℤ => ((g '' ((𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) ∩ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ))).ncard : ℤ) ≤ t)) e_w s7_8b
      -- 7.10. proof
      have s7_10 : ∀ m ∈ U (j + 1), m ∈ U j ∪ g '' ((𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) ∩ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) := by
        intro m hK4
        -- 7.10.1. def:set-builder u := m, from D2, K4
        have s7_10_1 : m ∈ Finset.Icc (1 : ℤ) (q ^ 2) ∧ (∃ Y ∈ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ), ∃ s : ℤ, s ∈ Finset.Icc 1 (j + 1) ∧ m = (∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2) := ⟨by
          have hI : m ∈ Finset.Icc (1 : ℤ) (q ^ 2) := by (have hyp := ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun m : ℤ => ∃ Y ∈ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ), ∃ s : ℤ, s ∈ Finset.Icc 1 (j + 1) ∧ m = (∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2)) (X := (Set.Icc (1 : ℤ) (q ^ 2) : Set ℤ)) (u := m))).mp hK4).1); simp only [Finset.mem_Icc]; exact hyp)
          exact hI, by
          have hI : ∃ Y ∈ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ), ∃ s : ℤ, s ∈ Finset.Icc 1 (j + 1) ∧ m = (∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2 := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun m : ℤ => ∃ Y ∈ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ), ∃ s : ℤ, s ∈ Finset.Icc 1 (j + 1) ∧ m = (∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2)) (X := (Set.Icc (1 : ℤ) (q ^ 2) : Set ℤ)) (u := m))).mp hK4).2)
          exact hI⟩
        -- 7.10.2. obtain Y, s from line 7.10.1
        obtain ⟨Y, s7_10_2a, s, s7_10_2b, s7_10_2c⟩ := s7_10_1.2
        -- 7.10.3. def:range, from 7.10.2
        have s7_10_3 : 0 < s ∧ s ≤ j + 1 := ⟨by exact (((Parley.Items.Stdlib.Sums.def_range (k := s) (n := j + 1))).mp s7_10_2b).1, by exact (((Parley.Items.Stdlib.Sums.def_range (k := s) (n := j + 1))).mp s7_10_2b).2⟩
        -- 7.10.4. mun:le-cases, from 7.10.3
        have s7_10_4 : s < j + 1 ∨ s = j + 1 := by exact ((Parley.Items.Stdlib.Numbers.mun_le_cases (x := s) (y := j + 1))).mp s7_10_3.2
        -- 7.10.5. cases, from 7.10.4
        rcases s7_10_4 with hC1 | hC2
        · skip
          -- 7.10.5.1. mun:integer-step, from C1
          have s7_10_5_1 : s + 1 ≤ j + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := s) (n := j + 1) hC1)
          -- 7.10.5.2. inequalities
          have s7_10_5_2 : s ≤ j := by linarith only [s7_10_5_1]
          -- 7.10.5.3. def:range, from 7.10.5.2
          have s7_10_5_3 : s ∈ Finset.Icc (1 : ℤ) j := ((Parley.Items.Stdlib.Sums.def_range (k := s) (n := j))).mpr ⟨lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp s7_10_2b).1, s7_10_5_2⟩
          -- 7.10.5.4. exhibit, from 7.10.2, 7.10.5.3
          have s7_10_5_4 : ∃ Y ∈ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ), ∃ s : ℤ, s ∈ Finset.Icc 1 j ∧ m = (∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2 := ⟨Y, s7_10_2a, s, s7_10_5_3, s7_10_2c⟩
          -- 7.10.5.5. def:set-builder u := m, from D2, 7.10.1, 7.10.5.4
          have s7_10_5_5 : m ∈ U j := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun m : ℤ => ∃ Y ∈ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ), ∃ s : ℤ, s ∈ Finset.Icc 1 j ∧ m = (∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2)) (X := (Set.Icc (1 : ℤ) (q ^ 2) : Set ℤ)) (u := m))).mpr ⟨by simpa only [Finset.mem_Icc, Set.mem_Icc] using s7_10_1.1, s7_10_5_4⟩
          -- 7.10.5.6. mun:in-union-left, from 7.10.5.5
          exact (Parley.Items.Stdlib.Sets.mun_in_union_left (Y := U j) (Z := g '' ((𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) ∩ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ))) (u := m) s7_10_5_5)
        · skip
          -- 7.10.5.7. calculation
          have r843_1 : Y ⊆ (Set.Icc (1 : ℤ) K : Set ℤ) := by exact s7_10_2a
          have s7_10_5_7 : m = g Y := by
            calc m = (∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2 := s7_10_2c
              _ = (∏ᶠ y ∈ Y, (y : ℤ)) * (j + 1) ^ 2 := congrArg (fun t : ℤ => (∏ᶠ y ∈ Y, (y : ℤ)) * t ^ 2) hC2
              _ = g Y := by simp (disch := omega) only [hD3]
          -- 7.10.5.8. restate 7.10.2
          have s7_10_5_8 : Y ⊆ (Set.Icc (1 : ℤ) K : Set ℤ) := by exact s7_10_2a
          -- 7.10.5.9. exhibit, from 7.10.5.7, 7.10.5.8
          have s7_10_5_9 : ∃ S ∈ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ), m = g S := ⟨Y, s7_10_5_8, s7_10_5_7⟩
          -- 7.10.5.10. def:image u := m, from 7.6, 7.7, 7.10.5.9
          have s7_10_5_10 : m ∈ g '' ((𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) ∩ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) := ((Parley.Items.Stdlib.Functions.def_image (X := 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) (Y := 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) (f := g) (u := m) (W := (Set.univ : Set ℤ)) s7_7 (Set.mapsTo_univ _ _))).mpr s7_10_5_9
          -- 7.10.5.11. mun:in-union-right, from 7.10.5.10
          exact (Parley.Items.Stdlib.Sets.mun_in_union_right (Y := U j) (Z := g '' ((𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) ∩ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ))) (u := m) s7_10_5_10)
      -- 7.11. def:subset, from 7.10
      have s7_11 : U (j + 1) ⊆ U j ∪ g '' ((𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) ∩ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) := ((Parley.Items.Stdlib.Sets.def_subset (X := U (j + 1)) (Y := U j ∪ g '' ((𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) ∩ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ))))).mpr s7_10
      -- 7.12. mun:set-builder-subset, from D2
      have s7_12 : U j ⊆ (Set.Icc (1 : ℤ) (q ^ 2) : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun m : ℤ => ∃ Y ∈ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ), ∃ s : ℤ, s ∈ Finset.Icc 1 j ∧ m = (∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2)) (X := (Set.Icc (1 : ℤ) (q ^ 2) : Set ℤ)))
      -- 7.13. mun:finite-part, from 6, 7.12
      have s7_13 : (U j).Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := (Set.Icc (1 : ℤ) (q ^ 2) : Set ℤ)) (Y := U j) s6 s7_12)
      -- 7.14. inequalities, from IH, 7.9
      have r871_1 : 0 ≤ ((U j).ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := U j) s7_13)
      have r871_2 : 0 ≤ ((g '' ((𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) ∩ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ))).ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := g '' ((𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) ∩ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ))) s7_8a)
      have s7_14 : ((U j).ncard : ℤ) + ((g '' ((𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) ∩ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ))).ncard : ℤ) ≤ j * 2 ^ K.toNat + 2 ^ K.toNat := by linarith only [hIH, s7_9]
      -- 7.15. calculation
      calc ((U (j + 1)).ncard : ℤ) ≤ ((U j ∪ g '' ((𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) ∩ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ))).ncard : ℤ) := by (have hyp := (Parley.Items.Stdlib.Counting.mun_card_subset (A := U (j + 1)) (B := U j ∪ g '' ((𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) ∩ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ))) s7_11); simp only [← Set.Finite.cast_ncard_eq ((((s7_13).union (s7_8a)).subset s7_11 : (U (j + 1) : Set ℤ).Finite)), ← Set.Finite.cast_ncard_eq (((s7_13).union (s7_8a) : (U j ∪ g '' ((𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) ∩ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) : Set ℤ).Finite))] at hyp ⊢; exact_mod_cast hyp)
        _ ≤ ((U j).ncard : ℤ) + ((g '' ((𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) ∩ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ))).ncard : ℤ) := by exact (Parley.Proofs.Setmm.SizeOfUnion.SizeOfUnion.size_of_union (A := U j) (B := g '' ((𝒫 (Set.Icc (1 : ℤ) K : Set ℤ)) ∩ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ))) s7_13 s7_8a)
        _ ≤ j * 2 ^ K.toNat + 2 ^ K.toNat := s7_14
        _ = (j + 1) * 2 ^ K.toNat := by ring1
  -- 8. proof
  have s8 : ∀ m ∈ {m ∈ (Set.Icc (1 : ℤ) (q ^ 2) : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K}, m ∈ U q := by
    intro m hK5
    -- 8.1. def:set-builder u := m, from K5
    have s8_1 : m ∈ Finset.Icc (1 : ℤ) (q ^ 2) ∧ (∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K) := ⟨by
      have hI : m ∈ Finset.Icc (1 : ℤ) (q ^ 2) := by (have hyp := ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun m : ℤ => ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K)) (X := (Set.Icc (1 : ℤ) (q ^ 2) : Set ℤ)) (u := m))).mp hK5).1); simp only [Finset.mem_Icc]; exact hyp)
      exact hI, by
      have hI : ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun m : ℤ => ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K)) (X := (Set.Icc (1 : ℤ) (q ^ 2) : Set ℤ)) (u := m))).mp hK5).2)
      exact hI⟩
    -- 8.2. def:range, from 8.1
    have s8_2 : 0 < m ∧ m ≤ q ^ 2 := ⟨by exact (((Parley.Items.Stdlib.Sums.def_range (k := m) (n := q ^ 2))).mp s8_1.1).1, by exact (((Parley.Items.Stdlib.Sums.def_range (k := m) (n := q ^ 2))).mp s8_1.1).2⟩
    -- 8.3. thm:square-times-distinct-primes, from 8.2
    have s8_3 : ∃ Y ∈ 𝒫 {p ∈ (Set.Icc (1 : ℤ) m : Set ℤ) | Nat.Prime p.toNat ∧ p ∣ m}, ∃ s : ℤ, 0 < s ∧ m = (∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2 := by exact (Parley.Stdlib.Divisibility.SquareTimesDistinctPrimes.square_times_distinct_primes (n := m) s8_2.1)
    -- 8.4. obtain Y, s from line 8.3
    obtain ⟨Y, s8_4a, s, s8_4b, s8_4c⟩ := s8_3
    -- 8.5. proof
    have s8_5 : ∀ u ∈ Y, u ∈ Finset.Icc (1 : ℤ) K := by
      intro u hK6
      -- 8.5.1. mun:in-subset, from K6, 8.4
      have s8_5_1 : u ∈ {p ∈ (Set.Icc (1 : ℤ) m : Set ℤ) | Nat.Prime p.toNat ∧ p ∣ m} := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := Y) (Y := {p ∈ (Set.Icc (1 : ℤ) m : Set ℤ) | Nat.Prime p.toNat ∧ p ∣ m}) (u := u) s8_4a hK6)
      -- 8.5.2. def:set-builder, from 8.5.1
      have s8_5_2 : u ∈ Finset.Icc (1 : ℤ) m ∧ Nat.Prime u.toNat ∧ u ∣ m := ⟨by
        have hI : u ∈ Finset.Icc (1 : ℤ) m := by (have hyp := ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun p : ℤ => Nat.Prime p.toNat ∧ p ∣ m)) (X := (Set.Icc (1 : ℤ) m : Set ℤ)) (u := u))).mp s8_5_1).1); simp only [Finset.mem_Icc]; exact hyp)
        exact hI, ⟨((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun p : ℤ => Nat.Prime p.toNat ∧ p ∣ m)) (X := (Set.Icc (1 : ℤ) m : Set ℤ)) (u := u))).mp s8_5_1).2).1, ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun p : ℤ => Nat.Prime p.toNat ∧ p ∣ m)) (X := (Set.Icc (1 : ℤ) m : Set ℤ)) (u := u))).mp s8_5_1).2).2⟩⟩
      -- 8.5.3. def:range, from 8.2, 8.5.2
      have s8_5_3 : 0 < u ∧ u ≤ m := ⟨by exact (((Parley.Items.Stdlib.Sums.def_range (k := u) (n := m))).mp s8_5_2.1).1, by exact (((Parley.Items.Stdlib.Sums.def_range (k := u) (n := m))).mp s8_5_2.1).2⟩
      -- 8.5.4. instantiate p := u in line 8.1, from 8.5.2
      have s8_5_4 : u ≤ K := by exact (s8_1.2 u (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp s8_5_2.1).1) ⟨s8_5_2.2.1, s8_5_2.2.2⟩)
      -- 8.5.5. def:range, from 8.5.3, 8.5.4
      exact ((Parley.Items.Stdlib.Sums.def_range (k := u) (n := K))).mpr ⟨s8_5_3.1, s8_5_4⟩
    -- 8.6. def:subset, from 8.5
    have s8_6 : Y ⊆ (Set.Icc (1 : ℤ) K : Set ℤ) := ((Parley.Items.Stdlib.Sets.def_subset (X := Y) (Y := (Set.Icc (1 : ℤ) K : Set ℤ)))).mpr (by simpa only [Finset.mem_Icc, Set.mem_Icc] using s8_5)
    -- 8.7. mun:finite-part, from 3, 8.6
    have s8_7 : Y.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := (Set.Icc (1 : ℤ) K : Set ℤ)) (Y := Y) s3 s8_6)
    -- 8.8. mun:subset-transitive, from 5, 8.6
    have s8_8 : Y ⊆ (Set.univ : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := Y) (Y := (Set.Icc (1 : ℤ) K : Set ℤ)) (Z := (Set.univ : Set ℤ)) s8_6 s5)
    -- 8.9. mun:product-integer, from 8.7, 8.8
    -- 8.10. algebra, from 8.4
    have s8_10 : m = s ^ 2 * (∏ᶠ y ∈ Y, (y : ℤ)) := by linear_combination s8_4c
    -- 8.11. def:divides d := s², n := m, k := ∏(y ∈ Y) y, from 8.9, 8.10
    have s8_11 : s ^ 2 ∣ m := ((Parley.Items.Stdlib.Divisibility.def_divides (d := s ^ 2) (n := m))).mpr ⟨∏ᶠ y ∈ Y, (y : ℤ), s8_10⟩
    -- 8.12. mun:divides-le, from 8.2, 8.11
    have s8_12 : s ^ 2 ≤ m := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_le (e := s ^ 2) (pow_pos (s8_4b) _) (m := m) s8_2.1 s8_11)
    -- 8.13. transitivity, from 8.12, 8.2
    have s8_13 : s ^ 2 ≤ q ^ 2 := by exact le_trans s8_12 s8_2.2
    -- 8.14. mun:square-le, from 8.13
    have r943_1 : s ≥ 0 := by linarith only [s8_4b]
    have r943_2 : q ≥ 0 := by linarith only [hH1]
    have s8_14 : s ≤ q := ((Parley.Items.Stdlib.Numbers.mun_square_le (x := s) (y := q) r943_1 r943_2)).mpr s8_13
    -- 8.15. def:range, from 8.14
    have s8_15 : s ∈ Finset.Icc (1 : ℤ) q := ((Parley.Items.Stdlib.Sums.def_range (k := s) (n := q))).mpr ⟨s8_4b, s8_14⟩
    -- 8.16. exhibit, from 8.4, 8.6, 8.15
    have s8_16 : ∃ Y ∈ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ), ∃ s : ℤ, s ∈ Finset.Icc 1 q ∧ m = (∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2 := ⟨Y, s8_6, s, s8_15, s8_4c⟩
    -- 8.17. def:set-builder u := m, from D2, 8.1, 8.16
    exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun m : ℤ => ∃ Y ∈ 𝒫 (Set.Icc (1 : ℤ) K : Set ℤ), ∃ s : ℤ, s ∈ Finset.Icc 1 q ∧ m = (∏ᶠ y ∈ Y, (y : ℤ)) * s ^ 2)) (X := (Set.Icc (1 : ℤ) (q ^ 2) : Set ℤ)) (u := m))).mpr ⟨by simpa only [Finset.mem_Icc, Set.mem_Icc] using s8_1.1, s8_16⟩
  -- 9. def:subset, from 8
  have s9 : {m ∈ (Set.Icc (1 : ℤ) (q ^ 2) : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K} ⊆ U q := ((Parley.Items.Stdlib.Sets.def_subset (X := {m ∈ (Set.Icc (1 : ℤ) (q ^ 2) : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K}) (Y := U q))).mpr s8
  -- 10. instantiate j := q in line 7
  have s10 : ((U q).ncard : ℤ) ≤ q * 2 ^ K.toNat := by exact (s7 q (le_of_lt hH1))
  -- 11. calculation
  calc ({m ∈ (Set.Icc (1 : ℤ) (q ^ 2) : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K}.ncard : ℤ) ≤ ((U q).ncard : ℤ) := by (have hyp := (Parley.Items.Stdlib.Counting.mun_card_subset (A := {m ∈ (Set.Icc (1 : ℤ) (q ^ 2) : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K}) (B := U q) s9); simp only [← Set.Finite.cast_ncard_eq (((s6).subset (fun _ hyp => hyp.1) : ({m ∈ (Set.Icc (1 : ℤ) (q ^ 2) : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K} : Set ℤ).Finite)), ← Set.Finite.cast_ncard_eq (((show (U q).Finite by exact (s6).subset (fun _ hyp => hyp.1)) : (U q : Set ℤ).Finite))] at hyp ⊢; exact_mod_cast hyp)
    _ ≤ q * 2 ^ K.toNat := s10

end Parley.Proofs.Wiedijk.PrimeReciprocals.FewWithSmallPrimesOnly
