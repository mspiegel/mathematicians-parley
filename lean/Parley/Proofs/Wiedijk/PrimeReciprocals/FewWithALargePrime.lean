module

public import Functions
public import Sums
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Field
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
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Setmm.SizeOfUnion.SizeOfUnion
public import Parley.Proofs.Wiedijk.PrimeReciprocals.NextIsNotPrime
public import Parley.Proofs.Wiedijk.PrimeReciprocals.NextIsPrime
public import Parley.Proofs.Wiedijk.PrimeReciprocals.ReciprocalSumGrows
public import Parley.Stdlib.Divisibility.CountOfMultiples

/-! Written from proofs/wiedijk/prime-reciprocals.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.PrimeReciprocals.FewWithALargePrime

lemma few_with_a_large_prime (x : ℤ) (hH1 : 0 < x) (K : ℤ) (hH2 : 0 < K) (A : ℤ → Set ℤ) (hD2 : ∀ j : ℤ, 0 ≤ j → A j = {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + j) ∧ (Nat.Prime p.toNat ∧ p ∣ m)}) :
    (∀ j : ℤ, 0 ≤ j → ((A j).ncard : ℚ) ≤ (x : ℚ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)))) := by
  -- 1. mun:nat-plus-nat0
  have s1 : ∀ j : ℤ, 0 ≤ j → 0 < K + j := by intro j h_j; (exact (Parley.Items.Stdlib.Numbers.mun_nat_plus_nat0 (a := K) hH2 (b := j) h_j))
  -- 2. lem:reciprocal-sum-grows n := K
  have s2 : (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) ≤ (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) := by exact (Parley.Proofs.Wiedijk.PrimeReciprocals.ReciprocalSumGrows.reciprocal_sum_grows (n := K) hH2).2
  -- 3. induction on j starting at 0
  intro j h_j
  replace h_j : 0 ≤ j := by omega
  induction j, h_j using LeanBridges.Functions.le_induction with
  | base =>
    -- 3.1. proof
    have s3_1 : ∀ m : ℤ, m ∈ Finset.Icc 1 x → ¬ (∃ p : ℤ, p ∈ Finset.Icc (K + 1) K ∧ (Nat.Prime p.toNat ∧ p ∣ m)) := by
      intro m hK1
      have hK1_bounds := Finset.mem_Icc.mp hK1
      intro hS1
      -- 3.1.1. obtain p from S1
      obtain ⟨p, s3_1_1a, s3_1_1b⟩ := hS1
      -- 3.1.2. mun:range-bounds, from 3.1.1
      have s3_1_2a : K + 1 ≤ p := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_1 (a := K + 1) (b := K) (k := p) s3_1_1a)
      have s3_1_2b : p ≤ K := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := K + 1) (b := K) (k := p) s3_1_1a)
      -- 3.1.3. inequalities, from 3.1.2
      have s3_1_3 : ¬ p ≤ K := by linarith only [s3_1_2a]
      exact s3_1_3 s3_1_2b
    -- 3.2. mun:set-builder-empty, from 3.1
    have s3_2 : {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) K ∧ (Nat.Prime p.toNat ∧ p ∣ m)} = ∅ := ((Parley.Items.Stdlib.Sets.mun_set_builder_empty (P := (fun m : ℤ => ∃ p : ℤ, p ∈ Finset.Icc (K + 1) K ∧ (Nat.Prime p.toNat ∧ p ∣ m))) (X := (Set.Icc (1 : ℤ) x : Set ℤ)))).mpr (by simpa only [Finset.mem_Icc, Set.mem_Icc] using s3_1)
    -- 3.3. calculation
    have s3_3 : ((A (0 : ℤ)).ncard : ℚ) = (x : ℚ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + 0) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ))) := by
      calc ((A (0 : ℤ)).ncard : ℚ) = ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) K ∧ (Nat.Prime p.toNat ∧ p ∣ m)}.ncard : ℚ) := by simp (disch := omega) only [hD2, add_zero]
        _ = ((∅ : Set ℤ).ncard : ℚ) := congrArg (fun t : Set ℤ => (t.ncard : ℚ)) s3_2
        _ = 0 := by exact_mod_cast Parley.Items.Stdlib.Counting.mun_card_empty
        _ = (x : ℚ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + 0) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ))) := by
            refine (show 0 = (x : ℚ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + 0) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ))) ↔ 0 = (x : ℚ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ))) by simp only [add_zero]).mpr ?_
            field
    -- 3.4. inequalities
    refine (show ((A (0 : ℤ)).ncard : ℚ) ≤ (x : ℚ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + 0) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ))) ↔ ((A (0 : ℤ)).ncard : ℚ) ≤ (x : ℚ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ))) by simp only [add_zero]).mpr ?_
    linarith only [(show ((A (0 : ℤ)).ncard : ℚ) = (x : ℚ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ))) by simpa only [add_zero] using s3_3)]
  | succ j hK2 hIH =>
    -- 3.5. instantiate j := j in line 1
    have s3_5 : 0 < K + j := by exact (s1 j hK2)
    -- 3.6. instantiate j := j + 1 in line 1
    have s3_6 : 0 < K + (j + 1) := by exact (s1 (j + 1) (add_nonneg (hK2) (by norm_num)))
    -- 3.7. mun:nat-closure, from 3.5
    have s3_7 : 0 < K + j + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_closure_1 (a := K + j) s3_5 (b := (1 : ℤ)) (by norm_num))
    -- 3.8. proof
    have s3_8 : ∀ m ∈ A (j + 1), m ∈ Finset.Icc (1 : ℤ) x ∧ (m ∈ A j ∨ Nat.Prime (K + j + 1).toNat ∧ K + j + 1 ∣ m) := by
      intro m hK3
      -- 3.8.1. def:set-builder u := m, from D2, K3
      have s3_8_1 : m ∈ Finset.Icc (1 : ℤ) x ∧ (∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + (j + 1)) ∧ (Nat.Prime p.toNat ∧ p ∣ m)) := ⟨by
        have hI : m ∈ Finset.Icc (1 : ℤ) x := by (have hyp := ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun m : ℤ => ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + (j + 1)) ∧ (Nat.Prime p.toNat ∧ p ∣ m))) (X := (Set.Icc (1 : ℤ) x : Set ℤ)) (u := m))).mp (by (have hyp := hK3; rw [hD2 (j + 1) (add_nonneg (hK2) (by norm_num))] at hyp; exact hyp))).1); simp only [Finset.mem_Icc]; exact hyp)
        exact hI, by
        have hI : ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + (j + 1)) ∧ (Nat.Prime p.toNat ∧ p ∣ m) := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun m : ℤ => ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + (j + 1)) ∧ (Nat.Prime p.toNat ∧ p ∣ m))) (X := (Set.Icc (1 : ℤ) x : Set ℤ)) (u := m))).mp (by (have hyp := hK3; rw [hD2 (j + 1) (add_nonneg (hK2) (by norm_num))] at hyp; exact hyp))).2)
        exact hI⟩
      -- 3.8.2. def:range, from 3.8.1
      have s3_8_2 : 0 < m ∧ m ≤ x := ⟨by exact (((Parley.Items.Stdlib.Sums.def_range (k := m) (n := x))).mp s3_8_1.1).1, by exact (((Parley.Items.Stdlib.Sums.def_range (k := m) (n := x))).mp s3_8_1.1).2⟩
      -- 3.8.3. obtain p from line 3.8.1
      obtain ⟨p, s3_8_3a, s3_8_3b⟩ := s3_8_1.2
      -- 3.8.4. mun:range-bounds, from 3.8.3
      have s3_8_4a : K + 1 ≤ p := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_1 (a := K + 1) (b := K + (j + 1)) (k := p) s3_8_3a)
      have s3_8_4b : p ≤ K + (j + 1) := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := K + 1) (b := K + (j + 1)) (k := p) s3_8_3a)
      -- 3.8.5. mun:le-cases, from 3.8.4
      have s3_8_5 : p < K + (j + 1) ∨ p = K + (j + 1) := by exact ((Parley.Items.Stdlib.Numbers.mun_le_cases (x := p) (y := K + (j + 1)))).mp s3_8_4b
      -- 3.8.6. cases, from 3.8.5
      have s3_8_6 : m ∈ A j ∨ Nat.Prime (K + j + 1).toNat ∧ K + j + 1 ∣ m := by
        rcases s3_8_5 with hC1 | hC2
        · skip
          -- 3.8.6.1. mun:integer-step, from C1
          have s3_8_6_1 : p + 1 ≤ K + (j + 1) := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := p) (n := K + (j + 1)) hC1)
          -- 3.8.6.2. inequalities
          have s3_8_6_2 : p ≤ K + j := by linarith only [s3_8_6_1]
          -- 3.8.6.3. def:range-between, from 3.8.4, 3.8.6.2
          have s3_8_6_3 : p ∈ Finset.Icc (K + 1) (K + j) := ((Parley.Items.Stdlib.Sums.def_range_between (k := p) (a := K + 1) (b := K + j))).mpr ⟨s3_8_4a, s3_8_6_2⟩
          -- 3.8.6.4. exhibit, from 3.8.3, 3.8.6.3
          have s3_8_6_4 : ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + j) ∧ (Nat.Prime p.toNat ∧ p ∣ m) := ⟨p, s3_8_6_3, ⟨s3_8_3b.1, s3_8_3b.2⟩⟩
          -- 3.8.6.5. def:set-builder u := m, from D2, 3.8.1, 3.8.6.4
          have s3_8_6_5 : m ∈ A j := by
            rw [hD2 _ hK2]
            exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun m : ℤ => ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + j) ∧ (Nat.Prime p.toNat ∧ p ∣ m))) (X := (Set.Icc (1 : ℤ) x : Set ℤ)) (u := m))).mpr ⟨by simpa only [Finset.mem_Icc, Set.mem_Icc] using s3_8_1.1, s3_8_6_4⟩
          -- 3.8.6.6. mun:or-left, from 3.8.6.5
          exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := m ∈ A j) (Q := Nat.Prime (K + j + 1).toNat ∧ K + j + 1 ∣ m) s3_8_6_5)
        · skip
          -- 3.8.6.7. algebra, from C2
          have s3_8_6_7 : p = K + j + 1 := by linear_combination hC2
          -- 3.8.6.8. substitute p = K + j + 1 (line 3.8.6.7) into line 3.8.3
          have r545_2 : 0 < K + j + 1 := by exact s3_7
          have s3_8_6_8 : Nat.Prime (K + j + 1).toNat ∧ K + j + 1 ∣ m := Eq.subst (motive := (fun t : ℤ => Nat.Prime t.toNat ∧ t ∣ m)) s3_8_6_7 s3_8_3b
          -- 3.8.6.9. mun:or-right, from 3.8.6.8
          exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := m ∈ A j) (Q := Nat.Prime (K + j + 1).toNat ∧ K + j + 1 ∣ m) s3_8_6_8)
      -- 3.8.7. join 3.8.1, 3.8.6
      exact ⟨s3_8_1.1, s3_8_6⟩
    -- 3.9. mun:range-finite
    have s3_9 : (Set.Icc (1 : ℤ) x : Set ℤ).Finite := by exact (Parley.Items.Stdlib.Sums.mun_range_finite (a := (1 : ℤ)) (b := x))
    -- 3.10. mun:set-builder-subset, from D2
    have s3_10 : A j ⊆ (Set.Icc (1 : ℤ) x : Set ℤ) := by
      rw [hD2 _ hK2]
      exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun m : ℤ => ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + j) ∧ (Nat.Prime p.toNat ∧ p ∣ m))) (X := (Set.Icc (1 : ℤ) x : Set ℤ)))
    -- 3.11. mun:finite-part, from 3.9, 3.10
    have s3_11 : (A j).Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := (Set.Icc (1 : ℤ) x : Set ℤ)) (Y := A j) s3_9 s3_10)
    -- 3.12. lem:reciprocal-sum-grows n := K + j, from 3.5
    have s3_12 : (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) ≤ (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) := by exact (Parley.Proofs.Wiedijk.PrimeReciprocals.ReciprocalSumGrows.reciprocal_sum_grows (n := K + j) s3_5).2
    -- 3.13. lem:reciprocal-sum-grows n := K + j + 1, from 3.7
    have s3_13 : (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) ≤ (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j + 1 + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) := by exact (Parley.Proofs.Wiedijk.PrimeReciprocals.ReciprocalSumGrows.reciprocal_sum_grows (n := K + j + 1) s3_7).2
    -- 3.14. axi:excluded-middle P := K + j + 1 is prime
    have s3_14 : Nat.Prime (K + j + 1).toNat ∨ ¬ Nat.Prime (K + j + 1).toNat := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := Nat.Prime (K + j + 1).toNat))
    -- 3.15. cases, from 3.14
    have s3_15 : ((A (j + 1)).ncard : ℚ) ≤ (x : ℚ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ))) := by
      rcases s3_14 with hC3 | hC6
      · skip
        -- 3.15.1. proof
        have s3_15_1 : ∀ m ∈ A (j + 1), m ∈ A j ∪ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | K + j + 1 ∣ m} := by
          intro m hK4
          -- 3.15.1.1. instantiate m := m in line 3.8, from K4
          have s3_15_1_1 : m ∈ Finset.Icc (1 : ℤ) x ∧ (m ∈ A j ∨ Nat.Prime (K + j + 1).toNat ∧ K + j + 1 ∣ m) := by exact (s3_8 m hK4)
          -- 3.15.1.2. restate 3.15.1.1
          have s3_15_1_2 : m ∈ A j ∨ Nat.Prime (K + j + 1).toNat ∧ K + j + 1 ∣ m := by exact s3_15_1_1.2
          -- 3.15.1.3. cases, from 3.15.1.2
          rcases s3_15_1_2 with hC4 | hC5
          · skip
            -- 3.15.1.3.1. mun:in-union-left, from C4
            exact (Parley.Items.Stdlib.Sets.mun_in_union_left (Y := A j) (Z := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | K + j + 1 ∣ m}) (u := m) hC4)
          · skip
            -- 3.15.1.3.2. def:set-builder u := m, from C5, 3.15.1.1
            have s3_15_1_3_2 : m ∈ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | K + j + 1 ∣ m} := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun m : ℤ => K + j + 1 ∣ m)) (X := (Set.Icc (1 : ℤ) x : Set ℤ)) (u := m))).mpr ⟨by simpa only [Finset.mem_Icc, Set.mem_Icc] using s3_15_1_1.1, hC5.2⟩
            -- 3.15.1.3.3. mun:in-union-right, from 3.15.1.3.2
            exact (Parley.Items.Stdlib.Sets.mun_in_union_right (Y := A j) (Z := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | K + j + 1 ∣ m}) (u := m) s3_15_1_3_2)
        -- 3.15.2. def:subset, from 3.15.1
        have s3_15_2 : A (j + 1) ⊆ A j ∪ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | K + j + 1 ∣ m} := ((Parley.Items.Stdlib.Sets.def_subset (X := A (j + 1)) (Y := A j ∪ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | K + j + 1 ∣ m}))).mpr s3_15_1
        -- 3.15.3. mun:set-builder-subset
        have s3_15_3 : {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | K + j + 1 ∣ m} ⊆ (Set.Icc (1 : ℤ) x : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun m : ℤ => K + j + 1 ∣ m)) (X := (Set.Icc (1 : ℤ) x : Set ℤ)))
        -- 3.15.4. mun:finite-part, from 3.9, 3.15.3
        have s3_15_4 : {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | K + j + 1 ∣ m}.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := (Set.Icc (1 : ℤ) x : Set ℤ)) (Y := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | K + j + 1 ∣ m}) s3_9 s3_15_3)
        -- 3.15.5. calculation
        have r618_1 : 0 < K + j + 1 := by exact s3_7
        have s3_15_5 : ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | K + j + 1 ∣ m}.ncard : ℝ) ≤ (x : ℝ) / ((K : ℝ) + (j : ℝ) + 1) := by
          calc ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | K + j + 1 ∣ m}.ncard : ℝ) = (⌊(x : ℝ) / ((K : ℝ) + (j : ℝ) + 1)⌋ : ℝ) := by
                have hI : ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | K + j + 1 ∣ m}.ncard : ℝ) = (⌊(x : ℝ) / ((K : ℝ) + (j : ℝ) + 1)⌋ : ℝ) := by (have hyp := ((Parley.Stdlib.Divisibility.CountOfMultiples.count_of_multiples (x := x) (le_of_lt hH1) (d := K + j + 1) r618_1)); push_cast at hyp ⊢; exact_mod_cast hyp)
                exact hI
            _ ≤ (x : ℝ) / ((K : ℝ) + (j : ℝ) + 1) := by exact (Parley.Items.Stdlib.Numbers.mun_floor_below (x := (x : ℝ) / ((K : ℝ) + (j : ℝ) + 1)))
        -- 3.15.6. inequalities, from IH, 3.15.5
        have r624_3 : 0 < K + j := by exact s3_5
        have r624_4 : 0 ≤ ((A j).ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := A j) s3_11)
        have r624_5 : 0 ≤ ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | K + j + 1 ∣ m}.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | K + j + 1 ∣ m}) s3_15_4)
        have s3_15_6 : ((A j).ncard : ℝ) + ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | K + j + 1 ∣ m}.ncard : ℝ) ≤ (x : ℝ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ))) + (x : ℝ) / ((K : ℝ) + (j : ℝ) + 1) := by linarith only [(show ((A j).ncard : ℝ) ≤ (x : ℝ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ))) by have hyp := (Rat.cast_le (K := ℝ)).mpr hIH; simp only [LeanBridges.Sums.rat_cast_finsum, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_intCast, Rat.cast_natCast] at hyp; exact hyp), s3_15_5]
        -- 3.15.7. lem:next-is-prime n := K + j, from C3, 3.5
        have s3_15_7 : (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) = (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) + 1 / ((K : ℚ) + (j : ℚ) + 1) := by
          have hI : (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) = (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) + 1 / ((K : ℚ) + (j : ℚ) + 1) := by (have hyp := ((Parley.Proofs.Wiedijk.PrimeReciprocals.NextIsPrime.next_is_prime (n := K + j) s3_5 hC3)); push_cast at hyp ⊢; exact hyp)
          exact hI
        -- 3.15.8. calculation
        have r635_3 : 0 < K + j := by exact s3_5
        have hyp := by
          calc ((A (j + 1)).ncard : ℝ) ≤ ((A j ∪ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | K + j + 1 ∣ m}).ncard : ℝ) := by (have hyp := (Parley.Items.Stdlib.Counting.mun_card_subset (A := A (j + 1)) (B := A j ∪ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | K + j + 1 ∣ m}) s3_15_2); simp only [← Set.Finite.cast_ncard_eq ((((s3_11).union (s3_15_4)).subset s3_15_2 : (A (j + 1) : Set ℤ).Finite)), ← Set.Finite.cast_ncard_eq (((s3_11).union (s3_15_4) : (A j ∪ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | K + j + 1 ∣ m} : Set ℤ).Finite))] at hyp ⊢; exact_mod_cast hyp)
            _ ≤ ((A j).ncard : ℝ) + ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | K + j + 1 ∣ m}.ncard : ℝ) := by exact_mod_cast (Parley.Proofs.Setmm.SizeOfUnion.SizeOfUnion.size_of_union (A := A j) (B := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | K + j + 1 ∣ m}) s3_11 s3_15_4)
            _ ≤ (x : ℝ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ))) + (x : ℝ) / ((K : ℝ) + (j : ℝ) + 1) := s3_15_6
            _ = (x : ℝ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) + 1 / ((K : ℝ) + (j : ℝ) + 1) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ))) := by have hz1 : (K : ℝ) + (j : ℝ) + 1 ≠ 0 := (by exact_mod_cast (add_pos (r635_3) (by norm_num)).ne'); field
            _ = (x : ℝ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ))) := by
                have e_w : (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) + 1 / ((K : ℝ) + (j : ℝ) + 1) = (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) := by have hyp := congrArg (fun x : ℚ => (x : ℝ)) s3_15_7.symm; push_cast at hyp ⊢; linear_combination hyp
                exact congrArg (fun t : ℝ => (x : ℝ) * (t - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)))) e_w
        exact_mod_cast hyp
      · skip
        -- 3.15.9. proof
        have s3_15_9 : ∀ m ∈ A (j + 1), m ∈ A j := by
          intro m hK5
          -- 3.15.9.1. instantiate m := m in line 3.8, from K5
          have s3_15_9_1 : m ∈ Finset.Icc (1 : ℤ) x ∧ (m ∈ A j ∨ Nat.Prime (K + j + 1).toNat ∧ K + j + 1 ∣ m) := by exact (s3_8 m hK5)
          -- 3.15.9.2. restate 3.15.9.1
          have s3_15_9_2 : m ∈ A j ∨ Nat.Prime (K + j + 1).toNat ∧ K + j + 1 ∣ m := by exact s3_15_9_1.2
          -- 3.15.9.3. cases, from 3.15.9.2
          rcases s3_15_9_2 with hC7 | hC8
          · skip
            exact hC7
          · skip
            -- 3.15.9.3.1. restate C8
            have s3_15_9_3_1 : Nat.Prime (K + j + 1).toNat := by exact hC8.1
            exact absurd s3_15_9_3_1 hC6
        -- 3.15.10. def:subset, from 3.15.9
        have s3_15_10 : A (j + 1) ⊆ A j := ((Parley.Items.Stdlib.Sets.def_subset (X := A (j + 1)) (Y := A j))).mpr s3_15_9
        -- 3.15.11. lem:next-is-not-prime n := K + j, from C6, 3.5
        have s3_15_11 : (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) = (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) := by exact (Parley.Proofs.Wiedijk.PrimeReciprocals.NextIsNotPrime.next_is_not_prime (n := K + j) s3_5 hC6)
        -- 3.15.12. calculation
        have r678_1 : 0 < K + j := by exact s3_5
        calc ((A (j + 1)).ncard : ℚ) ≤ ((A j).ncard : ℚ) := by (have hyp := (Parley.Items.Stdlib.Counting.mun_card_subset (A := A (j + 1)) (B := A j) s3_15_10); simp only [← Set.Finite.cast_ncard_eq (((s3_11).subset s3_15_10 : (A (j + 1) : Set ℤ).Finite)), ← Set.Finite.cast_ncard_eq ((s3_11 : (A j : Set ℤ).Finite))] at hyp ⊢; exact_mod_cast hyp)
          _ ≤ (x : ℚ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ))) := hIH
          _ = (x : ℚ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ))) := congrArg (fun t : ℚ => (x : ℚ) * (t - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)))) s3_15_11.symm
    -- 3.16. calculation
    have r685_3 : 0 < K + j + 1 := by exact s3_7
    have r685_4 : 0 < K + (j + 1) := by exact s3_6
    calc ((A (j + 1)).ncard : ℚ) ≤ (x : ℚ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ))) := s3_15
      _ = (x : ℚ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + (j + 1)) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ))) := by rw [show (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + (j + 1)) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) = (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) by ring_nf]

end Parley.Proofs.Wiedijk.PrimeReciprocals.FewWithALargePrime
