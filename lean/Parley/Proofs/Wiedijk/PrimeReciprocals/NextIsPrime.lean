module

public import Sums
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.PrimeReciprocals.PrimesInNaturals

/-! Written from proofs/wiedijk/prime-reciprocals.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.PrimeReciprocals.NextIsPrime

lemma next_is_prime (n : ℤ) (hH1 : 0 < n) (hH2 : Nat.Prime (n + 1).toNat) :
    (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) = (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) + 1 / ((n : ℚ) + 1) := by
  -- 1. lem:primes-in-naturals
  have s1a : {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat} ⊆ {n : ℤ | 0 < n} := by exact (Parley.Proofs.Wiedijk.PrimeReciprocals.PrimesInNaturals.primes_in_naturals (n := n) hH1).1
  have s1b : {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}.Finite := by exact (Parley.Proofs.Wiedijk.PrimeReciprocals.PrimesInNaturals.primes_in_naturals (n := n) hH1).2.1
  have s1c : ∀ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, p ≠ 0 := by exact (Parley.Proofs.Wiedijk.PrimeReciprocals.PrimesInNaturals.primes_in_naturals (n := n) hH1).2.2
  -- 2. lem:primes-in-naturals n := n + 1
  have s2a : {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat} ⊆ {n : ℤ | 0 < n} := by exact (Parley.Proofs.Wiedijk.PrimeReciprocals.PrimesInNaturals.primes_in_naturals (n := n + 1) (add_pos (hH1) (by norm_num))).1
  have s2b : {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}.Finite := by exact (Parley.Proofs.Wiedijk.PrimeReciprocals.PrimesInNaturals.primes_in_naturals (n := n + 1) (add_pos (hH1) (by norm_num))).2.1
  have s2c : ∀ p ∈ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}, p ≠ 0 := by exact (Parley.Proofs.Wiedijk.PrimeReciprocals.PrimesInNaturals.primes_in_naturals (n := n + 1) (add_pos (hH1) (by norm_num))).2.2
  -- 3. contradiction
  have s3 : ¬ n + 1 ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat} := by
    intro (hS1 : n + 1 ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat})
    -- 3.1. def:set-builder u := n + 1, from S1
    have s3_1 : n + 1 ∈ Finset.Icc (1 : ℤ) n ∧ Nat.Prime (n + 1).toNat := ⟨by
      have hI : n + 1 ∈ Finset.Icc (1 : ℤ) n := by (have h := ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun k : ℤ => Nat.Prime k.toNat)) (X := (Set.Icc (1 : ℤ) n : Set ℤ)) (u := n + 1))).mp hS1).1); simp only [Finset.mem_Icc]; exact h)
      exact hI, by
      have hI : Nat.Prime (n + 1).toNat := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun k : ℤ => Nat.Prime k.toNat)) (X := (Set.Icc (1 : ℤ) n : Set ℤ)) (u := n + 1))).mp hS1).2)
      exact hI⟩
    -- 3.2. def:range, from 3.1
    have s3_2 : 0 < n + 1 ∧ n + 1 ≤ n := ⟨by exact (((Parley.Items.Stdlib.Sums.def_range (k := n + 1) (n := n))).mp s3_1.1).1, by exact (((Parley.Items.Stdlib.Sums.def_range (k := n + 1) (n := n))).mp s3_1.1).2⟩
    -- 3.3. inequalities
    have s3_3 : ¬ n + 1 ≤ n := by linarith
    exact s3_3 s3_2.2
  -- 4. proof
  have s4 : ∀ u ∈ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}, u ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat} ∪ ({n + 1} : Set ℤ) := by
    intro u hK1
    -- 4.1. def:set-builder, from K1
    have s4_1 : u ∈ Finset.Icc (1 : ℤ) (n + 1) ∧ Nat.Prime u.toNat := ⟨by
      have hI : u ∈ Finset.Icc (1 : ℤ) (n + 1) := by (have h := ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun k : ℤ => Nat.Prime k.toNat)) (X := (Set.Icc (1 : ℤ) (n + 1) : Set ℤ)) (u := u))).mp hK1).1); simp only [Finset.mem_Icc]; exact h)
      exact hI, by
      have hI : Nat.Prime u.toNat := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun k : ℤ => Nat.Prime k.toNat)) (X := (Set.Icc (1 : ℤ) (n + 1) : Set ℤ)) (u := u))).mp hK1).2)
      exact hI⟩
    -- 4.2. def:range, from 4.1
    have s4_2 : 0 < u ∧ u ≤ n + 1 := ⟨by exact (((Parley.Items.Stdlib.Sums.def_range (k := u) (n := n + 1))).mp s4_1.1).1, by exact (((Parley.Items.Stdlib.Sums.def_range (k := u) (n := n + 1))).mp s4_1.1).2⟩
    -- 4.3. mun:le-cases, from 4.2
    have s4_3 : u < n + 1 ∨ u = n + 1 := by exact ((Parley.Items.Stdlib.Numbers.mun_le_cases (x := u) (y := n + 1))).mp s4_2.2
    -- 4.4. cases, from 4.3
    rcases s4_3 with hC1 | hC2
    · skip
      -- 4.4.1. mun:integer-step, from C1, 4.2
      have s4_4_1 : u + 1 ≤ n + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := u) (n := n + 1) hC1)
      -- 4.4.2. inequalities
      have r153_1 : 0 < u := by exact s4_2.1
      have s4_4_2 : u ≤ n := by linarith only [s4_4_1]
      -- 4.4.3. def:range, from 4.2, 4.4.2
      have s4_4_3 : u ∈ Finset.Icc (1 : ℤ) n := ((Parley.Items.Stdlib.Sums.def_range (k := u) (n := n))).mpr ⟨s4_2.1, s4_4_2⟩
      -- 4.4.4. def:set-builder, from 4.1, 4.4.3
      have s4_4_4 : u ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat} := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun k : ℤ => Nat.Prime k.toNat)) (X := (Set.Icc (1 : ℤ) n : Set ℤ)) (u := u))).mpr ⟨by simpa only [Finset.mem_Icc, Set.mem_Icc] using s4_4_3, s4_1.2⟩
      -- 4.4.5. mun:in-union-left, from 4.4.4
      exact (Parley.Items.Stdlib.Sets.mun_in_union_left (Y := {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}) (Z := ({n + 1} : Set ℤ)) (u := u) s4_4_4)
    · skip
      -- 4.4.6. def:singleton, from C2
      have s4_4_6 : u ∈ ({n + 1} : Set ℤ) := ((Parley.Items.Stdlib.Sets.def_singleton (a := n + 1) (x := u))).mpr hC2
      -- 4.4.7. mun:in-union-right, from 4.4.6
      exact (Parley.Items.Stdlib.Sets.mun_in_union_right (Y := {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}) (Z := ({n + 1} : Set ℤ)) (u := u) s4_4_6)
  -- 5. proof
  have s5 : ∀ u ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat} ∪ ({n + 1} : Set ℤ), u ∈ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat} := by
    intro u hK2
    -- 5.1. def:union, from K2
    have s5_1 : u ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat} ∨ u ∈ ({n + 1} : Set ℤ) := by exact ((Parley.Items.Stdlib.Sets.def_union (Y := {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}) (Z := ({n + 1} : Set ℤ)) (u := u))).mp hK2
    -- 5.2. cases, from 5.1
    rcases s5_1 with hC3 | hC4
    · skip
      -- 5.2.1. def:set-builder, from C3
      have s5_2_1 : u ∈ Finset.Icc (1 : ℤ) n ∧ Nat.Prime u.toNat := ⟨by
        have hI : u ∈ Finset.Icc (1 : ℤ) n := by (have h := ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun k : ℤ => Nat.Prime k.toNat)) (X := (Set.Icc (1 : ℤ) n : Set ℤ)) (u := u))).mp hC3).1); simp only [Finset.mem_Icc]; exact h)
        exact hI, by
        have hI : Nat.Prime u.toNat := by exact ((((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun k : ℤ => Nat.Prime k.toNat)) (X := (Set.Icc (1 : ℤ) n : Set ℤ)) (u := u))).mp hC3).2)
        exact hI⟩
      -- 5.2.2. mun:range-extended, from 5.2.1
      have s5_2_2 : u ∈ Finset.Icc (1 : ℤ) (n + 1) := by exact (Parley.Items.Stdlib.Sums.mun_range_extended (a := (1 : ℤ)) (b := n) (k := u) s5_2_1.1)
      -- 5.2.3. def:set-builder, from 5.2.1, 5.2.2
      exact ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun k : ℤ => Nat.Prime k.toNat)) (X := (Set.Icc (1 : ℤ) (n + 1) : Set ℤ)) (u := u))).mpr ⟨by simpa only [Finset.mem_Icc, Set.mem_Icc] using s5_2_2, s5_2_1.2⟩
    · skip
      -- 5.2.4. def:singleton, from C4
      have s5_2_4 : u = n + 1 := by exact ((Parley.Items.Stdlib.Sets.def_singleton (a := n + 1) (x := u))).mp hC4
      -- 5.2.5. mun:range-end
      have s5_2_5 : n + 1 ∈ Finset.Icc (1 : ℤ) (n + 1) := by exact (Parley.Items.Stdlib.Sums.mun_range_end (n := n + 1) (add_pos (hH1) (by norm_num)))
      -- 5.2.6. def:set-builder u := n + 1, from H2, 5.2.5
      have s5_2_6 : n + 1 ∈ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat} := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun k : ℤ => Nat.Prime k.toNat)) (X := (Set.Icc (1 : ℤ) (n + 1) : Set ℤ)) (u := n + 1))).mpr ⟨by simpa only [Finset.mem_Icc, Set.mem_Icc] using s5_2_5, hH2⟩
      -- 5.2.7. substitute n + 1 = u (line 5.2.4) into line 5.2.6
      exact Eq.subst (motive := (fun t : ℤ => t ∈ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat})) s5_2_4.symm s5_2_6
  -- 6. def:subset, from 4
  have s6 : {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat} ⊆ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat} ∪ ({n + 1} : Set ℤ) := ((Parley.Items.Stdlib.Sets.def_subset (X := {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}) (Y := {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat} ∪ ({n + 1} : Set ℤ)))).mpr s4
  -- 7. def:subset, from 5
  have s7 : {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat} ∪ ({n + 1} : Set ℤ) ⊆ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat} := ((Parley.Items.Stdlib.Sets.def_subset (X := {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat} ∪ ({n + 1} : Set ℤ)) (Y := {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}))).mpr s5
  -- 8. mun:subset-antisymmetric, from 6, 7
  have s8 : {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat} = {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat} ∪ ({n + 1} : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_antisymmetric (X := {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}) (Y := {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat} ∪ ({n + 1} : Set ℤ)) s6 s7)
  -- 9. substitute {k ∈ {1, …, n + 1} : k is prime} = {k ∈ {1, …, n} : k is prime} ∪ {n + 1} (line 8) into line 2
  have s9 : {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat} ∪ ({n + 1} : Set ℤ) ⊆ {n : ℤ | 0 < n} := Eq.subst (motive := (fun t : Set ℤ => t ⊆ {n : ℤ | 0 < n})) s8 s2a
  -- 10. mun:sum-add-one X := ℕ, from 1, 3, 9
  have s10 : (∑ᶠ p ∈ ({k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat} ∪ ({n + 1} : Set ℤ)), (1 / (p : ℚ) : ℚ)) = (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) + 1 / ((n : ℚ) + 1) := by
    have hI : (∑ᶠ x ∈ ({k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat} ∪ ({n + 1} : Set ℤ)), (1 / (x : ℚ) : ℚ)) = (∑ᶠ x ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (x : ℚ) : ℚ)) + 1 / ((n : ℚ) + 1) := by (have h := ((Parley.Items.Stdlib.Sums.mun_sum_add_one (t := (fun p : ℤ => 1 / (p : ℚ))) (X := {n : ℤ | 0 < n}) (Y := {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}) (a := n + 1) s1a s1b (add_pos (hH1) (by norm_num)) s3)); push_cast at h ⊢; exact h)
    exact hI
  -- 11. substitute {k ∈ {1, …, n} : k is prime} ∪ {n + 1} = {k ∈ {1, …, n + 1} : k is prime} (line 8) into line 10
  have r229_1 : ∀ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, p ≠ 0 := by exact s1c
  have r229_2 : ∀ p ∈ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}, p ≠ 0 := by exact s2c
  have s11 : (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) = (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) + 1 / ((n : ℚ) + 1) := Eq.subst (motive := (fun t : Set ℤ => (∑ᶠ p ∈ t, (1 / (p : ℚ) : ℚ)) = (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) + 1 / ((n : ℚ) + 1))) s8.symm s10
  -- 12. calculation
  calc (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) = (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) := rfl
    _ = (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) + 1 / ((n : ℚ) + 1) := s11
    _ = (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) + 1 / ((n : ℚ) + 1) := rfl

end Parley.Proofs.Wiedijk.PrimeReciprocals.NextIsPrime
