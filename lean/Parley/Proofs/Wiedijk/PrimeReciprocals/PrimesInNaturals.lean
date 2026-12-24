module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/wiedijk/prime-reciprocals.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.PrimeReciprocals.PrimesInNaturals

lemma primes_in_naturals (n : ℤ) (hH1 : 0 < n) :
    {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat} ⊆ {n : ℤ | 0 < n} ∧ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}.Finite ∧ (∀ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, p ≠ 0) := by
  -- 1. mun:set-builder-subset
  have s1 : {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat} ⊆ (Set.Icc (1 : ℤ) n : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun k : ℤ => Nat.Prime k.toNat)) (X := (Set.Icc (1 : ℤ) n : Set ℤ)))
  -- 2. proof
  have s2 : ∀ k : ℤ, k ∈ Finset.Icc 1 n → 0 < k := by
    intro k hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 2.1. def:range, from K1
    have s2_1 : 0 < k ∧ k ≤ n := ⟨by exact (((Parley.Items.Stdlib.Sums.def_range (k := k) (n := n))).mp hK1).1, by exact (((Parley.Items.Stdlib.Sums.def_range (k := k) (n := n))).mp hK1).2⟩
    -- 2.2. restate 2.1
    exact s2_1.1
  -- 3. def:subset, from 2
  have s3 : (Set.Icc (1 : ℤ) n : Set ℤ) ⊆ {n : ℤ | 0 < n} := ((Parley.Items.Stdlib.Sets.def_subset (X := (Set.Icc (1 : ℤ) n : Set ℤ)) (Y := {n : ℤ | 0 < n}))).mpr (by simpa only [Finset.mem_Icc, Set.mem_Icc, Set.mem_ofPred_eq] using s2)
  -- 4. mun:subset-transitive, from 1, 3
  have s4 : {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat} ⊆ {n : ℤ | 0 < n} := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}) (Y := (Set.Icc (1 : ℤ) n : Set ℤ)) (Z := {n : ℤ | 0 < n}) s1 s3)
  -- 5. mun:range-finite
  have s5 : (Set.Icc (1 : ℤ) n : Set ℤ).Finite := by exact (Parley.Items.Stdlib.Sums.mun_range_finite (a := (1 : ℤ)) (b := n))
  -- 6. mun:finite-part, from 1, 5
  have s6 : {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := (Set.Icc (1 : ℤ) n : Set ℤ)) (Y := {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}) s5 s1)
  -- 7. proof
  have s7 : ∀ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, p ≠ 0 := by
    intro p hK2
    -- 7.1. mun:in-subset, from K2, 4
    have s7_1 : 0 < p := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}) (Y := {n : ℤ | 0 < n}) (u := p) s4 hK2)
    -- 7.2. inequalities, from 7.1
    exact s7_1.ne'
  -- 8. join 4, 6, 7
  have s8a : {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat} ⊆ {n : ℤ | 0 < n} := s4
  have s8b : {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}.Finite := s6
  have s8c : ∀ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, p ≠ 0 := s7
  exact ⟨s8a, s8b, s8c⟩

end Parley.Proofs.Wiedijk.PrimeReciprocals.PrimesInNaturals
