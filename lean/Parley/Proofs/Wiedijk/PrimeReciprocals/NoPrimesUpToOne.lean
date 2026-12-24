module

public import Sums
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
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
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.PrimeReciprocals.PrimesInNaturals

/-! Written from proofs/wiedijk/prime-reciprocals.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.PrimeReciprocals.NoPrimesUpToOne

lemma no_primes_up_to_one :
    (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (1 : ℤ) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) = 0 := by
  -- 1. proof
  have s1 : ∀ k : ℤ, k ∈ Finset.Icc 1 1 → ¬ Nat.Prime k.toNat := by
    intro k hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 1.1. def:range, from K1
    have s1_1 : 0 < k ∧ k ≤ 1 := ⟨by exact (((Parley.Items.Stdlib.Sums.def_range (k := k) (n := (1 : ℤ)))).mp hK1).1, by exact (((Parley.Items.Stdlib.Sums.def_range (k := k) (n := (1 : ℤ)))).mp hK1).2⟩
    -- 1.2. contradiction
    intro hS1
    -- 1.2.1. def:prime, from S1
    have s1_2_1 : k > 1 := by exact (((Parley.Items.Stdlib.Divisibility.def_prime (p := k) (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hK1).1))).mp hS1).1
    -- 1.2.2. inequalities, from 1.1
    have s1_2_2 : ¬ k > 1 := by linarith only [s1_1.2]
    exact s1_2_2 s1_2_1
  -- 2. mun:set-builder-empty, from 1
  have s2 : {k ∈ (Set.Icc (1 : ℤ) (1 : ℤ) : Set ℤ) | Nat.Prime k.toNat} = ∅ := ((Parley.Items.Stdlib.Sets.mun_set_builder_empty (P := (fun k : ℤ => Nat.Prime k.toNat)) (X := (Set.Icc (1 : ℤ) (1 : ℤ) : Set ℤ)))).mpr (by simpa only [Finset.mem_Icc, Set.mem_Icc] using s1)
  -- 3. lem:primes-in-naturals n := 1
  have s3a : {k ∈ (Set.Icc (1 : ℤ) (1 : ℤ) : Set ℤ) | Nat.Prime k.toNat} ⊆ {n : ℤ | 0 < n} := by exact (Parley.Proofs.Wiedijk.PrimeReciprocals.PrimesInNaturals.primes_in_naturals (n := (1 : ℤ)) (by norm_num)).1
  have s3b : {k ∈ (Set.Icc (1 : ℤ) (1 : ℤ) : Set ℤ) | Nat.Prime k.toNat}.Finite := by exact (Parley.Proofs.Wiedijk.PrimeReciprocals.PrimesInNaturals.primes_in_naturals (n := (1 : ℤ)) (by norm_num)).2.1
  have s3c : ∀ p ∈ {k ∈ (Set.Icc (1 : ℤ) (1 : ℤ) : Set ℤ) | Nat.Prime k.toNat}, p ≠ 0 := by exact (Parley.Proofs.Wiedijk.PrimeReciprocals.PrimesInNaturals.primes_in_naturals (n := (1 : ℤ)) (by norm_num)).2.2
  -- 4. mun:sum-empty-set X := ℕ
  have s4 : (∑ᶠ p ∈ (∅ : Set ℤ), (1 / (p : ℚ) : ℚ)) = 0 := by exact (Parley.Items.Stdlib.Sums.mun_sum_empty_set (X := {n : ℤ | 0 < n}) (t := (fun p : ℤ => 1 / (p : ℚ))))
  -- 5. calculation
  have r355_1 : ∀ p ∈ {k ∈ (Set.Icc (1 : ℤ) (1 : ℤ) : Set ℤ) | Nat.Prime k.toNat}, p ≠ 0 := by exact s3c
  calc (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (1 : ℤ) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) = (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (1 : ℤ) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) := rfl
    _ = (∑ᶠ p ∈ (∅ : Set ℤ), (1 / (p : ℚ) : ℚ)) := congrArg (fun t : Set ℤ => ∑ᶠ p ∈ t, (1 / (p : ℚ) : ℚ)) s2
    _ = 0 := s4

end Parley.Proofs.Wiedijk.PrimeReciprocals.NoPrimesUpToOne
