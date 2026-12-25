module

public import Sums
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Basic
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
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Proofs.Wiedijk.PrimeReciprocals.NextIsNotPrime
public import Parley.Proofs.Wiedijk.PrimeReciprocals.NextIsPrime
public import Parley.Proofs.Wiedijk.PrimeReciprocals.NoPrimesUpToOne

/-! Written from proofs/wiedijk/prime-reciprocals.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.PrimeReciprocals.ReciprocalSumGrows

lemma reciprocal_sum_grows (n : ℤ) (hH1 : 0 < n) :
    True ∧ (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) ≤ (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) := by
  -- 1. induction on m starting at 1
  -- what this block shows, Lean's types give
  -- 2. instantiate m := n in line 1
  -- 3. axi:excluded-middle P := n + 1 is prime
  have s3 : Nat.Prime (n + 1).toNat ∨ ¬ Nat.Prime (n + 1).toNat := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := Nat.Prime (n + 1).toNat))
  -- 4. mun:quotient-nonneg
  have r388_1 : n + 1 > 0 := by linarith only [hH1]
  have s4 : 0 ≤ 1 / ((n : ℚ) + 1) := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_nonneg (x := (1 : ℚ)) (y := (n : ℚ) + 1) (by norm_num) (by exact_mod_cast r388_1))
  -- 5. cases, from 3
  have s5 : (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) ≤ (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) := by
    rcases s3 with hC3 | hC4
    · skip
      -- 5.1. lem:next-is-prime, from C3
      have s5_1 : (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) = (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) + 1 / ((n : ℚ) + 1) := by exact (Parley.Proofs.Wiedijk.PrimeReciprocals.NextIsPrime.next_is_prime (n := n) hH1 hC3)
      -- 5.2. inequalities
      have s5_2 : (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) ≤ (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) + 1 / ((n : ℚ) + 1) := by linarith only [s4]
      -- 5.3. transitivity, from 5.2, 5.1
      exact LE.le.trans_eq s5_2 s5_1.symm
    · skip
      -- 5.4. lem:next-is-not-prime, from C4
      have s5_4 : (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) = (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) := by exact (Parley.Proofs.Wiedijk.PrimeReciprocals.NextIsNotPrime.next_is_not_prime (n := n) hH1 hC4)
      -- 5.5. inequalities
      linarith only [s5_4]
  -- 6. join 2, 5
  have s6 : (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) ≤ (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) := s5
  exact ⟨trivial, s6⟩

end Parley.Proofs.Wiedijk.PrimeReciprocals.ReciprocalSumGrows
