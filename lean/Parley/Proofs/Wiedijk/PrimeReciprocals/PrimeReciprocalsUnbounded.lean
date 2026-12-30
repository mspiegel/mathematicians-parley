module

public import Sums
public import Batteries.Tactic.Init
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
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
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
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
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sequences
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Setmm.SizeOfUnion.SizeOfUnion
public import Parley.Proofs.Wiedijk.PrimeReciprocals.FewWithALargePrime
public import Parley.Proofs.Wiedijk.PrimeReciprocals.FewWithSmallPrimesOnly
public import Parley.Proofs.Wiedijk.PrimeReciprocals.ReciprocalSumGrows
public import Parley.Stdlib.Sequences.MonotoneLimit

/-! Written from proofs/wiedijk/prime-reciprocals.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.PrimeReciprocals.PrimeReciprocalsUnbounded

theorem prime_reciprocals_unbounded (M : ℝ) :
    (∃ n : ℤ, 0 < n ∧ (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) > M) := by
  -- the theorem. contradiction
  by_contra hS1
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. proof
  have s2 : ∀ n : ℤ, 0 < n → (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) ≤ (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) := by
    intro n hK2
    -- 2.1. lem:reciprocal-sum-grows
    have s2_1 : (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) ≤ (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (n + 1) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) := by exact (Parley.Proofs.Wiedijk.PrimeReciprocals.ReciprocalSumGrows.reciprocal_sum_grows (n := n) hK2).2
    -- 2.2. restate 2.1
    exact s2_1
  -- 3. proof
  have s3 : ∀ n : ℤ, 0 < n → (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) ≤ M := by
    intro n hK3
    by_contra hS2
    -- 3.1. inequalities, from S2
    have s3_1 : (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) > M := by linarith only [hS2]
    -- 3.2. exhibit, from 3.1
    have s3_2 : ∃ n : ℤ, 0 < n ∧ (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) > M := ⟨n, hK3, s3_1⟩
    exact hS1 s3_2
  -- 4. mun:function-into E := R, from 1
  -- 5. obtain L: thm:monotone-limit x := R, from 2, 3, 4
  obtain ⟨L, s5⟩ := (Parley.Stdlib.Sequences.MonotoneLimit.monotone_limit (x := (fun n : ℤ => ∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ))) (by intro n h_n; exact by have hyp := (Rat.cast_le (K := ℝ)).mpr (s2 n h_n); simp only [LeanBridges.Sums.rat_cast_finsum, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_intCast] at hyp; push_cast at hyp ⊢; exact hyp) (B := M) s3)
  -- 6. def:sequence-limit x := R, from 5
  have s6 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) - L) < ε)) := s5
  -- 7. instantiate ε := 1/4 in line 6
  have r1025_1 : (1 / 4 : ℚ) > 0 := by norm_num
  have s7 : ∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) - L) < 1 / 4) := by exact (s6 (1 / 4 : ℝ) (by norm_num))
  -- 8. obtain K from line 7
  obtain ⟨K, s8a, s8b⟩ := s7
  have hD2_kind : (0 : ℤ) < 2 ^ (K + 1).toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_nat (a := (2 : ℤ)) (by norm_num) (m := K + 1) (add_nonneg (le_of_lt s8a) (by norm_num)))
  set! q : ℤ := (2 ^ (K + 1).toNat : ℤ) with hD2
  have hD2_pos := hD2_kind
  have hD3_kind : 0 < q ^ 2 := by exact (Parley.Items.Stdlib.Numbers.mun_power_nat (a := q) hD2_pos (m := (2 : ℤ)) (by norm_num))
  set! x : ℤ := q ^ 2 with hD3
  have hD3_pos := hD3_kind
  -- 9. instantiate n := K in line 8
  have r1040_1 : K ≥ K := by linarith
  have s9 : abs ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) - L) < 1 / 4 := by exact (s8b K s8a r1040_1)
  -- 10. instantiate n := K + x in line 8
  have r1044_1 : K + x ≥ K := by linarith only [hD3_pos, hD3]
  have s10 : abs ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + x) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) - L) < 1 / 4 := by exact (s8b (K + x) (add_pos (s8a) (hD3_pos)) r1044_1)
  -- 11. instantiate n := K in line 1
  -- 12. instantiate n := K + x in line 1
  -- 13. mun:abs-difference-lt, from 9, 11
  have s13 : L - 1 / 4 < (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) ∧ (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) < L + 1 / 4 := ⟨by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := ∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) (c := L) (δ := (1 / 4 : ℝ)))).mp s9).1, by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := ∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) (c := L) (δ := (1 / 4 : ℝ)))).mp s9).2⟩
  -- 14. mun:abs-difference-lt, from 10, 12
  have s14 : L - 1 / 4 < (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + x) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) ∧ (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + x) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) < L + 1 / 4 := ⟨by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := ∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + x) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) (c := L) (δ := (1 / 4 : ℝ)))).mp s10).1, by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := ∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + x) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) (c := L) (δ := (1 / 4 : ℝ)))).mp s10).2⟩
  -- 15. inequalities
  have s15 : L + 1 / 4 < (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) + 1 / 2 := by linarith only [s13.1]
  -- 16. transitivity, from 14, 15
  have s16 : (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + x) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) < (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) + 1 / 2 := by
    have hyp : (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + x) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) < (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) + 1 / 2 := lt_trans s14.2 s15
    exact (Rat.cast_lt (K := ℝ)).mp (by simp only [LeanBridges.Sums.rat_cast_finsum, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast]; exact hyp)
  -- 17. inequalities
  have s17 : (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + x) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) < 1 / 2 := by linarith only [s16]
  -- 18. lem:few-with-a-large-prime
  have r1078_1 : ∀ j : ℤ, 0 ≤ j → 0 < K + j := by intro j h_j; (exact (Parley.Items.Stdlib.Numbers.mun_nat_plus_nat0 (a := K) s8a (b := j) h_j))
  have s18 : ∀ j : ℤ, 0 ≤ j → ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + j) ∧ (Nat.Prime p.toNat ∧ p ∣ m)}.ncard : ℚ) ≤ (x : ℚ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + j) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ))) := by exact (Parley.Proofs.Wiedijk.PrimeReciprocals.FewWithALargePrime.few_with_a_large_prime (x := x) hD3_pos (K := K) s8a (A := (fun j : ℤ => {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + j) ∧ (Nat.Prime p.toNat ∧ p ∣ m)})) (fun _ _ => rfl))
  -- 19. instantiate j := x in line 18
  have s19 : ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m)}.ncard : ℚ) ≤ (x : ℚ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + x) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ))) := by exact (s18 x (le_of_lt hD3_pos))
  -- 20. lem:few-with-small-primes-only
  have s20 : ({m ∈ (Set.Icc (1 : ℤ) (q ^ 2) : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K}.ncard : ℤ) ≤ q * 2 ^ K.toNat := by exact (Parley.Proofs.Wiedijk.PrimeReciprocals.FewWithSmallPrimesOnly.few_with_small_primes_only (q := q) hD2_pos (K := K) s8a)
  -- 21. substitute q² = x (D3) into line 20
  have s21 : ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K}.ncard : ℤ) ≤ q * 2 ^ K.toNat := Eq.subst (motive := (fun t : ℤ => ({m ∈ (Set.Icc (1 : ℤ) t : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K}.ncard : ℤ) ≤ q * 2 ^ K.toNat)) hD3.symm s20
  -- 22. calculation
  have s22 : q = 2 ^ K.toNat * 2 := by
    calc q = 2 ^ (K + 1).toNat := by simp (disch := omega) only [hD2]
      _ = 2 ^ K.toNat * 2 := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := (2 : ℤ)) (m := K) (le_of_lt s8a))
  -- 23. calculation
  have s23 : (q : ℚ) * 2 ^ K.toNat = (x : ℚ) * (1 / 2) := by
    calc (q : ℚ) * 2 ^ K.toNat = (q : ℚ) * (2 ^ K.toNat * 2) * (1 / 2) := by ring1
      _ = (q : ℚ) * (q : ℚ) * (1 / 2) := by
          have e_w : 2 ^ K.toNat * 2 = (q : ℚ) := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s22.symm; push_cast at hyp; linear_combination hyp
          exact congrArg (fun t : ℚ => (q : ℚ) * t * (1 / 2)) e_w
      _ = (q : ℚ) ^ 2 * (1 / 2) := by ring1
      _ = (x : ℚ) * (1 / 2) := by simp (disch := omega) only [hD3]; push_cast; norm_num
  -- 24. proof
  have s24 : ∀ m : ℤ, m ∈ Finset.Icc 1 x → m ∈ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K} ∪ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m)} := by
    intro m hK4
    have hK4_bounds := Finset.mem_Icc.mp hK4
    -- 24.1. def:range, from K4
    have s24_1 : 0 < m ∧ m ≤ x := ⟨by exact (((Parley.Items.Stdlib.Sums.def_range (k := m) (n := x))).mp hK4).1, by exact (((Parley.Items.Stdlib.Sums.def_range (k := m) (n := x))).mp hK4).2⟩
    -- 24.2. axi:excluded-middle P := there is p ∈ {K + 1, …, K + x} with p is prime and p divides m
    have s24_2 : (∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m)) ∨ ¬ (∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m)) := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m)))
    -- 24.3. cases, from 24.2
    rcases s24_2 with hC1 | hC2
    · skip
      -- 24.3.1. def:set-builder u := m, from C1, K4
      have s24_3_1 : m ∈ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m)} := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun m : ℤ => ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m))) (X := (Set.Icc (1 : ℤ) x : Set ℤ)) (u := m))).mpr ⟨by simpa only [Finset.mem_Icc, Set.mem_Icc] using hK4, hC1⟩
      -- 24.3.2. mun:in-union-right, from 24.3.1
      exact (Parley.Items.Stdlib.Sets.mun_in_union_right (Y := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K}) (Z := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m)}) (u := m) s24_3_1)
    · skip
      -- 24.3.3. proof
      have s24_3_3 : ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K := by
        intro p hK5
        intro hK6
        by_contra hS3
        -- 24.3.3.1. inequalities, from S3
        have s24_3_3_1 : K < p := by linarith only [hS3]
        -- 24.3.3.2. mun:integer-step, from 24.3.3.1
        have s24_3_3_2 : K + 1 ≤ p := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := K) (n := p) s24_3_3_1)
        -- 24.3.3.3. mun:divides-le, from K6
        have s24_3_3_3 : p ≤ m := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_le (e := p) hK5 (m := m) (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hK4).1) hK6.2)
        -- 24.3.3.4. inequalities, from 8
        have s24_3_3_4 : x ≤ K + x := by linarith only [s8a]
        -- 24.3.3.5. transitivity, from 24.3.3.3, 24.1, 24.3.3.4
        have s24_3_3_5 : p ≤ K + x := by exact le_trans (le_trans s24_3_3_3 s24_1.2) s24_3_3_4
        -- 24.3.3.6. def:range-between, from 24.3.3.2, 24.3.3.5
        have s24_3_3_6 : p ∈ Finset.Icc (K + 1) (K + x) := ((Parley.Items.Stdlib.Sums.def_range_between (k := p) (a := K + 1) (b := K + x))).mpr ⟨s24_3_3_2, s24_3_3_5⟩
        -- 24.3.3.7. exhibit, from K6, 24.3.3.6
        have s24_3_3_7 : ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m) := ⟨p, s24_3_3_6, ⟨hK6.1, hK6.2⟩⟩
        exact hC2 s24_3_3_7
      -- 24.3.4. def:set-builder u := m, from K4, 24.3.3
      have s24_3_4 : m ∈ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K} := ((Parley.Items.Stdlib.Sets.def_set_builder (P := (fun m : ℤ => ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K)) (X := (Set.Icc (1 : ℤ) x : Set ℤ)) (u := m))).mpr ⟨by simpa only [Finset.mem_Icc, Set.mem_Icc] using hK4, s24_3_3⟩
      -- 24.3.5. mun:in-union-left, from 24.3.4
      exact (Parley.Items.Stdlib.Sets.mun_in_union_left (Y := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K}) (Z := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m)}) (u := m) s24_3_4)
  -- 25. def:subset, from 24
  have s25 : (Set.Icc (1 : ℤ) x : Set ℤ) ⊆ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K} ∪ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m)} := ((Parley.Items.Stdlib.Sets.def_subset (X := (Set.Icc (1 : ℤ) x : Set ℤ)) (Y := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K} ∪ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m)}))).mpr (by simpa only [Finset.mem_Icc, Set.mem_Icc] using s24)
  -- 26. mun:range-finite
  have s26 : (Set.Icc (1 : ℤ) x : Set ℤ).Finite := by exact (Parley.Items.Stdlib.Sums.mun_range_finite (a := (1 : ℤ)) (b := x))
  -- 27. mun:set-builder-subset
  have s27 : {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K} ⊆ (Set.Icc (1 : ℤ) x : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun m : ℤ => ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K)) (X := (Set.Icc (1 : ℤ) x : Set ℤ)))
  -- 28. mun:finite-part, from 26, 27
  have s28 : {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K}.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := (Set.Icc (1 : ℤ) x : Set ℤ)) (Y := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K}) s26 s27)
  -- 29. mun:set-builder-subset
  have s29 : {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m)} ⊆ (Set.Icc (1 : ℤ) x : Set ℤ) := by exact (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun m : ℤ => ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m))) (X := (Set.Icc (1 : ℤ) x : Set ℤ)))
  -- 30. mun:finite-part, from 26, 29
  have s30 : {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m)}.Finite := by exact (Parley.Items.Stdlib.Counting.mun_finite_part (X := (Set.Icc (1 : ℤ) x : Set ℤ)) (Y := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m)}) s26 s29)
  -- 31. inequalities, from 19, 21
  have r1180_1 : 0 ≤ ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K}.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K}) s28)
  have r1180_2 : 0 ≤ ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m)}.ncard : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m)}) s30)
  have s31 : ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K}.ncard : ℚ) + ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m)}.ncard : ℚ) ≤ (q : ℚ) * 2 ^ K.toNat + (x : ℚ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + x) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ))) := by linarith only [s19, (show ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K}.ncard : ℚ) ≤ (q : ℚ) * 2 ^ K.toNat by exact_mod_cast s21)]
  -- 32. mun:less-scaled, from 17
  have r1187_2 : x > 0 := by exact hD3_pos
  have s32 : (x : ℚ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + x) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ))) < (x : ℚ) * (1 / 2) := by exact ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + x) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ))) (y := (1 / 2 : ℚ)) (c := (x : ℚ)) (by exact_mod_cast r1187_2))).mp s17
  -- 33. inequalities
  have s33 : (x : ℚ) * (1 / 2) + (x : ℚ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + x) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ))) < (x : ℚ) * (1 / 2) + (x : ℚ) * (1 / 2) := by linarith only [s32]
  -- 34. calculation
  have s34 : x < x := by
    have hyp := by
      calc (x : ℚ) = ((Set.Icc (1 : ℤ) x : Set ℤ).ncard : ℚ) := by exact_mod_cast (Parley.Items.Stdlib.Counting.mun_range_size (n := x) (le_of_lt hD3_pos)).symm
        _ ≤ (({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K} ∪ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m)}).ncard : ℚ) := by (have hyp := (Parley.Items.Stdlib.Counting.mun_card_subset (A := (Set.Icc (1 : ℤ) x : Set ℤ)) (B := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K} ∪ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m)}) s25); simp only [← Set.Finite.cast_ncard_eq ((s26 : ((Set.Icc (1 : ℤ) x : Set ℤ) : Set ℤ).Finite)), ← Set.Finite.cast_ncard_eq (((s28).union (s30) : ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K} ∪ {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m)} : Set ℤ).Finite))] at hyp ⊢; exact_mod_cast hyp)
        _ ≤ ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K}.ncard : ℚ) + ({m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m)}.ncard : ℚ) := by exact_mod_cast (Parley.Proofs.Setmm.SizeOfUnion.SizeOfUnion.size_of_union (A := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ m → p ≤ K}) (B := {m ∈ (Set.Icc (1 : ℤ) x : Set ℤ) | ∃ p : ℤ, p ∈ Finset.Icc (K + 1) (K + x) ∧ (Nat.Prime p.toNat ∧ p ∣ m)}) s28 s30)
        _ ≤ (q : ℚ) * 2 ^ K.toNat + (x : ℚ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + x) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ))) := s31
        _ = (x : ℚ) * (1 / 2) + (x : ℚ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + x) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ))) := congrArg (fun t : ℚ => t + (x : ℚ) * ((∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) (K + x) : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) - (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) K : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)))) s23
        _ < (x : ℚ) * (1 / 2) + (x : ℚ) * (1 / 2) := s33
        _ = (x : ℚ) := by ring1
    exact_mod_cast hyp
  -- 35. inequalities
  have s35 : ¬ x < x := by linarith
  exact s35 s34

end Parley.Proofs.Wiedijk.PrimeReciprocals.PrimeReciprocalsUnbounded
