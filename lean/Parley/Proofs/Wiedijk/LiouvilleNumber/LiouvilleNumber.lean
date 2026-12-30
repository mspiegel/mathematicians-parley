module

public import Counting
public import Polynomials
public import Reasoning
public import Batteries.Classes.RatCast
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.NatFactorial
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Polynomials
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.Liouville.Liouville
public import Parley.Proofs.Wiedijk.LiouvilleNumber.LaterAtLeast
public import Parley.Proofs.Wiedijk.LiouvilleNumber.LaterAtMost
public import Parley.Proofs.Wiedijk.LiouvilleNumber.PartialSumReal
public import Parley.Proofs.Wiedijk.LiouvilleNumber.PartialSumStep
public import Parley.Proofs.Wiedijk.LiouvilleNumber.PartialSumsIncrease
public import Parley.Proofs.Wiedijk.LiouvilleNumber.ScaledSumInteger
public import Parley.Stdlib.Sequences.LimitAtLeast
public import Parley.Stdlib.Sequences.LimitAtMost
public import Parley.Stdlib.Sequences.MonotoneLimit
public import Parley.Stdlib.Sequences.SeriesValue

/-! Written from proofs/wiedijk/liouville-number.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.LiouvilleNumber.LiouvilleNumber

theorem liouville_number :
    Transcendental ℤ ((LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ b : ℤ, 0 < b → b ≥ N → abs ((∑ a ∈ Finset.Icc (1 : ℤ) b, (1 / 2 ^ LeanBridges.Counting.factorial a : ℝ)) - L) < ε))) : ℝ) : ℂ) := by
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. proof
  have s2 : ∀ n : ℤ, 0 < n → (∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) ≤ (∑ k ∈ Finset.Icc (1 : ℤ) (n + 1), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) := by
    intro n hK2
    -- 2.1. lem:partial-sums-increase
    have s2_1 : ∀ j : ℤ, 0 ≤ j → (∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) ≤ (∑ k ∈ Finset.Icc (1 : ℤ) (n + j), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) := by exact (Parley.Proofs.Wiedijk.LiouvilleNumber.PartialSumsIncrease.partial_sums_increase (n := n) hK2)
    -- 2.2. instantiate j := 1 in line 2.1
    exact (s2_1 (1 : ℤ) (by norm_num))
  -- 3. calculation
  have s3 : (∑ k ∈ Finset.Icc (1 : ℤ) (1 : ℤ), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) = 1 / 2 := by
    calc (∑ k ∈ Finset.Icc (1 : ℤ) (1 : ℤ), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) = (∑ k ∈ Finset.Icc (1 : ℤ) (1 : ℤ), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) := rfl
      _ = 1 / 2 ^ LeanBridges.Counting.factorial (1 : ℤ) := by exact (Parley.Items.Stdlib.Sums.mun_sum_single (t := (fun k : ℤ => (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ))) (a := (1 : ℤ)))
      _ = 1 / 2 := by norm_num
  -- 4. arithmetic
  have s4 : (2 / 2 ^ LeanBridges.Counting.factorial (1 + 1 : ℤ) : ℚ) = 1 / 2 := by norm_num [Nat.factorial]
  -- 5. inequalities, from 3, 4
  have s5 : (∑ k ∈ Finset.Icc (1 : ℤ) (1 : ℤ), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) + 2 / 2 ^ LeanBridges.Counting.factorial (1 + 1 : ℤ) = 1 := by linarith only [s3, s4]
  -- 6. lem:later-at-most n := 1
  have s6 : ∀ i : ℤ, 0 < i → i ≥ 1 → (∑ k ∈ Finset.Icc (1 : ℤ) i, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) ≤ (∑ k ∈ Finset.Icc (1 : ℤ) (1 : ℤ), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) + 2 / 2 ^ LeanBridges.Counting.factorial (1 + 1 : ℤ) := by exact (Parley.Proofs.Wiedijk.LiouvilleNumber.LaterAtMost.later_at_most (n := (1 : ℤ)) (by norm_num))
  -- 7. proof
  have s7 : ∀ n : ℤ, 0 < n → (∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) ≤ 1 := by
    intro n hK3
    -- 7.1. calculation
    calc (∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) ≤ (∑ k ∈ Finset.Icc (1 : ℤ) (1 : ℤ), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) + 2 / 2 ^ LeanBridges.Counting.factorial (1 + 1 : ℤ) := by exact (s6 n hK3 hK3)
      _ = 1 := s5
  -- 8. obtain L: thm:monotone-limit x := (n ∈ ℕ ↦ s(n)), B := 1, from 2, 7
  obtain ⟨L, s8⟩ := (Parley.Stdlib.Sequences.MonotoneLimit.monotone_limit (x := (fun n : ℤ => ∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ))) (by intro n h_n; exact by have hyp := (Rat.cast_le (K := ℝ)).mpr (s2 n h_n); simp only [Rat.cast_sum, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at hyp; push_cast at hyp ⊢; exact hyp) (B := (1 : ℝ)) (by intro n h_n; exact by have hyp := (Rat.cast_le (K := ℝ)).mpr (s7 n h_n); simp only [Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at hyp; push_cast at hyp ⊢; exact hyp))
  -- 9. contradiction
  have s9 : ¬ IsAlgebraic ℤ (L : ℂ) := by
    intro hS
    -- 9.1. obtain F: thm:algebraic-root α := L, from S
    obtain ⟨F, _, ⟨⟨s9_1c, s9_1a⟩, s9_1b⟩⟩ := (Parley.Items.Stdlib.Polynomials.thm_algebraic_root (α := (L : ℂ)) hS)
    have hD1_kind : 0 < (LeanBridges.Polynomials.degree F : ℤ) := by exact s9_1a
    set! N : ℤ := (LeanBridges.Polynomials.degree F : ℤ) with hD1
    have hD1_pos := hD1_kind
    -- 9.2. obtain c: thm:liouville α := L, from D1, 9.1
    obtain ⟨c, ⟨s9_2a, s9_2b⟩⟩ := (Parley.Proofs.Wiedijk.Liouville.Liouville.liouville (F := F) s9_1c (N := N) hD1_pos (by rw [hD1]) (α := L) s9_1b)
    -- 9.3. obtain m: thm:archimedean-natural x := 2/c
    have r461_1 : c ≠ 0 := ne_of_gt (by linarith only [s9_2a])
    obtain ⟨m, s9_3a, s9_3b⟩ := (Parley.Items.Stdlib.Numbers.thm_archimedean_natural (x := 2 / c))
    have hD2_kind : 0 < m + N := by exact (Parley.Items.Stdlib.Numbers.mun_nat_closure_1 (a := m) s9_3a (b := N) hD1_pos)
    set! r : ℤ := m + N with hD2
    have hD2_pos := hD2_kind
    -- 9.4. mun:factorial-nat n := r
    have s9_4 : 0 < (LeanBridges.Counting.factorial r : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_factorial_nat (n := r) (le_of_lt hD2_pos))
    have hD3_kind : (0 : ℤ) < 2 ^ LeanBridges.Counting.factorial r := by exact (Parley.Items.Stdlib.Numbers.mun_power_nat (a := (2 : ℤ)) (by norm_num) (m := (LeanBridges.Counting.factorial r : ℤ)) (Nat.cast_nonneg _))
    set! d : ℤ := (2 ^ LeanBridges.Counting.factorial r : ℤ) with hD3
    have hD3_pos := hD3_kind
    -- 9.5. lem:scaled-sum-integer
    have s9_5 : ∀ n : ℤ, 0 < n → (∃ m : ℤ, (m : ℚ) = 2 ^ LeanBridges.Counting.factorial n * (∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ))) := by exact Parley.Proofs.Wiedijk.LiouvilleNumber.ScaledSumInteger.scaled_sum_integer
    -- 9.6. instantiate n := r in line 9.5
    have s9_6 : ∃ m : ℤ, (m : ℚ) = 2 ^ LeanBridges.Counting.factorial r * (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) := by exact (s9_5 r hD2_pos)
    -- 9.7. substitute 2^(r!) = d (D3) into line 9.6
    have s9_7 : ∃ m : ℤ, (m : ℚ) = (d : ℚ) * (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) := by
      have e_w : 2 ^ LeanBridges.Counting.factorial r = (d : ℚ) := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) hD3.symm; push_cast at hyp; linear_combination hyp
      exact Eq.subst (motive := (fun t : ℚ => ∃ m : ℤ, (m : ℚ) = t * (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)))) e_w s9_6
    -- 9.8. instantiate p := d·s(r), q := d in line 9.2, from 9.7
    have s9_8 : L = (d : ℝ) * (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ)) / (d : ℝ) ∨ c / (d : ℝ) ^ N.toNat < abs (L - (d : ℝ) * (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ)) / (d : ℝ)) := by rw [← (by have hyp := congrArg (fun x => ((x : ℚ) : ℝ)) (Classical.choose_spec s9_7); push_cast at hyp ⊢; exact hyp : ((Classical.choose s9_7 : ℤ) : ℝ) = (d : ℝ) * (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ)))]; (exact_mod_cast (s9_2b (Classical.choose s9_7) d hD3_pos))
    -- 9.9. substitute
    have s9_9 : L = (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ)) ∨ c / (d : ℝ) ^ N.toNat < abs (L - (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ))) := by
      have c1 : (d : ℚ) * (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) / (d : ℚ) = (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) := by have hz1 : (d : ℚ) ≠ 0 := (by positivity); field
      have row1 : L = (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ)) ∨ c / (d : ℝ) ^ N.toNat < abs (L - (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ))) := by
        have e_w : (d : ℝ) * (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ)) / (d : ℝ) = (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ)) := by have hyp := congrArg (fun x : ℚ => (x : ℝ)) c1; push_cast at hyp ⊢; linear_combination hyp
        exact Eq.subst (motive := (fun t : ℝ => L = t ∨ c / (d : ℝ) ^ N.toNat < abs (L - t))) e_w s9_8
      exact row1
    -- 9.10. lem:later-at-least n := r
    have s9_10 : ∀ i : ℤ, 0 < i → i ≥ r + 1 → (∑ k ∈ Finset.Icc (1 : ℤ) (r + 1), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) ≤ (∑ k ∈ Finset.Icc (1 : ℤ) i, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) := by exact (Parley.Proofs.Wiedijk.LiouvilleNumber.LaterAtLeast.later_at_least (n := r) hD2_pos)
    -- 9.11. lem:partial-sum-step n := r
    have s9_11 : (∑ k ∈ Finset.Icc (1 : ℤ) (r + 1), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) = (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) + 1 / 2 ^ LeanBridges.Counting.factorial (r + 1) := by exact (Parley.Proofs.Wiedijk.LiouvilleNumber.PartialSumStep.partial_sum_step (n := r) hD2_pos)
    have hD4_kind : (0 : ℤ) < 2 ^ LeanBridges.Counting.factorial (r + 1) := by exact (Parley.Items.Stdlib.Numbers.mun_power_nat (a := (2 : ℤ)) (by norm_num) (m := (LeanBridges.Counting.factorial (r + 1) : ℤ)) (Nat.cast_nonneg _))
    set! e : ℤ := (2 ^ LeanBridges.Counting.factorial (r + 1) : ℤ) with hD4
    have hD4_pos := hD4_kind
    -- 9.12. substitute 2^((r + 1)!) = e (D4) into line 9.11
    have s9_12 : (∑ k ∈ Finset.Icc (1 : ℤ) (r + 1), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) = (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) + 1 / (e : ℚ) := by
      have e_w : 2 ^ LeanBridges.Counting.factorial (r + 1) = (e : ℚ) := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) hD4.symm; push_cast at hyp; linear_combination hyp
      exact Eq.subst (motive := (fun t : ℚ => (∑ k ∈ Finset.Icc (1 : ℤ) (r + 1), (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) = (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) + 1 / t)) e_w s9_11
    -- 9.13. mun:reciprocal-positive x := e
    have r507_1 : e > 0 := by linarith only [hD4_pos, hD4]
    have s9_13 : 1 / (e : ℚ) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_reciprocal_positive (x := (e : ℚ)) (by exact_mod_cast r507_1))
    -- 9.14. inequalities
    have s9_14 : (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) < (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) + 1 / (e : ℚ) := by linarith only [s9_13]
    -- 9.15. calculation
    have s9_15 : (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ)) < L := by
      calc (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ)) < (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ)) + 1 / (e : ℝ) := (show (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ)) < (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ)) + 1 / (e : ℝ) by have hyp := (Rat.cast_lt (K := ℝ)).mpr s9_14; simp only [Rat.cast_sum, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at hyp; exact hyp)
        _ = (∑ k ∈ Finset.Icc (1 : ℤ) (r + 1), (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ)) := by have hyp := (Rat.cast_inj (α := ℝ)).mpr s9_12.symm; simp only [Rat.cast_sum, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at hyp; push_cast at hyp ⊢; exact hyp
        _ ≤ L := by exact (Parley.Stdlib.Sequences.LimitAtLeast.limit_at_least (x := (fun n : ℤ => ∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ))) (L := L) s8 (B := ∑ k ∈ Finset.Icc (1 : ℤ) (r + 1), (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ)) (N := r + 1) (add_pos (hD2_pos) (by norm_num)) (by intro n h_n h_3; exact by have hyp := (Rat.cast_le (K := ℝ)).mpr (s9_10 n h_n h_3); simp only [Rat.cast_sum, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at hyp; push_cast at hyp ⊢; exact hyp))
    -- 9.16. inequalities
    have s9_16 : L ≠ (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ)) := by linarith only [s9_15]
    -- 9.17. lem:later-at-most n := r
    have s9_17 : ∀ i : ℤ, 0 < i → i ≥ r → (∑ k ∈ Finset.Icc (1 : ℤ) i, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) ≤ (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) + 2 / 2 ^ LeanBridges.Counting.factorial (r + 1) := by exact (Parley.Proofs.Wiedijk.LiouvilleNumber.LaterAtMost.later_at_most (n := r) hD2_pos)
    -- 9.18. substitute 2^((r + 1)!) = e (D4) into line 9.17
    have s9_18 : ∀ i : ℤ, 0 < i → i ≥ r → (∑ k ∈ Finset.Icc (1 : ℤ) i, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) ≤ (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) + 2 / (e : ℚ) := by
      have e_w : 2 ^ LeanBridges.Counting.factorial (r + 1) = (e : ℚ) := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) hD4.symm; push_cast at hyp; linear_combination hyp
      exact Eq.subst (motive := (fun t : ℚ => ∀ i : ℤ, 0 < i → i ≥ r → (∑ k ∈ Finset.Icc (1 : ℤ) i, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) ≤ (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℚ)) + 2 / t)) e_w s9_17
    -- 9.19. thm:limit-at-most x := (n ∈ ℕ ↦ s(n)), B := s(r) + 2/e, N := r, from 8, 9.18
    have s9_19 : L ≤ (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ)) + 2 / (e : ℝ) := by exact (Parley.Stdlib.Sequences.LimitAtMost.limit_at_most (x := (fun n : ℤ => ∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ))) (L := L) s8 (B := (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ)) + 2 / (e : ℝ)) (N := r) hD2_pos (by intro n h_n h_3; exact by have hyp := (Rat.cast_le (K := ℝ)).mpr (s9_18 n h_n h_3); simp only [Rat.cast_sum, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at hyp; push_cast at hyp ⊢; exact hyp))
    -- 9.20. mun:quotient-positive x := 2, y := e
    have r544_1 : e > 0 := by linarith only [hD4_pos, hD4]
    have s9_20 : 2 / (e : ℚ) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := (2 : ℚ)) (y := (e : ℚ)) (by norm_num) (by exact_mod_cast r544_1))
    -- 9.21. inequalities
    have s9_21 : -(2 / (e : ℚ)) ≤ 0 := by linarith only [s9_20]
    -- 9.22. inequalities
    have s9_22 : (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ)) ≤ L := by linarith only [s9_15]
    -- 9.23. inequalities, from 9.21, 9.22
    have s9_23 : (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ)) - 2 / (e : ℝ) ≤ L := by linarith only [(show -(2 / (e : ℝ)) ≤ 0 by have hyp := (Rat.cast_le (K := ℝ)).mpr s9_21; simp only [Rat.cast_div, Rat.cast_neg, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_intCast] at hyp; exact hyp), s9_22]
    -- 9.24. calculation
    have s9_24 : c / (d : ℝ) ^ N.toNat < 2 / (e : ℝ) := by
      calc c / (d : ℝ) ^ N.toNat < abs (L - (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ))) := by exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism_left (P := L = (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ))) (Q := c / (d : ℝ) ^ N.toNat < abs (L - (∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ)))) s9_9 s9_16)
        _ ≤ 2 / (e : ℝ) := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_le (x := L) (c := ∑ k ∈ Finset.Icc (1 : ℤ) r, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ)) (δ := 2 / (e : ℝ)))).mpr ⟨s9_23, s9_19⟩
    have hD5_kind : (0 : ℤ) < 2 ^ ((LeanBridges.Counting.factorial r : ℤ) * N).toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_nat (a := (2 : ℤ)) (by norm_num) (m := (LeanBridges.Counting.factorial r : ℤ) * N) (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD1_pos)))
    set! Q : ℤ := (2 ^ ((LeanBridges.Counting.factorial r : ℤ) * N).toNat : ℤ) with hD5
    have hD5_pos := hD5_kind
    have hD6_kind : (0 : ℤ) < 2 ^ ((LeanBridges.Counting.factorial r : ℤ) * (m + 1)).toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_nat (a := (2 : ℤ)) (by norm_num) (m := (LeanBridges.Counting.factorial r : ℤ) * (m + 1)) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (le_of_lt s9_3a) (by norm_num))))
    set! R : ℤ := (2 ^ ((LeanBridges.Counting.factorial r : ℤ) * (m + 1)).toNat : ℤ) with hD6
    have hD6_pos := hD6_kind
    -- 9.25. mun:power-of-power a := 2, m := r!, n := N
    have s9_25 : (2 ^ ((LeanBridges.Counting.factorial r : ℤ) * N).toNat : ℤ) = (2 ^ LeanBridges.Counting.factorial r) ^ N.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_of_power (a := (2 : ℤ)) (m := (LeanBridges.Counting.factorial r : ℤ)) (Nat.cast_nonneg _) (n := N) (le_of_lt hD1_pos))
    -- 9.26. algebra, from D3, D5, 9.25
    have s9_26 : d ^ N.toNat = Q := by
      simp only [hD3, hD5] at ⊢
      push_cast at ⊢
      linear_combination (-1) * s9_25
    -- 9.27. def:factorial n := r
    have s9_27 : (LeanBridges.Counting.factorial (r + 1) : ℤ) = (LeanBridges.Counting.factorial r : ℤ) * (r + 1) := by exact (Parley.Items.Stdlib.Counting.def_factorial_3 (n := r) (le_of_lt hD2_pos))
    -- 9.28. algebra, from D2
    have s9_28 : (LeanBridges.Counting.factorial r : ℤ) * (r + 1) = (LeanBridges.Counting.factorial r : ℤ) * N + (LeanBridges.Counting.factorial r : ℤ) * (m + 1) := by
      simp only [hD2] at ⊢
      push_cast at ⊢
      ring1
    -- 9.29. calculation
    have s9_29 : e = Q * R := by
      calc e = 2 ^ LeanBridges.Counting.factorial (r + 1) := by simp (disch := omega) only [hD4]
        _ = 2 ^ ((LeanBridges.Counting.factorial r : ℤ) * (r + 1)).toNat := by
            have e_nat : LeanBridges.Counting.factorial (r + 1) = ((LeanBridges.Counting.factorial r : ℤ) * (r + 1)).toNat := by (have hyp := s9_27; omega)
            (have hyp := congrArg (fun t : ℕ => ((2 ^ t) : ℤ)) e_nat; push_cast at hyp ⊢; exact_mod_cast hyp)
        _ = 2 ^ ((LeanBridges.Counting.factorial r : ℤ) * N + (LeanBridges.Counting.factorial r : ℤ) * (m + 1)).toNat := by (have hyp := congrArg (fun t : ℤ => ((2 ^ t.toNat) : ℤ)) s9_28; push_cast at hyp ⊢; exact_mod_cast hyp)
        _ = 2 ^ ((LeanBridges.Counting.factorial r : ℤ) * N).toNat * 2 ^ ((LeanBridges.Counting.factorial r : ℤ) * (m + 1)).toNat := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_sum (a := (2 : ℤ)) (m := (LeanBridges.Counting.factorial r : ℤ) * N) (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hD1_pos)) (n := (LeanBridges.Counting.factorial r : ℤ) * (m + 1)) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (le_of_lt s9_3a) (by norm_num))))
        _ = Q * R := by simp only [hD5, hD6] at ⊢
    -- 9.30. substitute
    have s9_30 : c / (Q : ℝ) < 2 / ((Q : ℝ) * (R : ℝ)) := by
      have c1 : d ^ N.toNat = Q := congrArg (fun t : ℤ => t) s9_26
      have row1 : c / (Q : ℝ) < 2 / (e : ℝ) := by
        have e_w : (d : ℝ) ^ N.toNat = (Q : ℝ) := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) c1; push_cast at hyp; linear_combination hyp
        exact Eq.subst (motive := (fun t : ℝ => c / t < 2 / (e : ℝ))) e_w s9_24
      have c2 : e = Q * R := congrArg (fun t : ℤ => t) s9_29
      have row2 : c / (Q : ℝ) < 2 / ((Q : ℝ) * (R : ℝ)) := by
        have e_w : (e : ℝ) = (Q : ℝ) * (R : ℝ) := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) c2; push_cast at hyp; linear_combination hyp
        exact Eq.subst (motive := (fun t : ℝ => c / (Q : ℝ) < 2 / t)) e_w row1
      exact row2
    -- 9.31. mun:product-positive x := Q, y := R
    have r604_1 : Q > 0 := by linarith only [hD5_pos, hD5]
    have r604_2 : R > 0 := by linarith only [hD6_pos, hD6]
    have s9_31 : Q * R > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_positive (x := Q) (y := R) r604_1 r604_2)
    -- 9.32. mun:cross-multiplied-order a := c, b := Q·R, c := 2, d := Q, from 9.30, 9.31
    have r609_1 : Q > 0 := by linarith only [hD5_pos, hD5]
    have s9_32 : c * ((Q : ℝ) * (R : ℝ)) < 2 * (Q : ℝ) := ((Parley.Items.Stdlib.Numbers.mun_cross_multiplied_order (a := c) (b := (Q : ℝ) * (R : ℝ)) (by exact_mod_cast s9_31) (c := (2 : ℝ)) (d := (Q : ℝ)) (by exact_mod_cast r609_1))).mpr s9_30
    -- 9.33. inequalities
    have s9_33 : (Q : ℝ) * (c * (R : ℝ)) < (Q : ℝ) * 2 := by linarith only [s9_32]
    -- 9.34. mun:less-scaled x := c·R, y := 2, c := Q, from 9.33
    have r618_1 : Q > 0 := by linarith only [hD5_pos, hD5]
    have s9_34 : c * (R : ℝ) < 2 := ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := c * (R : ℝ)) (y := (2 : ℝ)) (c := (Q : ℝ)) (by exact_mod_cast r618_1))).mpr s9_33
    -- 9.35. inequalities
    have s9_35 : c * (R : ℝ) ≤ 2 := by linarith only [s9_34]
    -- 9.36. inequalities, from 9.4
    have s9_36 : 1 ≤ (LeanBridges.Counting.factorial r : ℤ) := by linarith only [s9_4]
    -- 9.37. mun:multiply-le-nonneg x := 1, y := r!, c := m + 1, from 9.36
    have r630_1 : m + 1 ≥ 0 := by linarith only [s9_3a]
    have s9_37 : 1 * (m + 1) ≤ (LeanBridges.Counting.factorial r : ℤ) * (m + 1) := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le_nonneg (x := (1 : ℤ)) (y := (LeanBridges.Counting.factorial r : ℤ)) (c := m + 1) s9_36 r630_1)
    -- 9.38. inequalities
    have s9_38 : m + 1 ≤ (LeanBridges.Counting.factorial r : ℤ) * (m + 1) := by linarith only [(show m + 1 ≤ (LeanBridges.Counting.factorial r : ℤ) * (m + 1) by simpa only [one_mul] using s9_37)]
    -- 9.39. mun:power-exponent-le a := 2, m := m + 1, n := r!·(m + 1), from 9.38
    have s9_39 : (2 ^ (m + 1).toNat : ℤ) ≤ 2 ^ ((LeanBridges.Counting.factorial r : ℤ) * (m + 1)).toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_exponent_le (a := (2 : ℤ)) (m := m + 1) (add_nonneg (le_of_lt s9_3a) (by norm_num)) (n := (LeanBridges.Counting.factorial r : ℤ) * (m + 1)) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (le_of_lt s9_3a) (by norm_num))) (by norm_num) s9_38)
    -- 9.40. substitute 2^(r!·(m + 1)) = R (D6) into line 9.39
    have s9_40 : 2 ^ (m + 1).toNat ≤ R := Eq.subst (motive := (fun t : ℤ => 2 ^ (m + 1).toNat ≤ t)) hD6.symm s9_39
    -- 9.41. inequalities
    have s9_41 : m < 1 + 1 * (m + 1) := by
      refine (show m < 1 + 1 * (m + 1) ↔ m < 1 + (m + 1) by simp only [one_mul]).mpr ?_
      linarith
    -- 9.42. calculation
    have s9_42 : m < R := by
      calc m < 1 + 1 * (m + 1) := s9_41
        _ ≤ (1 + 1) ^ (m + 1).toNat := by exact (Parley.Items.Stdlib.Numbers.thm_bernoulli_inequality (x := (1 : ℤ)) (n := m + 1) (add_nonneg (le_of_lt s9_3a) (by norm_num)) (by norm_num))
        _ = 2 ^ (m + 1).toNat := by norm_num
        _ ≤ R := s9_40
    -- 9.43. transitivity, from 9.3, 9.42
    have r655_1 : c ≠ 0 := ne_of_gt (by linarith only [s9_2a])
    have s9_43 : 2 / c < (R : ℝ) := by exact lt_trans s9_3b (show (m : ℝ) < (R : ℝ) by exact_mod_cast s9_42)
    -- 9.44. calculation
    have r659_1 : c ≠ 0 := ne_of_gt (by linarith only [s9_2a])
    have s9_44 : 2 < c * (R : ℝ) := by
      calc (2 : ℝ) = c * (2 / c) := by have hz1 : c ≠ 0 := r659_1; field
        _ < c * (R : ℝ) := by exact ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := 2 / c) (y := (R : ℝ)) (c := c) s9_2a)).mp s9_43
    -- 9.45. inequalities, from 9.35
    have s9_45 : ¬ 2 < c * (R : ℝ) := by linarith only [s9_35]
    exact s9_45 s9_44
  -- 10. def:transcendental, from 9
  have s10 : Transcendental ℤ (L : ℂ) := ((Parley.Items.Stdlib.Polynomials.def_transcendental (α := (L : ℂ)))).mpr s9
  -- 11. proof
  -- what this block shows, Lean's types give
  -- 12. restate D0, 8
  have s12 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (1 : ℤ) a, (1 / 2 ^ LeanBridges.Counting.factorial k : ℝ)) - L) < ε)) := by exact s8
  -- 13. thm:series-value t := (k ∈ ℕ ↦ 1/2^(k!)), from 12
  have s13 : LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ b : ℤ, 0 < b → b ≥ N → abs ((∑ a ∈ Finset.Icc (1 : ℤ) b, (1 / 2 ^ LeanBridges.Counting.factorial a : ℝ)) - L) < ε))) = L := by exact (Parley.Stdlib.Sequences.SeriesValue.series_value (t := (fun k : ℤ => 1 / 2 ^ LeanBridges.Counting.factorial k)) (L := L) s12)
  -- 14. substitute
  have c1 : L = LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ b : ℤ, 0 < b → b ≥ N → abs ((∑ a ∈ Finset.Icc (1 : ℤ) b, (1 / 2 ^ LeanBridges.Counting.factorial a : ℝ)) - L) < ε))) := congrArg (fun t : ℝ => t) s13.symm
  have row1 : Transcendental ℤ ((LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ b : ℤ, 0 < b → b ≥ N → abs ((∑ a ∈ Finset.Icc (1 : ℤ) b, (1 / 2 ^ LeanBridges.Counting.factorial a : ℝ)) - L) < ε))) : ℝ) : ℂ) := Eq.subst (motive := (fun t : ℝ => Transcendental ℤ (t : ℂ))) c1 s10
  exact row1

end Parley.Proofs.Wiedijk.LiouvilleNumber.LiouvilleNumber
