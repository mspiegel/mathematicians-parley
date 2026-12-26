module

public import Counting
public import Functions
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Logarithms
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Identities.ExponentialSeries.LimitOfExponentialSums
public import Parley.Proofs.Wiedijk.Derangements.Derangements
public import Parley.Stdlib.Sequences.LimitOfEqualTerms

/-! Written from proofs/wiedijk/derangements.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Derangements.DerangementLimit

theorem derangement_limit (D : ℤ → Set (ℤ → ℤ)) (hD1 : ∀ n : ℤ, 0 < n → D n = {σ ∈ LeanBridges.Functions.functions_from (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc (1 : ℤ) n : Set ℤ) | (Set.MapsTo σ (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc (1 : ℤ) n : Set ℤ) ∧ Set.InjOn σ (Set.Icc (1 : ℤ) n : Set ℤ) ∧ Set.SurjOn σ (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc (1 : ℤ) n : Set ℤ)) ∧ (∀ x : ℤ, x ∈ Finset.Icc 1 n → σ x ≠ x)}) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (((D a).ncard : ℝ) / (LeanBridges.Counting.factorial a : ℝ) - 1 / Real.exp 1) < ε))) := by
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. proof
  have s2 : ∀ n : ℤ, 0 < n → ((D n).ncard : ℚ) / (LeanBridges.Counting.factorial n : ℚ) = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((-1) ^ k.toNat / (LeanBridges.Counting.factorial k : ℚ) : ℚ)) := by
    intro n hK2
    -- 2.1. mun:range-size
    have s2_1 : ((Set.Icc (1 : ℤ) n : Set ℤ).ncard : ℤ) = n := by exact (Parley.Items.Stdlib.Counting.mun_range_size (n := n) (le_of_lt hK2))
    -- 2.2. thm:derangements A := {1, …, n}, from D1, 2.1
    have s2_2 : ((D n).ncard : ℚ) = (LeanBridges.Counting.factorial n : ℚ) * (∑ k ∈ Finset.Icc (0 : ℤ) n, ((-1) ^ k.toNat / (LeanBridges.Counting.factorial k : ℚ) : ℚ)) := by
      rw [hD1 _ hK2]
      have hI : ({σ ∈ LeanBridges.Functions.functions_from (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc (1 : ℤ) n : Set ℤ) | (Set.MapsTo σ (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc (1 : ℤ) n : Set ℤ) ∧ Set.InjOn σ (Set.Icc (1 : ℤ) n : Set ℤ) ∧ Set.SurjOn σ (Set.Icc (1 : ℤ) n : Set ℤ) (Set.Icc (1 : ℤ) n : Set ℤ)) ∧ (∀ x : ℤ, x ∈ Finset.Icc 1 n → σ x ≠ x)}.ncard : ℚ) = (LeanBridges.Counting.factorial n : ℚ) * (∑ k ∈ Finset.Icc (0 : ℤ) n, ((-1) ^ k.toNat / (LeanBridges.Counting.factorial k : ℚ) : ℚ)) := by (have hyp := ((Parley.Proofs.Wiedijk.Derangements.Derangements.derangements (A := (Set.Icc (1 : ℤ) n : Set ℤ)) (n := n) (le_of_lt hK2) (by (have hyp := congrArg Int.toNat (s2_1); rw [Int.toNat_natCast] at hyp; rw [← Set.Finite.cast_ncard_eq ((Set.finite_of_ncard_ne_zero (fun h0 => by have hyp := s2_1; rw [h0] at hyp; exact ne_of_lt ((hK2 : 0 < n)) (by exact_mod_cast hyp)) : ((Set.Icc (1 : ℤ) n : Set ℤ) : Set ℤ).Finite)), hyp])))); simp only [Finset.mem_Icc]; exact hyp)
      exact hI
    -- 2.3. calculation
    calc ((D n).ncard : ℚ) / (LeanBridges.Counting.factorial n : ℚ) = (LeanBridges.Counting.factorial n : ℚ) * (∑ k ∈ Finset.Icc (0 : ℤ) n, ((-1) ^ k.toNat / (LeanBridges.Counting.factorial k : ℚ) : ℚ)) / (LeanBridges.Counting.factorial n : ℚ) := congrArg (fun t : ℚ => t / (LeanBridges.Counting.factorial n : ℚ)) s2_2
      _ = (∑ k ∈ Finset.Icc (0 : ℤ) n, ((-1) ^ k.toNat / (LeanBridges.Counting.factorial k : ℚ) : ℚ)) := by have hz1 : (LeanBridges.Counting.factorial n : ℚ) ≠ 0 := (by positivity); field
  -- 3. proof
  -- what this block shows, Lean's types give
  -- 4. proof
  have s4 : ∀ n : ℤ, 0 < n → n ≥ 1 → (∑ k ∈ Finset.Icc (0 : ℤ) n, ((-1) ^ k.toNat / (LeanBridges.Counting.factorial k : ℚ) : ℚ)) = ((D n).ncard : ℚ) / (LeanBridges.Counting.factorial n : ℚ) := by
    intro n hK4
    intro hA1
    -- 4.1. restate 2
    exact (s2 n hK4).symm
  -- 5. thm:limit-of-exponential-sums x := −1
  have s5 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (0 : ℤ) a, ((-1) ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ) : ℝ)) - Real.exp (-1 : ℝ)) < ε)) := by exact (Parley.Proofs.Identities.ExponentialSeries.LimitOfExponentialSums.limit_of_exponential_sums (x := (-1 : ℝ)))
  -- 6. thm:limit-of-equal-terms a := (n ∈ ℕ ↦ Σ(k = 0 to n) (−1)ᵏ/k!), b := (n ∈ ℕ ↦ |D(n)|/n!), K := 1, from 4, 5
  have s6 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (((D a).ncard : ℝ) / (LeanBridges.Counting.factorial a : ℝ) - Real.exp (-1 : ℝ)) < ε)) := by exact (Parley.Stdlib.Sequences.LimitOfEqualTerms.limit_of_equal_terms (a := (fun n : ℤ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((-1) ^ k.toNat / (LeanBridges.Counting.factorial k : ℝ) : ℝ))) (b := (fun n : ℤ => ((D n).ncard : ℝ) / (LeanBridges.Counting.factorial n : ℝ))) (L := Real.exp (-1 : ℝ)) (K := (1 : ℤ)) (by norm_num) (by intro n h_n h_3; exact by have hyp := (Rat.cast_inj (α := ℝ)).mpr (s4 n h_n h_3); simp only [Rat.cast_sum, Rat.cast_div, Rat.cast_neg, Rat.cast_pow, Rat.cast_zero, Rat.cast_one, Rat.cast_intCast, Rat.cast_natCast] at hyp; push_cast at hyp ⊢; exact hyp) s5)
  -- 7. mun:exp-positive
  have s7 : Real.exp (1 : ℝ) > 0 := by exact (Parley.Items.Stdlib.Logarithms.mun_exp_positive (x := (1 : ℝ)))
  -- 8. real arithmetic
  have s8 : Real.exp (1 : ℝ) = Real.exp 1 := by
    have hv1 : Real.exp (1 : ℝ) = Real.exp 1 := by rw []
    linear_combination hv1
  -- 9. substitute exp(1) = e (line 8) into line 7
  have s9 : Real.exp 1 > 0 := Eq.subst (motive := (fun t : ℝ => t > 0)) s8 s7
  -- 10. calculation
  have s10 : Real.exp 1 * Real.exp (-1 : ℝ) = 1 := by
    calc Real.exp 1 * Real.exp (-1 : ℝ) = Real.exp (1 : ℝ) * Real.exp (-1 : ℝ) := congrArg (fun t : ℝ => t * Real.exp (-1 : ℝ)) s8.symm
      _ = Real.exp (1 + -1 : ℝ) := by (have hyp := (Parley.Items.Stdlib.Logarithms.mun_exp_sum (a := (1 : ℂ)) (b := (-1 : ℂ))).symm; simp only [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_add, ← Complex.ofReal_one, ← Complex.ofReal_neg] at hyp; exact_mod_cast hyp)
      _ = 1 := by
          have hv1 : Real.exp (1 + -1 : ℝ) = 1 := by rw [congrArg Real.exp (show (1 + -1 : ℝ) = 0 by ring1), Real.exp_zero]
          linear_combination hv1
  -- 11. calculation
  have r2796_1 : Real.exp 1 ≠ 0 := ne_of_gt (by linarith only [s9])
  have s11 : Real.exp (-1 : ℝ) = 1 / Real.exp 1 := by
    calc Real.exp (-1 : ℝ) = Real.exp 1 * Real.exp (-1 : ℝ) / Real.exp 1 := by have hz1 : Real.exp 1 ≠ 0 := r2796_1; field
      _ = 1 / Real.exp 1 := congrArg (fun t : ℝ => t / Real.exp 1) s10
  -- 12. substitute exp(−1) = 1/e (line 11) into line 6
  have r2802_1 : Real.exp 1 ≠ 0 := ne_of_gt (by linarith only [s9])
  exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (((D a).ncard : ℝ) / (LeanBridges.Counting.factorial a : ℝ) - t) < ε)))) s11 s6

end Parley.Proofs.Wiedijk.Derangements.DerangementLimit
