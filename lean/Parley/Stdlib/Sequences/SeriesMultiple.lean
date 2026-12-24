module

public import Reasoning
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sums
public import Parley.Stdlib.Sequences.LimitMultiple
public import Parley.Stdlib.Sequences.LimitOfEqualTerms
public import Parley.Stdlib.Sequences.SeriesValueFromZero

/-! Written from corpus/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Sequences.SeriesMultiple

theorem series_multiple (t : ℤ → ℝ) (c : ℝ) (L : ℝ) (hH4 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (0 : ℤ) a, (t k : ℝ)) - L) < ε))) :
    LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ b : ℤ, 0 < b → b ≥ N → abs ((∑ a ∈ Finset.Icc (0 : ℤ) b, (c * t a : ℝ)) - L) < ε))) = c * L := by
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. thm:limit-multiple a := (n ∈ ℕ ↦ Σ(k = 0 to n) t(k)), from H4
  have s2 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (c * (∑ k ∈ Finset.Icc (0 : ℤ) a, (t k : ℝ)) - c * L) < ε)) := by exact (Parley.Stdlib.Sequences.LimitMultiple.limit_multiple (a := (fun n : ℤ => ∑ k ∈ Finset.Icc (0 : ℤ) n, (t k : ℝ))) (c := c) (L := L) hH4)
  -- 3. proof
  have s3 : ∀ n : ℤ, 0 < n → n ≥ 1 → c * (∑ k ∈ Finset.Icc (0 : ℤ) n, (t k : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) n, (c * t k : ℝ)) := by
    intro n hK1
    intro hA1
    -- 3.1. mun:sum-scaled a := 0, b := n, from H1
    exact (Parley.Items.Stdlib.Sums.mun_sum_scaled (t := t) (a := (0 : ℤ)) (b := n) (c := c))
  -- 4. proof
  -- what this block shows, Lean's types give
  -- 5. proof
  -- what this block shows, Lean's types give
  -- 6. proof
  -- what this block shows, Lean's types give
  -- 7. thm:limit-of-equal-terms a := (n ∈ ℕ ↦ c·(Σ(k = 0 to n) t(k))), b := (n ∈ ℕ ↦ Σ(k = 0 to n) c·t(k)), L := c·L, K := 1, from 2, 3
  have s7 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (0 : ℤ) a, (c * t k : ℝ)) - c * L) < ε)) := by exact (Parley.Stdlib.Sequences.LimitOfEqualTerms.limit_of_equal_terms (a := (fun n : ℤ => c * (∑ k ∈ Finset.Icc (0 : ℤ) n, (t k : ℝ)))) (b := (fun n : ℤ => ∑ k ∈ Finset.Icc (0 : ℤ) n, (c * t k : ℝ))) (L := c * L) (K := (1 : ℤ)) (by norm_num) s3 s2)
  -- 8. thm:series-value-from-zero t := (k ∈ ℕ₀ ↦ c·t(k)), L := c·L, from 7
  exact (Parley.Stdlib.Sequences.SeriesValueFromZero.series_value_from_zero (t := (fun k : ℤ => c * t k)) (L := c * L) s7)

end Parley.Stdlib.Sequences.SeriesMultiple
