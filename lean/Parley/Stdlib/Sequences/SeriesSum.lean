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
public import Parley.Stdlib.Sequences.LimitOfEqualTerms
public import Parley.Stdlib.Sequences.LimitSum
public import Parley.Stdlib.Sequences.SeriesValueFromZero

/-! Written from corpus/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Sequences.SeriesSum

theorem series_sum (t : ℤ → ℝ) (u : ℤ → ℝ) (L : ℝ) (M : ℝ) (hH5 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (0 : ℤ) a, (t k : ℝ)) - L) < ε))) (hH6 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (0 : ℤ) a, (u k : ℝ)) - M) < ε))) :
    LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ b : ℤ, 0 < b → b ≥ N → abs ((∑ a ∈ Finset.Icc (0 : ℤ) b, (t a + u a : ℝ)) - L) < ε))) = L + M := by
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. proof
  -- what this block shows, Lean's types give
  -- 3. thm:limit-sum a := (n ∈ ℕ ↦ Σ(k = 0 to n) t(k)), b := (n ∈ ℕ ↦ Σ(k = 0 to n) u(k)), from H5, H6
  have s3 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (0 : ℤ) a, (t k : ℝ)) + (∑ k ∈ Finset.Icc (0 : ℤ) a, (u k : ℝ)) - (L + M)) < ε)) := by exact (Parley.Stdlib.Sequences.LimitSum.limit_sum (a := (fun n : ℤ => ∑ k ∈ Finset.Icc (0 : ℤ) n, (t k : ℝ))) (b := (fun n : ℤ => ∑ k ∈ Finset.Icc (0 : ℤ) n, (u k : ℝ))) (L := L) (M := M) hH5 hH6)
  -- 4. proof
  have s4 : ∀ n : ℤ, 0 < n → n ≥ 1 → (∑ k ∈ Finset.Icc (0 : ℤ) n, (t k : ℝ)) + (∑ k ∈ Finset.Icc (0 : ℤ) n, (u k : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) n, (t k + u k : ℝ)) := by
    intro n hK1
    intro hA1
    -- 4.1. mun:sum-add a := 0, b := n, from H1, H2
    exact (Parley.Items.Stdlib.Sums.mun_sum_add (t := t) (u := u) (a := (0 : ℤ)) (b := n)).symm
  -- 5. proof
  -- what this block shows, Lean's types give
  -- 6. proof
  -- what this block shows, Lean's types give
  -- 7. proof
  -- what this block shows, Lean's types give
  -- 8. thm:limit-of-equal-terms a := (n ∈ ℕ ↦ Σ(k = 0 to n) t(k) + Σ(k = 0 to n) u(k)), b := (n ∈ ℕ ↦ Σ(k = 0 to n) (t(k) + u(k))), L := L + M, K := 1, from 3, 4
  have s8 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (0 : ℤ) a, (t k + u k : ℝ)) - (L + M)) < ε)) := by exact (Parley.Stdlib.Sequences.LimitOfEqualTerms.limit_of_equal_terms (a := (fun n : ℤ => (∑ k ∈ Finset.Icc (0 : ℤ) n, (t k : ℝ)) + (∑ k ∈ Finset.Icc (0 : ℤ) n, (u k : ℝ)))) (b := (fun n : ℤ => ∑ k ∈ Finset.Icc (0 : ℤ) n, (t k + u k : ℝ))) (L := L + M) (K := (1 : ℤ)) (by norm_num) s4 s3)
  -- 9. thm:series-value-from-zero t := (k ∈ ℕ₀ ↦ t(k) + u(k)), L := L + M, from 8
  exact (Parley.Stdlib.Sequences.SeriesValueFromZero.series_value_from_zero (t := (fun k : ℤ => t k + u k)) (L := L + M) s8)

end Parley.Stdlib.Sequences.SeriesSum
