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
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sums
public import Parley.Stdlib.Sequences.LimitConstant
public import Parley.Stdlib.Sequences.LimitDifference
public import Parley.Stdlib.Sequences.LimitOfEqualTerms
public import Parley.Stdlib.Sequences.SeriesValueFrom
public import Parley.Stdlib.Sequences.TermsFromAStart

/-! Written from corpus/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Sequences.SeriesWithoutFirstTerms

theorem series_without_first_terms (t : ℤ → ℝ) (L : ℝ) (N : ℤ) (hH3 : 0 < N) (hH4 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (0 : ℤ) a, (t k : ℝ)) - L) < ε))) :
    LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ a : ℤ, 0 < a ∧ (∀ b : ℤ, 0 < b → b ≥ a → abs ((∑ k ∈ Finset.Icc N b, (t k : ℝ)) - L) < ε))) = L - (∑ k ∈ Finset.Icc (0 : ℤ) (N - 1), (t k : ℝ)) := by
  set S : ℝ := ∑ k ∈ Finset.Icc (0 : ℤ) (N - 1), (t k : ℝ) with hD3
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. proof
  -- what this block shows, Lean's types give
  -- 3. thm:limit-constant c := S
  have s3 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (S - S) < ε)) := by exact (Parley.Stdlib.Sequences.LimitConstant.limit_constant (c := S))
  -- 4. thm:limit-difference a := (n ∈ ℕ ↦ Σ(k = 0 to n) t(k)), b := (n ∈ ℕ ↦ S), M := S, from H4, 3
  have s4 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (0 : ℤ) a, (t k : ℝ)) - S - (L - S)) < ε)) := by exact (Parley.Stdlib.Sequences.LimitDifference.limit_difference (a := (fun n : ℤ => ∑ k ∈ Finset.Icc (0 : ℤ) n, (t k : ℝ))) (b := (fun n : ℤ => S)) (L := L) (M := S) hH4 s3)
  -- 5. proof
  -- what this block shows, Lean's types give
  -- 6. proof
  -- what this block shows, Lean's types give
  -- 7. proof
  have s7 : ∀ n : ℤ, 0 < n → n ≥ N → (∑ k ∈ Finset.Icc (0 : ℤ) n, (t k : ℝ)) - S = (∑ k ∈ Finset.Icc N n, (t k : ℝ)) := by
    intro n hK1
    intro hA1
    -- 7.1. inequalities, from A1
    have s7_1 : N - 1 ≤ n := by linarith only [hA1]
    -- 7.2. inequalities, from H3
    have s7_2 : 0 ≤ N - 1 + 1 := by linarith only [hH3]
    -- 7.3. mun:sum-split a := 0, b := N − 1, c := n, from H1, 7.1, 7.2
    have s7_3 : (∑ k ∈ Finset.Icc (0 : ℤ) n, (t k : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (N - 1), (t k : ℝ)) + (∑ k ∈ Finset.Icc (N - 1 + 1) n, (t k : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_split (t := t) (a := (0 : ℤ)) (b := N - 1) (c := n) s7_2 s7_1)
    -- 7.4. algebra
    have s7_4 : N - 1 + 1 = N := by ring1
    -- 7.5. substitute N − 1 + 1 = N (line 7.4) into line 7.3
    have s7_5 : (∑ k ∈ Finset.Icc (0 : ℤ) n, (t k : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (N - 1), (t k : ℝ)) + (∑ k ∈ Finset.Icc N n, (t k : ℝ)) := Eq.subst (motive := (fun u : ℤ => (∑ k ∈ Finset.Icc (0 : ℤ) n, (t k : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (N - 1), (t k : ℝ)) + (∑ k ∈ Finset.Icc u n, (t k : ℝ)))) s7_4 s7_3
    -- 7.6. algebra, from D3, 7.5
    simp only [hD3] at ⊢
    push_cast at ⊢
    linear_combination s7_5
  -- 8. thm:limit-of-equal-terms a := (n ∈ ℕ ↦ Σ(k = 0 to n) t(k) − S), b := (n ∈ ℕ ↦ Σ(k = N to n) t(k)), L := L − S, K := N, from 4, 7
  have s8 : ∀ ε : ℝ, ε > 0 → (∃ a : ℤ, 0 < a ∧ (∀ b : ℤ, 0 < b → b ≥ a → abs ((∑ k ∈ Finset.Icc N b, (t k : ℝ)) - (L - S)) < ε)) := by exact (Parley.Stdlib.Sequences.LimitOfEqualTerms.limit_of_equal_terms (a := (fun n : ℤ => (∑ k ∈ Finset.Icc (0 : ℤ) n, (t k : ℝ)) - S)) (b := (fun n : ℤ => ∑ k ∈ Finset.Icc N n, (t k : ℝ))) (L := L - S) (K := N) hH3 s7 s4)
  -- 9. thm:series-value-from m := N, L := L − S, from H1, 8
  have s9 : LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ a : ℤ, 0 < a ∧ (∀ b : ℤ, 0 < b → b ≥ a → abs ((∑ k ∈ Finset.Icc N b, (t k : ℝ)) - L) < ε))) = L - S := by exact (Parley.Stdlib.Sequences.SeriesValueFrom.series_value_from (t := t) (m := N) (le_of_lt hH3) (L := L - S) s8)
  -- 10. substitute S = Σ(k = 0 to N − 1) t(k) (D3) into line 9
  (have h := Eq.subst (motive := (fun u : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun a => ∀ ε : ℝ, ε > 0 → (∃ c : ℤ, 0 < c ∧ (∀ d : ℤ, 0 < d → d ≥ c → abs ((∑ b ∈ Finset.Icc N d, (t b : ℝ)) - a) < ε))) = L - u)) hD3 s9; push_cast at h ⊢; exact_mod_cast h)

end Parley.Stdlib.Sequences.SeriesWithoutFirstTerms
