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
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sums
public import Parley.Stdlib.Sequences.LimitConstant
public import Parley.Stdlib.Sequences.LimitDifference
public import Parley.Stdlib.Sequences.LimitLaterStart
public import Parley.Stdlib.Sequences.LimitOfEqualTerms
public import Parley.Stdlib.Sequences.SeriesWithoutFirstTerms

/-! Written from corpus/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Sequences.SeriesTailsVanish

theorem series_tails_vanish (t : ℤ → ℝ) (L : ℝ) (hH3 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (0 : ℤ) a, (t k : ℝ)) - L) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ a : ℤ, 0 < a ∧ (∀ n : ℤ, 0 < n → n ≥ a → abs ((fun N : ℤ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ a : ℤ, 0 < a ∧ (∀ b : ℤ, 0 < b → b ≥ a → abs ((∑ k ∈ Finset.Icc N b, (t k : ℝ)) - L) < ε)))) n - 0) < ε))) := by
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. proof
  -- what this block shows, Lean's types give
  -- 3. proof
  -- what this block shows, Lean's types give
  -- 4. proof
  have s4 : ∀ n : ℤ, 0 < n → n ≥ 1 → (∑ k ∈ Finset.Icc (0 : ℤ) n, (t k : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) (n + 1 - 1), (t k : ℝ)) := by
    intro n hK1
    intro hA1
    -- 4.1. algebra
    have s4_1 : n = n + 1 - 1 := by ring1
    -- 4.2. substitute n = n + 1 − 1 (line 4.1)
    exact congrArg (fun u : ℤ => ∑ k ∈ Finset.Icc (0 : ℤ) u, (t k : ℝ)) s4_1
  -- 5. thm:limit-of-equal-terms a := (n ∈ ℕ ↦ Σ(k = 0 to n) t(k)), b := (n ∈ ℕ ↦ Σ(k = 0 to n + 1 − 1) t(k)), K := 1, from H3, 4
  have s5 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (0 : ℤ) (a + 1 - 1), (t k : ℝ)) - L) < ε)) := by exact (Parley.Stdlib.Sequences.LimitOfEqualTerms.limit_of_equal_terms (a := (fun n : ℤ => ∑ k ∈ Finset.Icc (0 : ℤ) n, (t k : ℝ))) (b := (fun n : ℤ => ∑ k ∈ Finset.Icc (0 : ℤ) (n + 1 - 1), (t k : ℝ))) (L := L) (K := (1 : ℤ)) (by norm_num) s4 hH3)
  -- 6. thm:limit-later-start x := (n ∈ ℕ ↦ Σ(k = 0 to n − 1) t(k)), K := 1, from 5
  have s6 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (0 : ℤ) (a - 1), (t k : ℝ)) - L) < ε)) := by exact (Parley.Stdlib.Sequences.LimitLaterStart.limit_later_start (x := (fun n : ℤ => ∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), (t k : ℝ))) (L := L) (K := (1 : ℤ)) (by norm_num) s5)
  -- 7. proof
  -- what this block shows, Lean's types give
  -- 8. thm:limit-constant c := L
  have s8 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (L - L) < ε)) := by exact (Parley.Stdlib.Sequences.LimitConstant.limit_constant (c := L))
  -- 9. thm:limit-difference a := (n ∈ ℕ ↦ L), b := (n ∈ ℕ ↦ Σ(k = 0 to n − 1) t(k)), M := L, from 6, 8
  have s9 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (L - (∑ k ∈ Finset.Icc (0 : ℤ) (a - 1), (t k : ℝ)) - (L - L)) < ε)) := by exact (Parley.Stdlib.Sequences.LimitDifference.limit_difference (a := (fun n : ℤ => L)) (b := (fun n : ℤ => ∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), (t k : ℝ))) (L := L) (M := L) s8 s6)
  -- 10. substitute
  have s10 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (L - (∑ k ∈ Finset.Icc (0 : ℤ) (a - 1), (t k : ℝ)) - 0) < ε)) := by
    have c1 : L - L = 0 := by ring1
    have row1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (L - (∑ k ∈ Finset.Icc (0 : ℤ) (a - 1), (t k : ℝ)) - 0) < ε)) := Eq.subst (motive := (fun u : ℝ => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (L - (∑ k ∈ Finset.Icc (0 : ℤ) (a - 1), (t k : ℝ)) - u) < ε)))) c1 s9
    exact row1
  -- 11. proof
  -- what this block shows, Lean's types give
  -- 12. proof
  have s12 : ∀ n : ℤ, 0 < n → n ≥ 1 → L - (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), (t k : ℝ)) = LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ b : ℤ, 0 < b → b ≥ N → abs ((∑ k ∈ Finset.Icc n b, (t k : ℝ)) - L) < ε))) := by
    intro n hK1
    intro hA1
    -- 12.1. thm:series-without-first-terms N := n, from H1, H3
    have s12_1 : LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ b : ℤ, 0 < b → b ≥ N → abs ((∑ k ∈ Finset.Icc n b, (t k : ℝ)) - L) < ε))) = L - (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), (t k : ℝ)) := by exact (Parley.Stdlib.Sequences.SeriesWithoutFirstTerms.series_without_first_terms (t := t) (L := L) (N := n) hK1 hH3)
    -- 12.2. restate 12.1
    exact s12_1.symm
  -- 13. proof
  -- what this block shows, Lean's types give
  -- 14. thm:limit-of-equal-terms a := (n ∈ ℕ ↦ L − Σ(k = 0 to n − 1) t(k)), b := (n ∈ ℕ ↦ Σ(k = n to ∞) t(k)), L := 0, K := 1, from 10, 12
  exact (Parley.Stdlib.Sequences.LimitOfEqualTerms.limit_of_equal_terms (a := (fun n : ℤ => L - (∑ k ∈ Finset.Icc (0 : ℤ) (n - 1), (t k : ℝ)))) (b := (fun n : ℤ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ b : ℤ, 0 < b → b ≥ N → abs ((∑ k ∈ Finset.Icc n b, (t k : ℝ)) - L) < ε))))) (L := (0 : ℝ)) (K := (1 : ℤ)) (by norm_num) s12 s10)

end Parley.Stdlib.Sequences.SeriesTailsVanish
