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
public import Parley.Stdlib.Sequences.SeriesTailsVanish
public import Parley.Stdlib.Sequences.SeriesWithoutFirstTerms

/-! Written from tests/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Sequences.TheRestOfASeries

theorem the_rest_of_a_series (p : ℤ → ℝ) (P : ℝ) (hH3 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs ((∑ j ∈ Finset.Icc (0 : ℤ) n, (p j : ℝ)) - P) < ε))) :
    (LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (3 : ℤ) a, (p k : ℝ)) - L) < ε))) = P - (∑ j ∈ Finset.Icc (0 : ℤ) (3 - 1 : ℤ), (p j : ℝ)) ∧ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs ((fun M : ℤ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc M a, (p k : ℝ)) - L) < ε)))) n - 0) < ε)))) := by
  -- 1. thm:series-without-first-terms t := p, L := P, N := 3, from H1, H3
  have s1 : LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (3 : ℤ) a, (p k : ℝ)) - L) < ε))) = P - (∑ j ∈ Finset.Icc (0 : ℤ) (3 - 1 : ℤ), (p j : ℝ)) := by exact (Parley.Stdlib.Sequences.SeriesWithoutFirstTerms.series_without_first_terms (t := p) (L := P) (N := (3 : ℤ)) (by norm_num) hH3)
  -- 2. thm:series-tails-vanish t := p, L := P, from H1, H3
  have s2 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs ((fun M : ℤ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc M a, (p k : ℝ)) - L) < ε)))) n - 0) < ε)) := by exact (Parley.Stdlib.Sequences.SeriesTailsVanish.series_tails_vanish (t := p) (L := P) hH3)
  -- 3. join 1, 2
  exact ⟨s1, s2⟩

end Parley.Tests.Stdlib.Sequences.TheRestOfASeries
