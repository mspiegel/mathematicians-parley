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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Stdlib.Sequences.SeriesMultiple
public import Parley.Stdlib.Sequences.SeriesSum

/-! Written from tests/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Sequences.TwiceASeriesAndAnother

theorem twice_a_series_and_another (p : ℤ → ℝ) (q : ℤ → ℝ) (P : ℝ) (Q : ℝ) (hH5 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs ((∑ j ∈ Finset.Icc (0 : ℤ) n, (p j : ℝ)) - P) < ε))) (hH6 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs ((∑ i ∈ Finset.Icc (0 : ℤ) n, (q i : ℝ)) - Q) < ε))) :
    (LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (0 : ℤ) a, (2 * p k : ℝ)) - L) < ε))) = 2 * P ∧ LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (0 : ℤ) a, (p k + q k : ℝ)) - L) < ε))) = P + Q) := by
  -- 1. thm:series-multiple t := p, c := 2, L := P, from H5
  have s1 : LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (0 : ℤ) a, (2 * p k : ℝ)) - L) < ε))) = 2 * P := by exact (Parley.Stdlib.Sequences.SeriesMultiple.series_multiple (t := p) (c := (2 : ℝ)) (L := P) hH5)
  -- 2. thm:series-sum t := p, u := q, L := P, M := Q, from H5, H6
  have s2 : LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (0 : ℤ) a, (p k + q k : ℝ)) - L) < ε))) = P + Q := by exact (Parley.Stdlib.Sequences.SeriesSum.series_sum (t := p) (u := q) (L := P) (M := Q) hH5 hH6)
  -- 3. join 1, 2
  exact ⟨s1, s2⟩

end Parley.Tests.Stdlib.Sequences.TwiceASeriesAndAnother
