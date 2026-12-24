module

public import Reasoning
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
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
public import Parley.Items.Stdlib.Functions
public import Parley.Stdlib.Sequences.SeriesValue

/-! Written from tests/elaborator/bound-names.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.BoundNames.SeriesUnderItsOwnLetters

theorem series_under_its_own_letters (hH1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (1 : ℤ) a, (1 / ((k : ℝ) * ((k : ℝ) + 1)) : ℝ)) - 1) < ε))) :
    LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ b : ℤ, 0 < b → b ≥ N → abs ((∑ a ∈ Finset.Icc (1 : ℤ) b, (1 / ((a : ℝ) * ((a : ℝ) + 1)) : ℝ)) - L) < ε))) = 1 := by
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. thm:series-value t := (k ∈ ℕ ↦ 1/(k·(k + 1))), L := 1, from H1
  exact (Parley.Stdlib.Sequences.SeriesValue.series_value (t := (fun k : ℤ => 1 / ((k : ℝ) * ((k : ℝ) + 1)))) (L := (1 : ℝ)) hH1)

end Parley.Tests.Elaborator.BoundNames.SeriesUnderItsOwnLetters
