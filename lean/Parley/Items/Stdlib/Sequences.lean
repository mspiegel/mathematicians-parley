module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Notation
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity.Basic

/-! Written from corpus/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Items.Stdlib.Sequences

theorem def_sequence_limit (x : ℝ → ℝ) (L : ℝ) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (x (n : ℝ) - L) < ε))) ↔ (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (x (n : ℝ) - L) < ε))) :=
  Iff.rfl

end Parley.Items.Stdlib.Sequences
