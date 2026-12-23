module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Sequences

/-! Written from tests/elaborator/sequence-limit-define.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.SequenceLimitDefine.ALimitOfAFormulaFoldedFromItsLineLessZero

theorem a_limit_of_a_formula_folded_from_its_line_less_zero (A : ℝ) (hH2 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (A / (n : ℝ)) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((fun n : ℤ => A / (n : ℝ)) a - 0) < ε))) := by
  -- 1. def:sequence-limit x := (n ∈ ℕ ↦ A/n), L := 0, from H2
  exact by simpa only [sub_zero] using hH2

end Parley.Tests.Elaborator.SequenceLimitDefine.ALimitOfAFormulaFoldedFromItsLineLessZero
