module

public import Batteries.Classes.RatCast
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Init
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

namespace Parley.Tests.Elaborator.SequenceLimitDefine.ALimitOfAFormulaUnfolded

theorem a_limit_of_a_formula_unfolded (hH1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (((fun n : ℤ => 1 / (n : ℚ)) a : ℝ) - 0) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (1 / (n : ℝ) - 0) < ε))) := by
  -- 1. def:sequence-limit x := (n ∈ ℕ ↦ 1/n), L := 0, from H1
  exact by intro ε h_2; exact_mod_cast hH1 ε h_2

end Parley.Tests.Elaborator.SequenceLimitDefine.ALimitOfAFormulaUnfolded
