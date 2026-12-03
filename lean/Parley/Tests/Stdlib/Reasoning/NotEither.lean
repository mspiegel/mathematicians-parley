module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Reasoning

/-! Written from tests/stdlib/reasoning.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Reasoning.NotEither

theorem not_either (x : ℝ) (hH2 : ¬ (x = 0 ∨ x = 1)) :
    (x ≠ 0 ∧ x ≠ 1) := by
  -- 1. mun:reasoning-not-either, from H2
  exact ⟨by
    have hI : x ≠ 0 := by exact ((((Parley.Items.Stdlib.Reasoning.mun_not_either (P := x = 0) (Q := x = 1))).mp hH2).1)
    exact hI, by
    have hI : x ≠ 1 := by exact ((((Parley.Items.Stdlib.Reasoning.mun_not_either (P := x = 0) (Q := x = 1))).mp hH2).2)
    exact hI⟩

end Parley.Tests.Stdlib.Reasoning.NotEither
