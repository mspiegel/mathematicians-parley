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
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/cases-on-several-lines-turned.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.CasesOnSeveralLinesTurned.ACaseTurnedWithAZero

theorem a_case_turned_with_a_zero (x : ℝ) (y : ℝ) (hH3 : x = 1 ∨ x = 2) (hH4 : y = 1 ∨ y = 2) :
    x + y ≥ x + y := by
  -- 1. cases, from H3, H4
  rcases hH3, hH4 with ⟨_ | _, _ | _⟩
  · skip
    rename_i hC1 hC2
    -- 1.1. inequalities
    linarith
  · skip
    rename_i hC3 hC4
    have hC3 := hC3.symm
    -- 1.2. inequalities
    linarith
  · skip
    rename_i hC5 hC6
    -- 1.3. inequalities
    linarith
  · skip
    rename_i hC7 hC8
    -- 1.4. inequalities
    linarith

end Parley.Tests.Elaborator.CasesOnSeveralLinesTurned.ACaseTurnedWithAZero
