module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning

/-! Written from tests/elaborator/cases-on-several-lines.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.CasesOnSeveralLines.ACaseWhoseSecondAssumptionIsTheClaim

theorem a_case_whose_second_assumption_is_the_claim (x : ℝ) (y : ℝ) (hH3 : y ≥ 1) :
    y > 0 := by
  -- 1. mun:nonneg-or-neg
  have s1 : x ≥ 0 ∨ x < 0 := by exact (Parley.Items.Stdlib.Numbers.mun_nonneg_or_neg (x := x))
  -- 2. axi:excluded-middle P := y > 0
  have s2 : y > 0 ∨ ¬ y > 0 := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := y > 0))
  -- 3. cases, from 1, 2
  rcases s1, s2 with ⟨_ | _, _ | _⟩
  · skip
    rename_i hC1 hC2
    exact hC2
  · skip
    rename_i hC3 hC4
    -- 3.1. inequalities, from H3
    have s3_1 : y > 0 := by linarith only [hH3]
    exact absurd s3_1 hC4
  · skip
    rename_i hC5 hC6
    exact hC6
  · skip
    rename_i hC7 hC8
    -- 3.2. inequalities, from H3
    have s3_2 : y > 0 := by linarith only [hH3]
    exact absurd s3_2 hC8

end Parley.Tests.Elaborator.CasesOnSeveralLines.ACaseWhoseSecondAssumptionIsTheClaim
