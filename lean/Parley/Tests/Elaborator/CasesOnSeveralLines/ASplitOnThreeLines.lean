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
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/elaborator/cases-on-several-lines.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.CasesOnSeveralLines.ASplitOnThreeLines

theorem a_split_on_three_lines (x : ℝ) (y : ℝ) (z : ℝ) :
    x + y + z ≥ x + y + z := by
  -- 1. mun:nonneg-or-neg
  have s1 : x ≥ 0 ∨ x < 0 := by exact (Parley.Items.Stdlib.Numbers.mun_nonneg_or_neg (x := x))
  -- 2. mun:nonneg-or-neg x := y
  have s2 : y ≥ 0 ∨ y < 0 := by exact (Parley.Items.Stdlib.Numbers.mun_nonneg_or_neg (x := y))
  -- 3. mun:nonneg-or-neg x := z
  have s3 : z ≥ 0 ∨ z < 0 := by exact (Parley.Items.Stdlib.Numbers.mun_nonneg_or_neg (x := z))
  -- 4. cases, from 1, 2, 3
  rcases s1, s2, s3 with ⟨_ | _, _ | _, _ | _⟩
  · skip
    rename_i hC1 hC2 hC3
    -- 4.1. inequalities
    linarith
  · skip
    rename_i hC4 hC5 hC6
    -- 4.2. inequalities
    linarith
  · skip
    rename_i hC7 hC8 hC9
    -- 4.3. inequalities
    linarith
  · skip
    rename_i hC10 hC11 hC12
    -- 4.4. inequalities
    linarith
  · skip
    rename_i hC13 hC14 hC15
    -- 4.5. inequalities
    linarith
  · skip
    rename_i hC16 hC17 hC18
    -- 4.6. inequalities
    linarith
  · skip
    rename_i hC19 hC20 hC21
    -- 4.7. inequalities
    linarith
  · skip
    rename_i hC22 hC23 hC24
    -- 4.8. inequalities
    linarith

end Parley.Tests.Elaborator.CasesOnSeveralLines.ASplitOnThreeLines
