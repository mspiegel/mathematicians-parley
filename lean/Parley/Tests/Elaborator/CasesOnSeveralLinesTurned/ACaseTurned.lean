module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/cases-on-several-lines-turned.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.CasesOnSeveralLinesTurned.ACaseTurned

theorem a_case_turned (x : ℝ) (y : ℝ) (hH3 : x = 1 ∨ x = 2) (hH4 : y = 1 ∨ y = 2) :
    x ≠ 0 := by
  -- 1. cases, from H3, H4
  rcases hH3, hH4 with ⟨_ | _, _ | _⟩
  · skip
    rename_i hC1 hC2
    -- 1.1. arithmetic
    have s1_1 : (1 : ℤ) ≠ 0 := by norm_num
    -- 1.2. substitute 1 = x (C1) into line 1.1
    have s1_1_w : (1 : ℝ) ≠ 0 := by exact_mod_cast s1_1
    exact Eq.subst (motive := (fun t : ℝ => t ≠ 0)) hC1.symm s1_1_w
  · skip
    rename_i hC3 hC4
    have hC3 := hC3.symm
    -- 1.3. arithmetic
    have s1_3 : (1 : ℤ) ≠ 0 := by norm_num
    -- 1.4. substitute 1 = x (C3) into line 1.3
    have s1_3_w : (1 : ℝ) ≠ 0 := by exact_mod_cast s1_3
    exact Eq.subst (motive := (fun t : ℝ => t ≠ 0)) hC3 s1_3_w
  · skip
    rename_i hC5 hC6
    -- 1.5. arithmetic
    have s1_5 : (2 : ℤ) ≠ 0 := by norm_num
    -- 1.6. substitute 2 = x (C5) into line 1.5
    have s1_5_w : (2 : ℝ) ≠ 0 := by exact_mod_cast s1_5
    exact Eq.subst (motive := (fun t : ℝ => t ≠ 0)) hC5.symm s1_5_w
  · skip
    rename_i hC7 hC8
    -- 1.7. arithmetic
    have s1_7 : (2 : ℤ) ≠ 0 := by norm_num
    -- 1.8. substitute 2 = x (C7) into line 1.7
    have s1_7_w : (2 : ℝ) ≠ 0 := by exact_mod_cast s1_7
    exact Eq.subst (motive := (fun t : ℝ => t ≠ 0)) hC7.symm s1_7_w

end Parley.Tests.Elaborator.CasesOnSeveralLinesTurned.ACaseTurned
