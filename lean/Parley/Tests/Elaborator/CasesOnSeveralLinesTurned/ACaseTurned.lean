module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/cases-on-several-lines-turned.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.CasesOnSeveralLinesTurned.ACaseTurned

theorem a_case_turned (x : ℝ) (y : ℝ) (hH3 : x = 1 ∨ x = 2) (hH4 : y = 1 ∨ y = 2) :
    x + y ≠ 0 := by
  -- 1. cases, from H3, H4
  rcases hH3, hH4 with ⟨_ | _, _ | _⟩
  · skip
    rename_i hC1 hC2
    -- 1.1. algebra, from C1, C2
    have s1_1 : x + y = 2 := by linear_combination hC1 + hC2
    -- 1.2. arithmetic
    have s1_2 : (2 : ℤ) ≠ 0 := by norm_num
    -- 1.3. substitute 2 = x + y (line 1.1) into line 1.2
    have s1_2_w : (2 : ℝ) ≠ 0 := by exact_mod_cast s1_2
    exact Eq.subst (motive := (fun t : ℝ => t ≠ 0)) s1_1.symm s1_2_w
  · skip
    rename_i hC3 hC4
    have hC3 := hC3.symm
    -- 1.4. algebra, from C3, C4
    have s1_4 : x + y = 3 := by linear_combination (-1) * hC3 + hC4
    -- 1.5. arithmetic
    have s1_5 : (3 : ℤ) ≠ 0 := by norm_num
    -- 1.6. substitute 3 = x + y (line 1.4) into line 1.5
    have s1_5_w : (3 : ℝ) ≠ 0 := by exact_mod_cast s1_5
    exact Eq.subst (motive := (fun t : ℝ => t ≠ 0)) s1_4.symm s1_5_w
  · skip
    rename_i hC5 hC6
    -- 1.7. algebra, from C5, C6
    have s1_7 : x + y = 3 := by linear_combination hC5 + hC6
    -- 1.8. arithmetic
    have s1_8 : (3 : ℤ) ≠ 0 := by norm_num
    -- 1.9. substitute 3 = x + y (line 1.7) into line 1.8
    have s1_8_w : (3 : ℝ) ≠ 0 := by exact_mod_cast s1_8
    exact Eq.subst (motive := (fun t : ℝ => t ≠ 0)) s1_7.symm s1_8_w
  · skip
    rename_i hC7 hC8
    -- 1.10. algebra, from C7, C8
    have s1_10 : x + y = 4 := by linear_combination hC7 + hC8
    -- 1.11. arithmetic
    have s1_11 : (4 : ℤ) ≠ 0 := by norm_num
    -- 1.12. substitute 4 = x + y (line 1.10) into line 1.11
    have s1_11_w : (4 : ℝ) ≠ 0 := by exact_mod_cast s1_11
    exact Eq.subst (motive := (fun t : ℝ => t ≠ 0)) s1_10.symm s1_11_w

end Parley.Tests.Elaborator.CasesOnSeveralLinesTurned.ACaseTurned
