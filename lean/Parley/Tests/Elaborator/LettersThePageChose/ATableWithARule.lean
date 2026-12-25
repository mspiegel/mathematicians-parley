module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/letters-the-page-chose.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.LettersThePageChose.ATableWithARule

theorem a_table_with_a_rule (t : ℤ → ℝ) (hH2 : ∀ n : ℤ, 0 ≤ n → t n = (n : ℝ) + 1) :
    (∀ n : ℤ, 0 ≤ n → t n ≥ 0 ∧ t n = (n : ℝ) + 1) := by
  -- 1. proof
  intro n hK1
  -- 1.1. instantiate n := n in H2
  have s1_1 : t n = (n : ℝ) + 1 := by exact (hH2 n hK1)
  -- 1.2. inequalities, from K1
  have s1_2 : n + 1 ≥ 0 := by linarith only [hK1]
  -- 1.3. transitivity, from 1.1, 1.2
  have s1_3 : t n ≥ 0 := by exact LE.le.trans_eq (show (n : ℝ) + 1 ≥ 0 by exact_mod_cast s1_2) s1_1.symm
  -- 1.4. join 1.3, 1.1
  exact ⟨s1_3, s1_1⟩

end Parley.Tests.Elaborator.LettersThePageChose.ATableWithARule
