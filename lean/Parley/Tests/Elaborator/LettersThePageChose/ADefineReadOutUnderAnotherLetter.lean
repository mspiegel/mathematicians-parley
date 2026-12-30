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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Parley.Tests.Elaborator.LettersThePageChose.ATableWithARule

/-! Written from tests/elaborator/letters-the-page-chose.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.LettersThePageChose.ADefineReadOutUnderAnotherLetter

theorem a_define_read_out_under_another_letter :
    (∀ i : ℤ, 0 ≤ i → i + 1 ≥ 0) := by
  set! r : ℤ → ℤ := fun k : ℤ => k + 1 with hD1
  -- 1. proof
  have s1 : ∀ n : ℤ, 0 ≤ n → r n = n + 1 := by
    intro n hK1
    -- 1.1. D1
    simp (disch := omega) only [hD1]
  -- 2. thm:a-table-with-a-rule t := r, from 1
  have s2 : ∀ i : ℤ, 0 ≤ i → r i ≥ 0 ∧ r i = i + 1 := by
    have hI : ∀ n : ℤ, 0 ≤ n → r n ≥ 0 ∧ r n = n + 1 := by exact_mod_cast ((Parley.Tests.Elaborator.LettersThePageChose.ATableWithARule.a_table_with_a_rule (t := (fun x : ℤ => ((r (x : ℤ) : ℤ) : ℝ))) (by intro n h_n; exact_mod_cast s1 n h_n)))
    exact hI
  -- 3. proof
  intro i hK2
  -- 3.1. instantiate i := i in line 2
  have s3_1 : r i ≥ 0 ∧ r i = i + 1 := by exact (s2 i hK2)
  -- 3.2. substitute r(i) = i + 1 (line 3.1) into line 3.1
  exact Eq.subst (motive := (fun t : ℤ => t ≥ 0)) s3_1.2 s3_1.1

end Parley.Tests.Elaborator.LettersThePageChose.ADefineReadOutUnderAnotherLetter
