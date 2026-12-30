module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Mathlib.Tactic.Set

/-! Written from tests/elaborator/a-define-written-out.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADefineWrittenOut.ADefineOfALetterBoundAgain

theorem a_define_of_a_letter_bound_again (k : ℤ) :
    (∃ a : ℤ, a = k + 1) := by
  set! M : ℤ := k + 1 with hD1
  change (∃ k : ℤ, k = M)
  -- 1. D1
  have s1 : k + 1 = M := by simp (disch := omega) only [hD1]
  -- 2. exhibit, from 1
  exact ⟨k + 1, s1⟩

end Parley.Tests.Elaborator.ADefineWrittenOut.ADefineOfALetterBoundAgain
