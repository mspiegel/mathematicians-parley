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
public import Parley.Tests.Elaborator.ADefineWrittenOut.ADefineOfALetterBoundAgain

/-! Written from tests/elaborator/a-define-written-out.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADefineWrittenOut.ADefineOfALetterBoundAgainCited

theorem a_define_of_a_letter_bound_again_cited (j : ℤ) :
    (∃ n : ℤ, n = j + 1) := by
  -- 1. thm:a-define-of-a-letter-bound-again k := j
  exact (Parley.Tests.Elaborator.ADefineWrittenOut.ADefineOfALetterBoundAgain.a_define_of_a_letter_bound_again (k := j))

end Parley.Tests.Elaborator.ADefineWrittenOut.ADefineOfALetterBoundAgainCited
