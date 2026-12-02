module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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

/-! Written from tests/elaborator/a-define-read-over-another-letter.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADefineReadOverAnotherLetter.TermsOverK

theorem terms_over_k (m : ℤ) (hH1 : 0 < m) :
    True := by
  -- the theorem. proof
  -- what this block shows, Lean's types give
  exact trivial

end Parley.Tests.Elaborator.ADefineReadOverAnotherLetter.TermsOverK
