module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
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
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-claims-letter-already-introduced.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AClaimsLetterAlreadyIntroduced.AboveZeroWithEveryNumber

theorem above_zero_with_every_number (x : ℂ) (z : ℝ) (hH3 : z > 0) :
    (∀ x : ℤ, 0 < x → (x : ℝ) + z > 0) := by
  -- 1. inequalities, from H3
  intro x h_x; linarith only [hH3, (show (x : ℝ) ≥ 1 by exact_mod_cast h_x)]

end Parley.Tests.Elaborator.AClaimsLetterAlreadyIntroduced.AboveZeroWithEveryNumber
