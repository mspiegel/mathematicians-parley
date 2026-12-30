module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic

/-! Written from tests/elaborator/a-claims-letter-already-introduced.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AClaimsLetterAlreadyIntroduced.AnIdentityOfEveryNumber

theorem an_identity_of_every_number (x : ℂ) :
    (∀ x : ℝ, (x + 1) ^ 2 = x ^ 2 + 2 * x + 1) := by
  -- 1. algebra
  intro x; ring1

end Parley.Tests.Elaborator.AClaimsLetterAlreadyIntroduced.AnIdentityOfEveryNumber
