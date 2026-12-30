module

public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-claims-letter-already-introduced.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AClaimsLetterAlreadyIntroduced.ASumWithEveryNumber

theorem a_sum_with_every_number (x : ℤ) (hH1 : 0 < x) (z : ℤ) (hH2 : z ∈ Finset.Icc (1 : ℤ) x) :
    (∀ x : ℤ, 0 < x → 0 < x + z) := by
  -- 1. membership
  intro x h_x; exact add_pos (h_x) (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hH2).1)

end Parley.Tests.Elaborator.AClaimsLetterAlreadyIntroduced.ASumWithEveryNumber
