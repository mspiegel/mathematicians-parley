module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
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

/-! Written from tests/elaborator/a-letter-from-a-listed-set.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALetterFromAListedSet.ForAllInAListedSetByAlgebra

theorem for_all_in_a_listed_set_by_algebra :
    (∀ m ∈ ({(2 : ℤ), (5 : ℤ)} : Set ℤ), (m + 1) ^ 2 = m ^ 2 + 2 * m + 1) := by
  -- 1. algebra
  intro m h_m; ring1

end Parley.Tests.Elaborator.ALetterFromAListedSet.ForAllInAListedSetByAlgebra
