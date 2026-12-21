module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Stdlib.Continuity.ReciprocalClose

/-! Written from tests/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Continuity.ReciprocalsCloseToAHalf

theorem reciprocals_close_to_a_half :
    (∃ η : ℝ, η > 0 ∧ (∀ s : ℝ, s ≠ 0 ∧ abs (s - 2) < η → abs (1 / s - 1 / 2) < 1)) := by
  -- 1. thm:reciprocal-close b := 2, ε := 1
  exact (Parley.Stdlib.Continuity.ReciprocalClose.reciprocal_close (b := (2 : ℝ)) (ε := (1 : ℝ)) (by norm_num) (by norm_num))

end Parley.Tests.Stdlib.Continuity.ReciprocalsCloseToAHalf
