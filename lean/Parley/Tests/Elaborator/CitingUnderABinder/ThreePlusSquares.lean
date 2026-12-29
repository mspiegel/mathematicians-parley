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
public import Parley.Tests.Elaborator.CitingUnderABinder.ConstantPlusValues

/-! Written from tests/elaborator/citing-under-a-binder.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.CitingUnderABinder.ThreePlusSquares

theorem three_plus_squares :
    (∀ n : ℤ, n * n + 3 = 3 + n * n) := by
  -- 1. thm:constant-plus-values
  have hI : ∀ a : ℤ, 3 + a * a = a * a + 3 := by exact ((Parley.Tests.Elaborator.CitingUnderABinder.ConstantPlusValues.constant_plus_values (p := (3 : ℤ)) (f := (fun n : ℤ => n * n))))
  exact fun a => (hI a).symm

end Parley.Tests.Elaborator.CitingUnderABinder.ThreePlusSquares
