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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Tests.Elaborator.CitingUnderABinder.ConstantPlusValues

/-! Written from tests/elaborator/citing-under-a-binder.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.CitingUnderABinder.ThreePlusSquaresBesideANumber

theorem three_plus_squares_beside_a_number (n : ℤ) :
    (n < n + 1 ∧ (∀ n : ℤ, n * n + 3 = 3 + n * n)) := by
  -- 1. inequalities
  have s1 : n < n + 1 := by linarith
  -- 2. thm:constant-plus-values
  have s2 : ∀ n : ℤ, n * n + 3 = 3 + n * n := by
    have hI : ∀ a : ℤ, 3 + a * a = a * a + 3 := by exact ((Parley.Tests.Elaborator.CitingUnderABinder.ConstantPlusValues.constant_plus_values (p := (3 : ℤ)) (f := (fun n : ℤ => n * n))))
    exact fun a => (hI a).symm
  -- 3. join 1, 2
  exact ⟨s1, s2⟩

end Parley.Tests.Elaborator.CitingUnderABinder.ThreePlusSquaresBesideANumber
