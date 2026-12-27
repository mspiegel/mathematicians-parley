module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic

/-! Written from tests/elaborator/arguments-equal-by-algebra.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ArgumentsEqualByAlgebra.AValueUnequalAtAnArgumentSubstituted

theorem a_value_unequal_at_an_argument_substituted (n : ℤ) (hH1 : 0 < n) (f : ℤ → ℝ) (hH3 : 2 * f n ≠ 6) :
    f (n + 1 - 1) ≠ 3 := by
  -- 1. algebra, from H3
  have s1 : f n ≠ 3 := by intro hyp; exact hH3 (by linear_combination (2) * hyp)
  -- 2. algebra
  have s2 : n = n + 1 - 1 := by ring1
  -- 3. substitute n = n + 1 − 1 (line 2) into line 1
  exact Eq.subst (motive := (fun t : ℤ => f t ≠ 3)) s2 s1

end Parley.Tests.Elaborator.ArgumentsEqualByAlgebra.AValueUnequalAtAnArgumentSubstituted
