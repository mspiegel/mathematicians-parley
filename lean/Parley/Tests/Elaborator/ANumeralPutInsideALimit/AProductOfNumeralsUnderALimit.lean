module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-numeral-put-inside-a-limit.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ANumeralPutInsideALimit.AProductOfNumeralsUnderALimit

theorem a_product_of_numerals_under_a_limit (hH1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (4 * (1 / (n : ℝ)) - 4 * 0) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (4 * (1 / (n : ℝ)) - 0) < ε))) := by
  -- 1. substitute
  have c1 : (4 * 0 : ℤ) = 0 := by norm_num
  have row1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (4 * (1 / (n : ℝ)) - 0) < ε)) := by
    have e_w : (4 * 0 : ℝ) = 0 := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) c1; push_cast at hyp ⊢; linear_combination hyp
    exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (4 * (1 / (n : ℝ)) - t) < ε)))) e_w hH1
  exact row1

end Parley.Tests.Elaborator.ANumeralPutInsideALimit.AProductOfNumeralsUnderALimit
