module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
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
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF

/-! Written from tests/elaborator/arguments-equal-by-algebra.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ArgumentsEqualByAlgebra.ValuesOfTwoArgumentsAtArgumentsEqualByAlgebra

theorem values_of_two_arguments_at_arguments_equal_by_algebra (W : ℝ → ℝ → ℝ) (hD1 : ∀ a : ℝ, ∀ b : ℝ, W a b = a * b + 1) (n : ℝ) (m : ℝ) :
    W (n + 1 - 1) m + W n m = 2 * W n m := by
  -- 1. D1
  have s1 : W n m = n * m + 1 := by simp (disch := omega) only [hD1]
  -- 2. algebra
  rw [show W (n + 1 - 1) m = W n m by ring_nf]; ring1

end Parley.Tests.Elaborator.ArgumentsEqualByAlgebra.ValuesOfTwoArgumentsAtArgumentsEqualByAlgebra
