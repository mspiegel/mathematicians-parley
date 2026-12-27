module

public import Counting
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Stdlib.Sequences.FactorialOutgrowsPower

/-! Written from tests/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Sequences.PowersOfTwoFromTheThird

theorem powers_of_two_from_the_third :
    (∀ i : ℤ, 0 ≤ i → 2 ^ (3 + i).toNat / (LeanBridges.Counting.factorial (3 + i) : ℚ) ≤ 2 ^ 3 / (LeanBridges.Counting.factorial (3 : ℤ) : ℚ)) := by
  -- 1. mun:factorial-outgrows-power y := 2, K := 3
  have hI : ∀ j : ℤ, 0 ≤ j → 2 ^ (3 + j).toNat / (LeanBridges.Counting.factorial (3 + j) : ℚ) ≤ 2 ^ 3 / (LeanBridges.Counting.factorial (3 : ℤ) : ℚ) := by (have hyp := ((Parley.Stdlib.Sequences.FactorialOutgrowsPower.factorial_outgrows_power (y := (2 : ℝ)) (by norm_num) (K := (3 : ℤ)) (by norm_num) (by norm_num))); rify; exact_mod_cast hyp)
  exact hI

end Parley.Tests.Stdlib.Sequences.PowersOfTwoFromTheThird
