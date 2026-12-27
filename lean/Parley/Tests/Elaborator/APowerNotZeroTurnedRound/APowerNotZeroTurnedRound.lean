module

public import PowerTactics
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/elaborator/a-power-not-zero-turned-round.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.APowerNotZeroTurnedRound.APowerNotZeroTurnedRound

theorem a_power_not_zero_turned_round (x : ℝ) (c : ℝ) (n : ℤ) (hH3 : 0 ≤ n) (hH4 : x ≠ c) :
    True := by
  -- 1. algebra, from H4
  have s1 : 0 ≠ x - c := by intro hyp; exact hH4 (by linear_combination (-1) * hyp)
  -- 2. mun:power-nonzero, from 1
  have s2 : 0 ≠ (x - c) ^ (n + 1).toNat := by (have hyp := (Parley.Items.Stdlib.Numbers.mun_power_nonzero (a := x - c) (Ne.symm s1) (m := n + 1)); simp only [parley_zpow_toNat (n := n + 1) (h := add_nonneg (hH3) (by norm_num))] at hyp ⊢; exact_mod_cast hyp.symm)
  -- 3. membership, from 2
  exact trivial

end Parley.Tests.Elaborator.APowerNotZeroTurnedRound.APowerNotZeroTurnedRound
