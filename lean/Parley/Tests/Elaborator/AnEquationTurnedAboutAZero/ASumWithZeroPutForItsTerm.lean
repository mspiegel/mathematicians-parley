module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic

/-! Written from tests/elaborator/an-equation-turned-about-a-zero.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnEquationTurnedAboutAZero.ASumWithZeroPutForItsTerm

theorem a_sum_with_zero_put_for_its_term (y : ℝ) (K : ℤ) (hH2 : 0 < K) (hH3 : y ^ K.toNat ≤ 5) :
    y ^ (K + 0).toNat ≤ 5 := by
  -- 1. algebra
  have s1 : K + 0 = K := by
    refine (show K + 0 = K ↔ K = K by simp only [add_zero]).mpr ?_
    ring1
  -- 2. substitute K = K + 0 (line 1) into H3
  exact Eq.subst (motive := (fun t : ℤ => y ^ t.toNat ≤ 5)) s1.symm hH3

end Parley.Tests.Elaborator.AnEquationTurnedAboutAZero.ASumWithZeroPutForItsTerm
