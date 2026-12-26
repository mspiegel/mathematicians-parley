module

public import Sums
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-sum-over-a-set-taken-to-the-reals.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ASumOverASetTakenToTheReals.ASumOverASetTakenToTheReals

theorem a_sum_over_a_set_taken_to_the_reals (n : ℤ) (hH1 : 0 < n) (q : ℝ) (hH3 : q > 0) (hH4 : (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℚ) : ℚ)) ≤ 2) :
    (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) < 2 + q := by
  -- 1. inequalities, from H3, H4, H5
  linarith only [hH3, (show (∑ᶠ p ∈ {k ∈ (Set.Icc (1 : ℤ) n : Set ℤ) | Nat.Prime k.toNat}, (1 / (p : ℝ) : ℝ)) ≤ 2 by have hyp := (Rat.cast_le (K := ℝ)).mpr hH4; simp only [LeanBridges.Sums.rat_cast_finsum, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at hyp; exact hyp)]

end Parley.Tests.Elaborator.ASumOverASetTakenToTheReals.ASumOverASetTakenToTheReals
