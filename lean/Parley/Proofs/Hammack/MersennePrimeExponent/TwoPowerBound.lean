module

public import Functions
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/hammack/mersenne-prime-exponent.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.MersennePrimeExponent.TwoPowerBound

lemma two_power_bound (d : ℤ) (hH1 : 0 < d) :
    2 ^ d.toNat ≥ d + 1 := by
  -- 1. induction on m starting at 1
  have s1 : ∀ m : ℤ, 0 < m → 2 ^ m.toNat ≥ m + 1 := by
    intro m h_m
    replace h_m : 1 ≤ m := by omega
    induction m, h_m using LeanBridges.Functions.le_induction with
    | base =>
      -- 1.1. arithmetic
      have s1_1 : (2 ^ 1 : ℤ) ≥ 1 + 1 := by norm_num
      simpa only [Int.reduceToNat, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using s1_1
    | succ m hK hIH =>
      -- 1.2. mun:exponent-step a := 2
      have s1_2 : (2 ^ (m + 1).toNat : ℤ) = 2 ^ m.toNat * 2 := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := (2 : ℤ)) (m := m) (le_of_lt (lt_of_lt_of_le zero_lt_one hK)))
      -- 1.3. inequalities
      have s1_3 : 2 ^ m.toNat * 2 ≥ (m + 1) * 2 := by linarith only [hIH]
      -- 1.4. inequalities, from K
      have s1_4 : (m + 1) * 2 ≥ m + 1 + 1 := by linarith only [lt_of_lt_of_le zero_lt_one hK]
      -- 1.5. transitivity, from 1.2, 1.3, 1.4
      exact LE.le.trans_eq (le_trans s1_4 s1_3) s1_2.symm
  -- 2. instantiate m := d in line 1
  exact (s1 d hH1)

end Parley.Proofs.Hammack.MersennePrimeExponent.TwoPowerBound
