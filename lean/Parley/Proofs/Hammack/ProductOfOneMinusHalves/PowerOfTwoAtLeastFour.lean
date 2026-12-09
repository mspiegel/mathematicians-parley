module

public import Functions
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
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
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/hammack/product-of-one-minus-halves.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.ProductOfOneMinusHalves.PowerOfTwoAtLeastFour

lemma power_of_two_at_least_four (m : ℤ) (hH1 : 0 < m) :
    (2 ^ (m + 1).toNat : ℤ) ≥ 4 := by
  -- 1. induction on k starting at 1
  have s1 : ∀ k : ℤ, 0 < k → (2 ^ (k + 1).toNat : ℤ) ≥ 4 := by
    intro k h_k
    replace h_k : 1 ≤ k := by omega
    induction k, h_k using LeanBridges.Functions.le_induction with
    | base =>
      -- 1.1. arithmetic
      norm_num
    | succ k hK hIH =>
      -- 1.2. mun:power-nat a := 2, m := k + 1
      have s1_2 : (0 : ℤ) < 2 ^ (k + 1).toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_nat (a := (2 : ℤ)) (by norm_num) (m := k + 1) (add_nonneg (le_of_lt (lt_of_lt_of_le zero_lt_one hK)) (by norm_num)))
      -- 1.3. inequalities, from 1.2
      have s1_3 : (2 ^ (k + 1).toNat : ℤ) ≥ 0 := by linarith only [s1_2]
      -- 1.4. inequalities, from IH, 1.3
      have s1_4 : (2 ^ (k + 1).toNat + 2 ^ (k + 1).toNat : ℤ) ≥ 4 := by linarith only [hIH, s1_3]
      -- 1.5. calculation
      calc (2 ^ (k + 1 + 1).toNat : ℤ) = 2 ^ (k + 1).toNat * 2 := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := (2 : ℤ)) (m := k + 1) (add_nonneg (le_of_lt (lt_of_lt_of_le zero_lt_one hK)) (by norm_num)))
        _ = 2 ^ (k + 1).toNat + 2 ^ (k + 1).toNat := by ring1
        _ ≥ 4 := s1_4
  -- 2. instantiate k := m in line 1
  exact (s1 m hH1)

end Parley.Proofs.Hammack.ProductOfOneMinusHalves.PowerOfTwoAtLeastFour
