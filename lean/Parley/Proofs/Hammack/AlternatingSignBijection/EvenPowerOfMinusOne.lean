module

public import Functions
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.GroupWithZero.Basic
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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/hammack/alternating-sign-bijection.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.AlternatingSignBijection.EvenPowerOfMinusOne

lemma even_power_of_minus_one (k : ℤ) (hH1 : 0 ≤ k) :
    ((-1) ^ (2 * k).toNat : ℤ) = 1 := by
  -- 1. induction on j starting at 0
  have s1 : ∀ j : ℤ, 0 ≤ j → ((-1) ^ (2 * j).toNat : ℤ) = 1 := by
    intro j h_j
    replace h_j : 0 ≤ j := by omega
    induction j, h_j using LeanBridges.Functions.le_induction with
    | base =>
      -- 1.1. arithmetic
      norm_num
    | succ j hK1 hIH =>
      -- 1.2. algebra
      have s1_2 : 2 * (j + 1) = 2 * j + 2 := by ring1
      -- 1.3. calculation
      calc ((-1) ^ (2 * (j + 1)).toNat : ℤ) = (-1) ^ (2 * j + 2).toNat := by (have hyp := congrArg (fun t : ℤ => (((-1) ^ t.toNat) : ℤ)) s1_2; push_cast at hyp ⊢; exact_mod_cast hyp)
        _ = (-1) ^ (2 * j).toNat * (-1) ^ 2 := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_sum (a := (-1 : ℤ)) (m := 2 * j) (mul_nonneg (by norm_num) (hK1)) (n := (2 : ℤ)) (by norm_num))
        _ = 1 * (-1) ^ 2 := congrArg (fun t : ℤ => t * (-1) ^ 2) hIH
        _ = 1 := by norm_num
  -- 2. instantiate j := k in line 1
  exact (s1 k hH1)

end Parley.Proofs.Hammack.AlternatingSignBijection.EvenPowerOfMinusOne
