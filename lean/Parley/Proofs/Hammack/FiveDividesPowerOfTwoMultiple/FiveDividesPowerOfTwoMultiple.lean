module

public import Functions
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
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
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Hammack.FiveDividesPowerOfTwoMultiple.FiveDividesHalf

/-! Written from proofs/hammack/five-divides-power-of-two-multiple.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.FiveDividesPowerOfTwoMultiple.FiveDividesPowerOfTwoMultiple

theorem five_divides_power_of_two_multiple (a : ℤ) (n : ℤ) (hH2 : 0 < n) (hH3 : (5 : ℤ) ∣ 2 ^ n.toNat * a) :
    (5 : ℤ) ∣ a := by
  -- the theorem. induction on k starting at 0
  have hG : ∀ k : ℤ, 0 ≤ k → (∀ c : ℤ, (5 : ℤ) ∣ 2 ^ k.toNat * c → (5 : ℤ) ∣ c) := by
    intro k h_k
    replace h_k : 0 ≤ k := by omega
    induction k, h_k using LeanBridges.Functions.le_induction with
    | base =>
      intro c
      intro hA
      -- 1. arithmetic
      have s1 : (2 ^ 0 : ℤ) = 1 := by norm_num
      -- 2. substitute 2^0 = 1 (line 1) into A
      have s2 : (5 : ℤ) ∣ 1 * c := Eq.subst (motive := (fun t : ℤ => (5 : ℤ) ∣ t * c)) s1 hA
      -- 3. restate 2
      simpa only [one_mul] using s2
    | succ k hK hIH =>
      intro c
      intro hA
      -- 4. mun:exponent-step a := 2, m := k
      have s4 : (2 ^ (k + 1).toNat : ℤ) = 2 ^ k.toNat * 2 := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := (2 : ℤ)) (m := k) hK)
      -- 5. algebra, from 4
      have s5 : 2 ^ (k + 1).toNat * c = 2 ^ k.toNat * (2 * c) := by linear_combination (c) * s4
      -- 6. substitute 2^(k + 1)·c = 2^k·(2·c) (line 5) into A
      have s6 : (5 : ℤ) ∣ 2 ^ k.toNat * (2 * c) := Eq.subst (motive := (fun t : ℤ => (5 : ℤ) ∣ t)) s5 hA
      -- 7. instantiate c := 2·c in IH, from 6
      have s7 : (5 : ℤ) ∣ 2 * c := by exact (hIH (2 * c) s6)
      -- 8. lem:five-divides-half b := c, from 7
      exact (Parley.Proofs.Hammack.FiveDividesPowerOfTwoMultiple.FiveDividesHalf.five_divides_half (b := c) s7)
  -- the suffices line. instantiate k := n, c := a in G, from H3
  exact (hG n (le_of_lt hH2) a hH3)

end Parley.Proofs.Hammack.FiveDividesPowerOfTwoMultiple.FiveDividesPowerOfTwoMultiple
