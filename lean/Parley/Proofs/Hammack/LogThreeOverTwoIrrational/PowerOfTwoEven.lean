module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/hammack/log-three-over-two-irrational.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.LogThreeOverTwoIrrational.PowerOfTwoEven

lemma power_of_two_even (n : ℤ) (hH1 : 0 < n) :
    (2 : ℤ) ∣ (2 ^ n.toNat : ℤ) := by
  -- 1. mun:nat-minus-one
  have s1 : 0 ≤ n - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := n) hH1)
  -- 2. mun:exponent-step a := 2, m := n − 1, from 1
  have s2 : (2 ^ (n - 1 + 1).toNat : ℤ) = 2 ^ (n - 1).toNat * 2 := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := (2 : ℤ)) (m := n - 1) s1)
  -- 3. substitute
  have s3 : (2 ^ n.toNat : ℤ) = 2 ^ (n - 1).toNat * 2 := by
    have c1 : n - 1 + 1 = n := by ring1
    have row1 : (2 ^ n.toNat : ℤ) = 2 ^ (n - 1).toNat * 2 := Eq.subst (motive := (fun t : ℤ => (2 ^ t.toNat : ℤ) = 2 ^ (n - 1).toNat * 2)) c1 s2
    exact row1
  -- 4. algebra, from 3
  have s4 : (2 ^ n.toNat : ℤ) = 2 * 2 ^ (n - 1).toNat := by linear_combination s3
  -- 5. mun:power-integer a := 2, m := n − 1, from 1
  -- 6. mun:even-form n := 2ⁿ, from 4, 5
  exact ((Parley.Items.Stdlib.Divisibility.mun_even_form (n := (2 ^ n.toNat : ℤ)))).mpr ⟨(2 ^ (n - 1).toNat : ℤ), s4⟩

end Parley.Proofs.Hammack.LogThreeOverTwoIrrational.PowerOfTwoEven
