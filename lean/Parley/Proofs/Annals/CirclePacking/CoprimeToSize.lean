module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility
public import Parley.Proofs.Annals.MarkedCircles.CoprimeDivisors

/-! Written from proofs/annals/circle-packing.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.CirclePacking.CoprimeToSize

lemma coprime_to_size (c : ℤ) (hH1 : 0 < c) (i : ℤ) (hH2 : 0 ≤ i) (q : ℤ) (hH3 : 0 < q) (hH4 : c = 2 ^ i.toNat * q) (g : ℤ) (hH6 : (Int.gcd g q : ℤ) = 1) (l : ℤ) (hH7 : 0 < l) (hH8 : True ∧ ¬ (2 : ℤ) ∣ l) (hH9 : l ∣ g) :
    (Int.gcd c l : ℤ) = 1 := by
  -- 1. lem:coprime-divisors x := g, y := l, n := q, m := q, from H6, H9
  have r809_1 : q ∣ q := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_self (n := q))
  have s1 : (Int.gcd l q : ℤ) = 1 := by exact (Parley.Proofs.Annals.MarkedCircles.CoprimeDivisors.coprime_divisors (x := g) (n := q) hH3 hH6 (y := l) hH9 (m := q) hH3 r809_1)
  -- 2. calculation
  have s2 : (Int.gcd q l : ℤ) = 1 := by
    calc (Int.gcd q l : ℤ) = (Int.gcd l q : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_commutes (a := q) (b := l))
      _ = 1 := s1
  -- 3. mun:prime-coprime
  have r818_1 : Nat.Prime (2 : ℤ).toNat := by exact Parley.Items.Stdlib.Divisibility.mun_two_prime
  have r818_2 : ¬ (2 : ℤ) ∣ l := by exact (Parley.Items.Stdlib.Divisibility.mun_odd_not_divisible (n := l) hH8)
  have s3 : (Int.gcd (2 : ℤ) l : ℤ) = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_prime_coprime (p := (2 : ℤ)) (by norm_num) r818_1 (a := l) r818_2)
  -- 4. mun:coprime-power, from 3
  have s4 : (Int.gcd (2 ^ i.toNat : ℤ) l : ℤ) = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_coprime_power (a := (2 : ℤ)) (b := l) (k := i) hH2 s3)
  -- 5. mun:coprime-product, from 2, 4
  have s5 : (Int.gcd (2 ^ i.toNat * q) l : ℤ) = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_coprime_product (x := (2 ^ i.toNat : ℤ)) (y := q) (n := l) hH7 s4 s2)
  -- 6. substitute c = 2^i·q (H4) into line 5
  exact Eq.subst (motive := (fun t : ℤ => (Int.gcd t l : ℤ) = 1)) hH4.symm s5

end Parley.Proofs.Annals.CirclePacking.CoprimeToSize
