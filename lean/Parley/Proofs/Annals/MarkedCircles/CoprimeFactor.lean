module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Divisibility
public import Parley.Proofs.Annals.MarkedCircles.CoprimeDivisors

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.CoprimeFactor

lemma coprime_factor (x : ℤ) (y : ℤ) (n : ℤ) (hH3 : 0 < n) (hH4 : (Int.gcd (x * y) n : ℤ) = 1) :
    (Int.gcd y n : ℤ) = 1 := by
  -- 1. mun:divides-multiple
  have r120_1 : y ∣ y := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_self (n := y))
  have s1 : y ∣ y * x := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_multiple (e := y) (a := y) (x := x) r120_1)
  -- 2. substitute
  have s2 : y ∣ x * y := by
    have c1 : y * x = x * y := by ring1
    have row1 : y ∣ x * y := Eq.subst (motive := (fun t : ℤ => y ∣ t)) c1 s1
    exact row1
  -- 3. lem:coprime-divisors, from H4, 2
  have r129_1 : n ∣ n := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_self (n := n))
  exact (Parley.Proofs.Annals.MarkedCircles.CoprimeDivisors.coprime_divisors (x := x * y) (n := n) hH3 hH4 (y := y) s2 (m := n) hH3 r129_1)

end Parley.Proofs.Annals.MarkedCircles.CoprimeFactor
