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
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Divisibility

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.CoprimeDivisors

lemma coprime_divisors (x : ℤ) (n : ℤ) (hH2 : 0 < n) (hH3 : (Int.gcd x n : ℤ) = 1) (y : ℤ) (hH5 : y ∣ x) (m : ℤ) (hH6 : 0 < m) (hH7 : m ∣ n) :
    (Int.gcd y m : ℤ) = 1 := by
  -- 1. inequalities, from H6
  have s1 : m ≠ 0 := hH6.ne'
  -- 2. contradiction
  have s2 : ¬ (y = 0 ∧ m = 0) := by
    intro hS
    -- 2.1. restate S
    have s2_1 : m = 0 := by exact hS.2
    exact s1 s2_1
  have hD2_kind : 0 < (Int.gcd y m : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_natural (a := y) (b := m) s2)
  set! g : ℤ := (Int.gcd y m : ℤ) with hD2
  have hD2_pos := hD2_kind
  -- 3. mun:gcd-integer, from D2
  have s3 : g ∣ y := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_integer_2 (a := y) (b := m))
  -- 4. mun:gcd-integer, from D2
  have s4 : g ∣ m := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_integer_3 (a := y) (b := m))
  -- 5. mun:divides-transitive, from H5, 3
  have s5 : g ∣ x := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_transitive (d := g) (e := y) (n := x) s3 hH5)
  -- 6. mun:divides-transitive, from H7, 4
  have s6 : g ∣ n := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_transitive (d := g) (e := m) (n := n) s4 hH7)
  -- 7. thm:divides-gcd, from 5, 6
  have s7 : g ∣ (Int.gcd x n : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.thm_divides_gcd (d := g) (a := x) (b := n) s5 s6)
  -- 8. substitute gcd(x, n) = 1 (H3) into line 7
  have s8 : g ∣ (1 : ℤ) := by (have hyp := Eq.subst (motive := (fun t : ℤ => g ∣ t)) hH3 s7; push_cast at hyp ⊢; exact_mod_cast hyp)
  -- 9. mun:divides-one, from D2, 8
  exact (Parley.Items.Stdlib.Divisibility.mun_divides_one (d := (Int.gcd y m : ℤ)) hD2_pos s8)

end Parley.Proofs.Annals.MarkedCircles.CoprimeDivisors
