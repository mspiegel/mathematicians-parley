module

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Defs.PartialOrder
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
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Divisibility

/-! Written from proofs/annals/quadratic-avoids.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.QuadraticAvoids.CoprimeOnePrimeMore

lemma coprime_one_prime_more (p : ℤ) (hH1 : 0 < p) (hH2 : Nat.Prime p.toNat) (M : ℤ) (hH3 : 0 < M) (a : ℤ) (hH5 : ¬ p ∣ a) (hH6 : (Int.gcd a M : ℤ) = 1) :
    (Int.gcd a (p * M) : ℤ) = 1 := by
  -- 1. contradiction
  have s1 : ¬ (a = 0 ∧ p * M = 0) := by
    intro hS1
    -- 1.1. membership
    have s1_1 : 0 < p * M := mul_pos (hH1) (hH3)
    -- 1.2. inequalities, from 1.1
    have s1_2 : p * M ≠ 0 := s1_1.ne'
    exact s1_2 hS1.2
  have hD1_kind : 0 < (Int.gcd a (p * M) : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_natural (a := a) (b := p * M) s1)
  set! g : ℤ := (Int.gcd a (p * M) : ℤ) with hD1
  have hD1_pos := hD1_kind
  -- 2. mun:gcd-integer, from D1
  have s2 : g ∣ a := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_integer_2 (a := a) (b := p * M))
  -- 3. mun:gcd-integer, from D1
  have s3 : g ∣ p * M := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_integer_3 (a := a) (b := p * M))
  -- 4. contradiction
  have s4 : ¬ p ∣ g := by
    intro hS2
    -- 4.1. mun:divides-transitive, from S2, 2
    have s4_1 : p ∣ a := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_transitive (d := p) (e := g) (n := a) hS2 s2)
    exact hH5 s4_1
  -- 5. mun:prime-coprime, from H2, 4
  have s5 : (Int.gcd p g : ℤ) = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_prime_coprime (p := p) hH1 hH2 (a := g) s4)
  -- 6. substitute
  have s6 : g ∣ M * p := by
    have c1 : p * M = M * p := by ring1
    have row1 : g ∣ M * p := Eq.subst (motive := (fun t : ℤ => g ∣ t)) c1 s3
    exact row1
  -- 7. thm:coprime-divides, from 5, 6
  have s7 : g ∣ M := by exact (Parley.Items.Stdlib.Divisibility.thm_coprime_divides (x := M) (c := p) (n := g) hD1_pos s6 s5)
  -- 8. thm:divides-gcd, from 2, 7
  have s8 : g ∣ (Int.gcd a M : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.thm_divides_gcd (d := g) (a := a) (b := M) s2 s7)
  -- 9. substitute gcd(a, M) = 1 (H6) into line 8
  have s9 : g ∣ (1 : ℤ) := by (have hyp := Eq.subst (motive := (fun t : ℤ => g ∣ t)) hH6 s8; push_cast at hyp ⊢; exact_mod_cast hyp)
  -- 10. mun:divides-one, from D1, 9
  exact (Parley.Items.Stdlib.Divisibility.mun_divides_one (d := (Int.gcd a (p * M) : ℤ)) hD1_pos s9)

end Parley.Proofs.Annals.QuadraticAvoids.CoprimeOnePrimeMore
