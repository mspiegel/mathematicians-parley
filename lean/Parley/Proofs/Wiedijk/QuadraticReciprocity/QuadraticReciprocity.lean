module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Qify
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Divisibility
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.GaussLemma
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.PrimeNotDividingAnother
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.ReciprocityForOddNumbers

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.QuadraticReciprocity

theorem quadratic_reciprocity (p : ℤ) (hH1 : 0 < p) (hH2 : Nat.Prime p.toNat) (q : ℤ) (hH3 : 0 < q) (hH4 : Nat.Prime q.toNat) (hH5 : p ≠ q) (h : ℤ) (hH6 : 0 < h) (hH7 : p = 2 * h + 1) (k : ℤ) (hH8 : 0 < k) (hH9 : q = 2 * k + 1) :
    jacobiSym p q.toNat * jacobiSym q p.toNat = (-1) ^ (h * k).toNat := by
  set! S : ℤ := ({x ∈ (Set.Icc (1 : ℤ) h : Set ℤ) | 2 * (q * x % p) > p}.ncard : ℤ) with hD1
  set! T : ℤ := ({x ∈ (Set.Icc (1 : ℤ) k : Set ℤ) | 2 * (p * x % q) > q}.ncard : ℤ) with hD2
  -- 1. lem:prime-not-dividing-another, from H2, H4, H5
  have s1 : ¬ p ∣ q := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.PrimeNotDividingAnother.prime_not_dividing_another (p := p) hH1 hH2 (q := q) hH3 hH4 hH5)
  -- 2. restate H5
  have s2 : q ≠ p := by exact Ne.symm hH5
  -- 3. lem:prime-not-dividing-another p := q, q := p, from H2, H4, 2
  have s3 : ¬ q ∣ p := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.PrimeNotDividingAnother.prime_not_dividing_another (p := q) hH3 hH4 (q := p) hH1 hH2 s2)
  -- 4. thm:gauss-lemma a := q, from D1, H2, H7, 1
  have s4 : (jacobiSym q p.toNat : ℚ) = (-1) ^ S := by
    simp only [hD1] at ⊢
    push_cast at ⊢
    exact_mod_cast (Parley.Proofs.Wiedijk.QuadraticReciprocity.GaussLemma.gauss_lemma (p := p) hH1 hH2 (h := h) hH6 hH7 (a := q) s1)
  -- 5. thm:gauss-lemma p := q, h := k, a := p, from D2, H4, H9, 3
  have s5 : (jacobiSym p q.toNat : ℚ) = (-1) ^ T := by
    simp only [hD2] at ⊢
    push_cast at ⊢
    exact_mod_cast (Parley.Proofs.Wiedijk.QuadraticReciprocity.GaussLemma.gauss_lemma (p := q) hH3 hH4 (h := k) hH8 hH9 (a := p) s3)
  -- 6. mun:prime-coprime, from H2, 1
  have s6 : (Int.gcd p q : ℤ) = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_prime_coprime (p := p) hH1 hH2 (a := q) s1)
  -- 7. calculation
  have s7 : (Int.gcd q p : ℤ) = 1 := by
    calc (Int.gcd q p : ℤ) = (Int.gcd p q : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_commutes (a := q) (b := p))
      _ = 1 := s6
  -- 8. thm:reciprocity-for-odd-numbers, from D1, D2, H7, H9, 7
  have s8 : ((-1) ^ S * (-1) ^ T : ℚ) = (-1) ^ (h * k).toNat := by
    simp only [hD1, hD2] at ⊢
    push_cast at ⊢
    exact_mod_cast (Parley.Proofs.Wiedijk.QuadraticReciprocity.ReciprocityForOddNumbers.reciprocity_for_odd_numbers (p := p) hH1 (q := q) hH3 (h := h) hH6 (k := k) hH8 hH7 hH9 s7)
  -- 9. mun:legendre-symbol-integer
  -- 10. mun:legendre-symbol-integer
  -- 11. calculation
  qify
  calc (jacobiSym p q.toNat : ℚ) * (jacobiSym q p.toNat : ℚ) = (jacobiSym q p.toNat : ℚ) * (jacobiSym p q.toNat : ℚ) := by ring1
    _ = (-1) ^ S * (jacobiSym p q.toNat : ℚ) := congrArg (fun t : ℚ => t * (jacobiSym p q.toNat : ℚ)) s4
    _ = (-1) ^ S * (-1) ^ T := congrArg (fun t : ℚ => (-1) ^ S * t) s5
    _ = (-1) ^ (h * k).toNat := s8

end Parley.Proofs.Wiedijk.QuadraticReciprocity.QuadraticReciprocity
