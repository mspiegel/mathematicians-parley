module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Divisibility
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.OddAboveOne
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.QuadraticReciprocity
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.ReciprocityFromPrimes

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.OddReciprocity

theorem odd_reciprocity (M : ℤ) (hH1 : 0 < M) (N : ℤ) (hH2 : 0 < N) (hH3 : (Int.gcd M N : ℤ) = 1) (h : ℤ) (hH4 : 0 ≤ h) (hH5 : M = 2 * h + 1) (k : ℤ) (hH6 : 0 ≤ k) (hH7 : N = 2 * k + 1) :
    jacobiSym M N.toNat * jacobiSym N M.toNat = (-1) ^ (h * k).toNat := by
  -- 1. mun:odd-form, from H5
  have s1 : True ∧ ¬ (2 : ℤ) ∣ M := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := M))).mpr ⟨h, hH5⟩
  -- 2. mun:odd-form, from H7
  have s2 : True ∧ ¬ (2 : ℤ) ∣ N := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := N))).mpr ⟨k, hH7⟩
  -- 3. proof
  have s3 : ∀ p : ℤ, 0 < p → (∀ s : ℤ, 0 ≤ s → (Nat.Prime p.toNat ∧ p ∣ M) ∧ p = 2 * s + 1 → jacobiSym p N.toNat * jacobiSym N p.toNat = (-1) ^ (s * k).toNat) := by
    intro p hK1
    intro s hK2
    intro hA1
    -- 3.1. def:prime, from A1
    have s3_1 : p > 1 := by exact (((Parley.Items.Stdlib.Divisibility.def_prime (p := p) hK1)).mp hA1.1.1).1
    -- 3.2. proof
    have s3_2 : ∀ q : ℤ, 0 < q → (∀ t : ℤ, 0 ≤ t → (Nat.Prime q.toNat ∧ q ∣ N) ∧ q = 2 * t + 1 → jacobiSym q p.toNat * jacobiSym p q.toNat = (-1) ^ (t * s).toNat) := by
      intro q hK3
      intro t hK4
      intro hA2
      -- 3.2.1. def:prime, from A2
      have s3_2_1 : q > 1 := by exact (((Parley.Items.Stdlib.Divisibility.def_prime (p := q) hK3)).mp hA2.1.1).1
      -- 3.2.2. contradiction
      have s3_2_2 : q ≠ p := by
        intro hS
        -- 3.2.2.1. substitute q = p (S) into A2
        have s3_2_2_1 : p ∣ N := Eq.subst (motive := (fun u : ℤ => u ∣ N)) hS hA2.1.2
        -- 3.2.2.2. thm:divides-gcd, from A1, 3.2.2.1
        have s3_2_2_2 : p ∣ (Int.gcd M N : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.thm_divides_gcd (d := p) (a := M) (b := N) hA1.1.2 s3_2_2_1)
        -- 3.2.2.3. substitute gcd(M, N) = 1 (H3) into line 3.2.2.2
        have s3_2_2_3 : p ∣ (1 : ℤ) := by (have hyp := Eq.subst (motive := (fun u : ℤ => p ∣ u)) hH3 s3_2_2_2; push_cast at hyp ⊢; exact_mod_cast hyp)
        -- 3.2.2.4. mun:divides-one, from 3.2.2.3
        have s3_2_2_4 : p = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_one (d := p) hK1 s3_2_2_3)
        -- 3.2.2.5. substitute p = 1 (line 3.2.2.4) into line 3.1
        have s3_2_2_5 : (1 : ℤ) > 1 := by (have hyp := Eq.subst (motive := (fun u : ℤ => u > 1)) s3_2_2_4 s3_1; revert hyp; norm_num)
        exact absurd s3_2_2_5 (by norm_num)
      -- 3.2.3. lem:odd-above-one, from A1, 3.1
      have s3_2_3 : 0 < s := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.OddAboveOne.odd_above_one (n := p) hK1 s3_1 (h := s) hK2 hA1.2)
      -- 3.2.4. lem:odd-above-one, from A2, 3.2.1
      have s3_2_4 : 0 < t := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.OddAboveOne.odd_above_one (n := q) hK3 s3_2_1 (h := t) hK4 hA2.2)
      -- 3.2.5. thm:quadratic-reciprocity p := q, q := p, h := t, k := s, from A1, A2, 3.2.2, 3.2.3, 3.2.4
      exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.QuadraticReciprocity.quadratic_reciprocity (p := q) hK3 hA2.1.1 (q := p) hK1 hA1.1.1 s3_2_2 (h := t) s3_2_4 hA2.2 (k := s) s3_2_3 hA1.2)
    -- 3.3. lem:reciprocity-from-primes N := p, k := s, M := N, h := k, from H7, 2, 3.2
    have s3_3 : jacobiSym N p.toNat * jacobiSym p N.toNat = (-1) ^ (k * s).toNat := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.ReciprocityFromPrimes.reciprocity_from_primes (N := p) hK1 (k := s) hK2 (M := N) hH2 s2 s3_2 (h := k) hH6 hH7)
    -- 3.4. mun:legendre-symbol-integer
    -- 3.5. mun:legendre-symbol-integer
    -- 3.6. algebra
    have s3_6 : k * s = s * k := by ring1
    -- 3.7. calculation
    calc jacobiSym p N.toNat * jacobiSym N p.toNat = jacobiSym N p.toNat * jacobiSym p N.toNat := by ring1
      _ = (-1) ^ (k * s).toNat := s3_3
      _ = (-1) ^ (s * k).toNat := by (have hyp := congrArg (fun t : ℤ => (((-1) ^ t.toNat) : ℤ)) s3_6; push_cast at hyp ⊢; exact_mod_cast hyp)
  -- 4. lem:reciprocity-from-primes, from H5, 1, 3
  exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.ReciprocityFromPrimes.reciprocity_from_primes (N := N) hH2 (k := k) hH6 (M := M) hH1 s1 s3 (h := h) hH4 hH5)

end Parley.Proofs.Wiedijk.QuadraticReciprocity.OddReciprocity
