module

public import PowerTactics
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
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
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Hammack.CongruentSameGcd.CongruentSameGcd
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentByMultiple
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.OddReciprocity

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.SymbolOfMinusOne

theorem symbol_of_minus_one (m : ℤ) (hH1 : 0 < m) (h : ℤ) (hH2 : 0 ≤ h) (hH3 : m = 2 * h + 1) :
    jacobiSym (-1 : ℤ) m.toNat = (-1) ^ h.toNat := by
  have hD1_kind : 0 < 4 * h + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := 4 * h) (mul_nonneg (by norm_num) (hH2)))
  set! k : ℤ := 4 * h + 1 with hD1
  have hD1_pos := hD1_kind
  have hD2_kind : 0 < 2 * k + 1 := add_pos (mul_pos (by norm_num) (hD1_pos)) (by norm_num)
  set! n : ℤ := 2 * k + 1 with hD2
  have hD2_pos := hD2_kind
  -- 1. calculation
  have s1 : n = 4 * m - 1 := by
    calc n = 2 * k + 1 := by simp (disch := omega) only [hD2]
      _ = 2 * (4 * h + 1) + 1 := congrArg (fun t : ℤ => 2 * t + 1) hD1
      _ = 4 * (2 * h + 1) - 1 := by ring1
      _ = 4 * m - 1 := congrArg (fun t : ℤ => 4 * t - 1) hH3.symm
  -- 2. lem:congruent-by-multiple a := n, b := −1, n := m, t := 4
  have r3363_1 : n - -1 = m * 4 := by linear_combination s1
  have s2 : n ≡ (-1 : ℤ) [ZMOD m] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentByMultiple.congruent_by_multiple (a := n) (b := (-1 : ℤ)) (n := m) hH1 (t := (4 : ℤ)) r3363_1)
  -- 3. lem:congruent-by-multiple a := 2²·m, b := 1, t := 1
  have r3367_1 : 2 ^ 2 * m - 1 = n * 1 := by
    refine (show 2 ^ 2 * m - 1 = n * 1 ↔ 2 ^ 2 * m - 1 = n by simp only [mul_one]).mpr ?_
    linear_combination (-1) * s1
  have s3 : 2 ^ 2 * m ≡ (1 : ℤ) [ZMOD n] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentByMultiple.congruent_by_multiple (a := 2 ^ 2 * m) (b := (1 : ℤ)) (n := n) hD2_pos (t := (1 : ℤ)) r3367_1)
  -- 4. mun:odd-form, from D2
  have s4 : True ∧ ¬ (2 : ℤ) ∣ n := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := n))).mpr ⟨k, rfl⟩
  -- 5. mun:odd-not-divisible, from 4
  have s5 : ¬ (2 : ℤ) ∣ n := by exact (Parley.Items.Stdlib.Divisibility.mun_odd_not_divisible (n := n) s4)
  -- 6. mun:prime-coprime p := 2, a := n, from 5
  have r3377_1 : Nat.Prime (2 : ℤ).toNat := by exact Parley.Items.Stdlib.Divisibility.mun_two_prime
  have s6 : (Int.gcd (2 : ℤ) n : ℤ) = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_prime_coprime (p := (2 : ℤ)) (by norm_num) r3377_1 (a := n) s5)
  -- 7. calculation
  have s7 : (Int.gcd m n : ℤ) = 1 := by
    calc (Int.gcd m n : ℤ) = (Int.gcd n m : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_commutes (a := m) (b := n))
      _ = (Int.gcd (-1 : ℤ) m : ℤ) := by exact (Parley.Proofs.Hammack.CongruentSameGcd.CongruentSameGcd.congruent_same_gcd (a := n) (b := (-1 : ℤ)) (n := m) hH1 s2)
      _ = (Int.gcd (1 : ℤ) m : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_negative (a := (1 : ℤ)) (b := m))
      _ = (Int.gcd m (1 : ℤ) : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_commutes (a := (1 : ℤ)) (b := m))
      _ = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_one (a := m))
  -- 8. thm:symbol-of-square, from 6
  have s8 : jacobiSym (2 ^ 2 : ℤ) n.toNat = 1 := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_of_square (a := (2 : ℤ)) (n := n) hD2_pos s6)
  -- 9. mun:legendre-symbol-integer
  -- 10. calculation
  have s10 : jacobiSym m n.toNat = 1 := by
    calc jacobiSym m n.toNat = 1 * jacobiSym m n.toNat := by
          refine (show jacobiSym m n.toNat = 1 * jacobiSym m n.toNat ↔ jacobiSym m n.toNat = jacobiSym m n.toNat by simp only [one_mul]).mpr ?_
          ring1
      _ = jacobiSym (2 ^ 2 : ℤ) n.toNat * jacobiSym m n.toNat := congrArg (fun t : ℤ => t * jacobiSym m n.toNat) s8.symm
      _ = jacobiSym (2 ^ 2 * m) n.toNat := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_product (a := (2 ^ 2 : ℤ)) (b := m) (n := n) hD2_pos).symm
      _ = jacobiSym (1 : ℤ) n.toNat := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_congruent (a := 2 ^ 2 * m) (b := (1 : ℤ)) (n := n) hD2_pos s4 s3)
      _ = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_symbol_of_one (n := n) hD2_pos)
  -- 11. mun:odd-form, from H3
  have s11 : True ∧ ¬ (2 : ℤ) ∣ m := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := m))).mpr ⟨h, hH3⟩
  -- 12. thm:symbol-congruent, from 2, 11
  have s12 : jacobiSym n m.toNat = jacobiSym (-1 : ℤ) m.toNat := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_congruent (a := n) (b := (-1 : ℤ)) (n := m) hH1 s11 s2)
  -- 13. thm:odd-reciprocity M := m, N := n, from D2, H3, 7
  have s13 : jacobiSym m n.toNat * jacobiSym n m.toNat = (-1) ^ (h * k).toNat := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.OddReciprocity.odd_reciprocity (M := m) hH1 (N := n) hD2_pos s7 (h := h) hH2 hH3 (k := k) (le_of_lt hD1_pos) (by rw [hD2]))
  -- 14. mun:minus-one-even-power
  have s14 : ((-1) ^ (2 * (2 * h ^ 2)).toNat : ℤ) = 1 := by (have hyp := (Parley.Items.Stdlib.Numbers.mun_minus_one_even_power (n := 2 * h ^ 2)); simp only [parley_zpow_toNat (n := 2 * (2 * h ^ 2)) (h := mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (pow_nonneg (hH2) _)))] at hyp ⊢; exact_mod_cast hyp)
  -- 15. calculation
  have s15 : h * k = 2 * (2 * h ^ 2) + h := by
    calc h * k = h * (4 * h + 1) := congrArg (fun t : ℤ => h * t) hD1
      _ = 2 * (2 * h ^ 2) + h := by ring1
  -- 16. mun:legendre-symbol-integer
  -- 17. calculation
  calc jacobiSym (-1 : ℤ) m.toNat = 1 * jacobiSym (-1 : ℤ) m.toNat := by
        refine (show jacobiSym (-1 : ℤ) m.toNat = 1 * jacobiSym (-1 : ℤ) m.toNat ↔ jacobiSym (-1 : ℤ) m.toNat = jacobiSym (-1 : ℤ) m.toNat by simp only [one_mul]).mpr ?_
        ring1
    _ = 1 * jacobiSym n m.toNat := congrArg (fun t : ℤ => 1 * t) s12.symm
    _ = jacobiSym m n.toNat * jacobiSym n m.toNat := congrArg (fun t : ℤ => t * jacobiSym n m.toNat) s10.symm
    _ = (-1) ^ (h * k).toNat := s13
    _ = (-1) ^ (2 * (2 * h ^ 2) + h).toNat := by (have hyp := congrArg (fun t : ℤ => (((-1) ^ t.toNat) : ℤ)) s15; push_cast at hyp ⊢; exact_mod_cast hyp)
    _ = (-1) ^ (2 * (2 * h ^ 2)).toNat * (-1) ^ h.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_sum (a := (-1 : ℤ)) (m := 2 * (2 * h ^ 2)) (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (pow_nonneg (hH2) _))) (n := h) hH2)
    _ = 1 * (-1) ^ h.toNat := congrArg (fun t : ℤ => t * (-1) ^ h.toNat) s14
    _ = (-1) ^ h.toNat := by
        refine (show 1 * (-1) ^ h.toNat = (-1) ^ h.toNat ↔ ((-1) ^ h.toNat : ℤ) = (-1) ^ h.toNat by simp only [one_mul]).mpr ?_
        ring1

end Parley.Proofs.Wiedijk.QuadraticReciprocity.SymbolOfMinusOne
