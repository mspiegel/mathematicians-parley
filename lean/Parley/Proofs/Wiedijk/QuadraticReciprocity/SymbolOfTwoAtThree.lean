module

public import PowerTactics
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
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
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.SymbolOfMinusOne

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.SymbolOfTwoAtThree

theorem symbol_of_two_at_three (n : ℤ) (hH1 : 0 < n) (j : ℤ) (hH2 : 0 ≤ j) (hH3 : n = 8 * j + 3) :
    jacobiSym (2 : ℤ) n.toNat = -1 := by
  have hD1_kind : 0 < 4 * j + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := 4 * j) (mul_nonneg (by norm_num) (hH2)))
  set! m : ℤ := 4 * j + 1 with hD1
  have hD1_pos := hD1_kind
  -- 1. algebra, from D1
  have s1 : m = 2 * (2 * j) + 1 := by
    simp only [hD1] at ⊢
    ring1
  -- 2. calculation
  have s2 : n = 2 * m + 1 := by
    calc n = 8 * j + 3 := hH3
      _ = 2 * (4 * j + 1) + 1 := by ring1
      _ = 2 * m + 1 := congrArg (fun t : ℤ => 2 * t + 1) hD1.symm
  -- 3. lem:congruent-by-multiple a := n, b := 1, n := m, t := 2
  have r3571_1 : n - 1 = m * 2 := by linear_combination s2
  have s3 : n ≡ (1 : ℤ) [ZMOD m] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentByMultiple.congruent_by_multiple (a := n) (b := (1 : ℤ)) (n := m) hD1_pos (t := (2 : ℤ)) r3571_1)
  -- 4. lem:congruent-by-multiple a := 2·m, b := −1, t := 1
  have r3575_1 : 2 * m - -1 = n * 1 := by
    refine (show 2 * m - -1 = n * 1 ↔ 2 * m - -1 = n by simp only [mul_one]).mpr ?_
    linear_combination (-1) * s2
  have s4 : 2 * m ≡ (-1 : ℤ) [ZMOD n] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentByMultiple.congruent_by_multiple (a := 2 * m) (b := (-1 : ℤ)) (n := n) hH1 (t := (1 : ℤ)) r3575_1)
  -- 5. calculation
  have s5 : (Int.gcd m n : ℤ) = 1 := by
    calc (Int.gcd m n : ℤ) = (Int.gcd n m : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_commutes (a := m) (b := n))
      _ = (Int.gcd (1 : ℤ) m : ℤ) := by exact (Parley.Proofs.Hammack.CongruentSameGcd.CongruentSameGcd.congruent_same_gcd (a := n) (b := (1 : ℤ)) (n := m) hD1_pos s3)
      _ = (Int.gcd m (1 : ℤ) : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_commutes (a := (1 : ℤ)) (b := m))
      _ = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_one (a := m))
  -- 6. mun:odd-form, from 2
  have s6 : True ∧ ¬ (2 : ℤ) ∣ n := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := n))).mpr ⟨m, s2⟩
  -- 7. mun:odd-form, from 1
  have s7 : True ∧ ¬ (2 : ℤ) ∣ m := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := m))).mpr ⟨2 * j, s1⟩
  -- 8. mun:minus-one-odd-power, from 7
  have s8 : ((-1) ^ m.toNat : ℤ) = -1 := by (have hyp := (Parley.Items.Stdlib.Numbers.mun_minus_one_odd_power (n := m) s7); simp only [parley_zpow_toNat (n := m) (h := le_of_lt hD1_pos)] at hyp ⊢; exact_mod_cast hyp)
  -- 9. mun:minus-one-even-power
  have s9 : ((-1) ^ (2 * (j * m)).toNat : ℤ) = 1 := by (have hyp := (Parley.Items.Stdlib.Numbers.mun_minus_one_even_power (n := j * m)); simp only [parley_zpow_toNat (n := 2 * (j * m)) (h := mul_nonneg (by norm_num) (mul_nonneg (hH2) (le_of_lt hD1_pos)))] at hyp ⊢; exact_mod_cast hyp)
  -- 10. algebra
  have s10 : 2 * j * m = 2 * (j * m) := by ring1
  -- 11. calculation
  have s11 : jacobiSym n m.toNat = 1 := by
    calc jacobiSym n m.toNat = jacobiSym (1 : ℤ) m.toNat := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_congruent (a := n) (b := (1 : ℤ)) (n := m) hD1_pos s7 s3)
      _ = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_symbol_of_one (n := m) hD1_pos)
  -- 12. mun:legendre-symbol-integer
  -- 13. calculation
  have s13 : jacobiSym m n.toNat = 1 := by
    calc jacobiSym m n.toNat = jacobiSym m n.toNat * 1 := by
          refine (show jacobiSym m n.toNat = jacobiSym m n.toNat * 1 ↔ jacobiSym m n.toNat = jacobiSym m n.toNat by simp only [mul_one]).mpr ?_
          ring1
      _ = jacobiSym m n.toNat * jacobiSym n m.toNat := congrArg (fun t : ℤ => jacobiSym m n.toNat * t) s11.symm
      _ = (-1) ^ (2 * j * m).toNat := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.OddReciprocity.odd_reciprocity (M := m) hD1_pos (N := n) hH1 s5 (h := 2 * j) (mul_nonneg (by norm_num) (hH2)) s1 (k := m) (le_of_lt hD1_pos) s2)
      _ = (-1) ^ (2 * (j * m)).toNat := by (have hyp := congrArg (fun t : ℤ => (((-1) ^ t.toNat) : ℤ)) s10; push_cast at hyp ⊢; exact_mod_cast hyp)
      _ = 1 := s9
  -- 14. mun:legendre-symbol-integer
  -- 15. calculation
  calc jacobiSym (2 : ℤ) n.toNat = jacobiSym (2 : ℤ) n.toNat * 1 := by
        refine (show jacobiSym (2 : ℤ) n.toNat = jacobiSym (2 : ℤ) n.toNat * 1 ↔ jacobiSym (2 : ℤ) n.toNat = jacobiSym (2 : ℤ) n.toNat by simp only [mul_one]).mpr ?_
        ring1
    _ = jacobiSym (2 : ℤ) n.toNat * jacobiSym m n.toNat := congrArg (fun t : ℤ => jacobiSym (2 : ℤ) n.toNat * t) s13.symm
    _ = jacobiSym (2 * m) n.toNat := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_product (a := (2 : ℤ)) (b := m) (n := n) hH1).symm
    _ = jacobiSym (-1 : ℤ) n.toNat := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_congruent (a := 2 * m) (b := (-1 : ℤ)) (n := n) hH1 s6 s4)
    _ = (-1) ^ m.toNat := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.SymbolOfMinusOne.symbol_of_minus_one (m := n) hH1 (h := m) (le_of_lt hD1_pos) s2)
    _ = -1 := s8

end Parley.Proofs.Wiedijk.QuadraticReciprocity.SymbolOfTwoAtThree
