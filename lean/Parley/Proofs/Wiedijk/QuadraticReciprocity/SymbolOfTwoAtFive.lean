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

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.SymbolOfTwoAtFive

theorem symbol_of_two_at_five (n : ℤ) (hH1 : 0 < n) (j : ℤ) (hH2 : 0 ≤ j) (hH3 : n = 8 * j + 5) :
    jacobiSym (2 : ℤ) n.toNat = -1 := by
  have hD1_kind : 0 < 2 * j + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := 2 * j) (mul_nonneg (by norm_num) (hH2)))
  set! h : ℤ := 2 * j + 1 with hD1
  have hD1_pos := hD1_kind
  have hD2_kind : 0 < 2 * h := mul_pos (by norm_num) (hD1_pos)
  set! k : ℤ := 2 * h with hD2
  have hD2_pos := hD2_kind
  have hD3_kind : 0 < 2 * h + 1 := add_pos (mul_pos (by norm_num) (hD1_pos)) (by norm_num)
  set! m : ℤ := 2 * h + 1 with hD3
  have hD3_pos := hD3_kind
  -- 1. calculation
  have s1 : m = 4 * j + 3 := by
    calc m = 2 * h + 1 := by simp (disch := omega) only [hD3]
      _ = 2 * (2 * j + 1) + 1 := congrArg (fun t : ℤ => 2 * t + 1) hD1
      _ = 4 * j + 3 := by ring1
  -- 2. calculation
  have s2 : 2 * m = n + 1 := by
    calc 2 * m = 2 * (4 * j + 3) := congrArg (fun t : ℤ => 2 * t) s1
      _ = 8 * j + 5 + 1 := by ring1
      _ = n + 1 := congrArg (fun t : ℤ => t + 1) hH3.symm
  -- 3. calculation
  have s3 : n = 2 * k + 1 := by
    calc n = n + 1 - 1 := by ring1
      _ = 2 * m - 1 := congrArg (fun t : ℤ => t - 1) s2.symm
      _ = 2 * (2 * h + 1) - 1 := congrArg (fun t : ℤ => 2 * t - 1) hD3
      _ = 2 * (2 * h) + 1 := by ring1
      _ = 2 * k + 1 := congrArg (fun t : ℤ => 2 * t + 1) hD2.symm
  -- 4. lem:congruent-by-multiple a := n, b := −1, n := m, t := 2
  have r3477_1 : n - -1 = m * 2 := by linear_combination (-1) * s2
  have s4 : n ≡ (-1 : ℤ) [ZMOD m] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentByMultiple.congruent_by_multiple (a := n) (b := (-1 : ℤ)) (n := m) hD3_pos (t := (2 : ℤ)) r3477_1)
  -- 5. lem:congruent-by-multiple a := 2·m, b := 1, t := 1
  have r3481_1 : 2 * m - 1 = n * 1 := by
    refine (show 2 * m - 1 = n * 1 ↔ 2 * m - 1 = n by simp only [mul_one]).mpr ?_
    linear_combination s2
  have s5 : 2 * m ≡ (1 : ℤ) [ZMOD n] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentByMultiple.congruent_by_multiple (a := 2 * m) (b := (1 : ℤ)) (n := n) hH1 (t := (1 : ℤ)) r3481_1)
  -- 6. calculation
  have s6 : (Int.gcd m n : ℤ) = 1 := by
    calc (Int.gcd m n : ℤ) = (Int.gcd n m : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_commutes (a := m) (b := n))
      _ = (Int.gcd (-1 : ℤ) m : ℤ) := by exact (Parley.Proofs.Hammack.CongruentSameGcd.CongruentSameGcd.congruent_same_gcd (a := n) (b := (-1 : ℤ)) (n := m) hD3_pos s4)
      _ = (Int.gcd (1 : ℤ) m : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_negative (a := (1 : ℤ)) (b := m))
      _ = (Int.gcd m (1 : ℤ) : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_commutes (a := (1 : ℤ)) (b := m))
      _ = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_one (a := m))
  -- 7. mun:odd-form, from 3
  have s7 : True ∧ ¬ (2 : ℤ) ∣ n := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := n))).mpr ⟨k, s3⟩
  -- 8. mun:odd-form, from D3
  have s8 : True ∧ ¬ (2 : ℤ) ∣ m := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := m))).mpr ⟨h, rfl⟩
  -- 9. mun:odd-form, from D1
  have s9 : True ∧ ¬ (2 : ℤ) ∣ h := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := h))).mpr ⟨j, rfl⟩
  -- 10. mun:minus-one-odd-power, from 9
  have s10 : ((-1) ^ h.toNat : ℤ) = -1 := by (have hyp := (Parley.Items.Stdlib.Numbers.mun_minus_one_odd_power (n := h) s9); simp only [parley_zpow_toNat (n := h) (h := le_of_lt hD1_pos)] at hyp ⊢; exact_mod_cast hyp)
  -- 11. calculation
  have s11 : jacobiSym n m.toNat = -1 := by
    calc jacobiSym n m.toNat = jacobiSym (-1 : ℤ) m.toNat := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_congruent (a := n) (b := (-1 : ℤ)) (n := m) hD3_pos s8 s4)
      _ = (-1) ^ h.toNat := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.SymbolOfMinusOne.symbol_of_minus_one (m := m) hD3_pos (h := h) (le_of_lt hD1_pos) (by rw [hD3]))
      _ = -1 := s10
  -- 12. mun:minus-one-even-power
  have s12 : ((-1) ^ (2 * h ^ 2).toNat : ℤ) = 1 := by (have hyp := (Parley.Items.Stdlib.Numbers.mun_minus_one_even_power (n := h ^ 2)); simp only [parley_zpow_toNat (n := 2 * h ^ 2) (h := mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hD1_pos) _))] at hyp ⊢; exact_mod_cast hyp)
  -- 13. calculation
  have s13 : h * k = 2 * h ^ 2 := by
    calc h * k = h * (2 * h) := congrArg (fun t : ℤ => h * t) hD2
      _ = 2 * h ^ 2 := by ring1
  -- 14. calculation
  have s14 : jacobiSym m n.toNat * jacobiSym n m.toNat = 1 := by
    calc jacobiSym m n.toNat * jacobiSym n m.toNat = (-1) ^ (h * k).toNat := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.OddReciprocity.odd_reciprocity (M := m) hD3_pos (N := n) hH1 s6 (h := h) (le_of_lt hD1_pos) (by rw [hD3]) (k := k) (le_of_lt hD2_pos) s3)
      _ = (-1) ^ (2 * h ^ 2).toNat := by (have hyp := congrArg (fun t : ℤ => (((-1) ^ t.toNat) : ℤ)) s13; push_cast at hyp ⊢; exact_mod_cast hyp)
      _ = 1 := s12
  -- 15. substitute (n | m) = −1 (line 11) into line 14
  have s15 : jacobiSym m n.toNat * -1 = 1 := Eq.subst (motive := (fun t : ℤ => jacobiSym m n.toNat * t = 1)) s11 s14
  -- 16. mun:legendre-symbol-integer
  -- 17. algebra, from 15, 16
  have s17 : jacobiSym m n.toNat = -1 := by linear_combination (-1) * s15
  -- 18. calculation
  have s18 : jacobiSym (2 : ℤ) n.toNat * jacobiSym m n.toNat = 1 := by
    calc jacobiSym (2 : ℤ) n.toNat * jacobiSym m n.toNat = jacobiSym (2 * m) n.toNat := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_product (a := (2 : ℤ)) (b := m) (n := n) hH1).symm
      _ = jacobiSym (1 : ℤ) n.toNat := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_congruent (a := 2 * m) (b := (1 : ℤ)) (n := n) hH1 s7 s5)
      _ = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_symbol_of_one (n := n) hH1)
  -- 19. substitute (m | n) = −1 (line 17) into line 18
  have s19 : jacobiSym (2 : ℤ) n.toNat * -1 = 1 := Eq.subst (motive := (fun t : ℤ => jacobiSym (2 : ℤ) n.toNat * t = 1)) s17 s18
  -- 20. mun:legendre-symbol-integer
  -- 21. algebra, from 19, 20
  linear_combination (-1) * s19

end Parley.Proofs.Wiedijk.QuadraticReciprocity.SymbolOfTwoAtFive
