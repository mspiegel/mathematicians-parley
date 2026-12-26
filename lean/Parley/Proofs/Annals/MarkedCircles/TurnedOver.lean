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
public import Mathlib.Tactic.Lemma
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Annals.MarkedCircles.FiveMore
public import Parley.Proofs.Annals.MarkedCircles.SameSign
public import Parley.Proofs.Annals.MarkedCircles.SizeCoprime
public import Parley.Proofs.Annals.MarkedCircles.SymbolSquared
public import Parley.Proofs.Annals.MarkedCircles.ThreeMore
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.OddNaturalForm
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.OddReciprocity
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.SymbolOfMinusOne

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.TurnedOver

lemma turned_over (a : ℤ) (hH2 : (8 : ℤ) ∣ a - 5) (n : ℤ) (hH3 : 0 < n) (hH4 : a = n ∨ a = -n) (m : ℤ) (hH5 : 0 < m) (hH6 : True ∧ ¬ (2 : ℤ) ∣ m) (hH7 : (Int.gcd m n : ℤ) = 1) :
    jacobiSym m n.toNat = jacobiSym a m.toNat := by
  -- 1. obtain h: lem:odd-natural-form, from H6
  obtain ⟨h, s1a, s1b⟩ := (Parley.Proofs.Wiedijk.QuadraticReciprocity.OddNaturalForm.odd_natural_form (n := m) hH5 hH6)
  -- 2. cases, from H4
  have s2 : jacobiSym m n.toNat * jacobiSym a m.toNat = 1 := by
    rcases hH4 with hC1 | hC2
    · skip
      -- 2.1. substitute a = n (C1) into H2
      have s2_1 : (8 : ℤ) ∣ n - 5 := Eq.subst (motive := (fun t : ℤ => (8 : ℤ) ∣ t - 5)) hC1 hH2
      -- 2.2. obtain j: lem:five-more, from 2.1
      obtain ⟨j, s2_2a, s2_2b⟩ := (Parley.Proofs.Annals.MarkedCircles.FiveMore.five_more (n := n) hH3 s2_1)
      -- 2.3. algebra, from 2.2
      have s2_3 : n = 2 * (4 * j + 2) + 1 := by linear_combination s2_2b
      -- 2.4. algebra
      have s2_4 : h * (4 * j + 2) = 2 * (h * (2 * j + 1)) := by ring1
      -- 2.5. mun:minus-one-even-power
      have s2_5 : ((-1) ^ (2 * (h * (2 * j + 1))).toNat : ℤ) = 1 := by (have hyp := (Parley.Items.Stdlib.Numbers.mun_minus_one_even_power (n := h * (2 * j + 1))); simp only [parley_zpow_toNat (n := 2 * (h * (2 * j + 1))) (h := mul_nonneg (by norm_num) (mul_nonneg (s1a) (add_nonneg (mul_nonneg (by norm_num) (s2_2a)) (by norm_num))))] at hyp ⊢; exact_mod_cast hyp)
      -- 2.6. calculation
      calc jacobiSym m n.toNat * jacobiSym a m.toNat = jacobiSym m n.toNat * jacobiSym n m.toNat := congrArg (fun t : ℤ => jacobiSym m n.toNat * jacobiSym t m.toNat) hC1
        _ = (-1) ^ (h * (4 * j + 2)).toNat := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.OddReciprocity.odd_reciprocity (M := m) hH5 (N := n) hH3 hH7 (h := h) s1a s1b (k := 4 * j + 2) (add_nonneg (mul_nonneg (by norm_num) (s2_2a)) (by norm_num)) s2_3)
        _ = (-1) ^ (2 * (h * (2 * j + 1))).toNat := by (have hyp := congrArg (fun t : ℤ => (((-1) ^ t.toNat) : ℤ)) s2_4; push_cast at hyp ⊢; exact_mod_cast hyp)
        _ = 1 := s2_5
    · skip
      -- 2.7. substitute a = −n (C2) into H2
      have s2_7 : (8 : ℤ) ∣ -n - 5 := Eq.subst (motive := (fun t : ℤ => (8 : ℤ) ∣ t - 5)) hC2 hH2
      -- 2.8. obtain j: lem:three-more, from 2.7
      obtain ⟨j, s2_8a, s2_8b⟩ := (Parley.Proofs.Annals.MarkedCircles.ThreeMore.three_more (n := n) hH3 s2_7)
      -- 2.9. algebra, from 2.8
      have s2_9 : n = 2 * (4 * j + 1) + 1 := by linear_combination s2_8b
      -- 2.10. algebra, from C2
      have s2_10 : a = -1 * n := by linear_combination hC2
      -- 2.11. thm:symbol-of-minus-one, from 1
      have s2_11 : jacobiSym (-1 : ℤ) m.toNat = (-1) ^ h.toNat := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.SymbolOfMinusOne.symbol_of_minus_one (m := m) hH5 (h := h) s1a s1b)
      -- 2.12. calculation
      have s2_12 : jacobiSym a m.toNat = (-1) ^ h.toNat * jacobiSym n m.toNat := by
        calc jacobiSym a m.toNat = jacobiSym (-1 * n) m.toNat := congrArg (fun t : ℤ => jacobiSym t m.toNat) s2_10
          _ = jacobiSym (-1 : ℤ) m.toNat * jacobiSym n m.toNat := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_product (a := (-1 : ℤ)) (b := n) (n := m) hH5)
          _ = (-1) ^ h.toNat * jacobiSym n m.toNat := congrArg (fun t : ℤ => t * jacobiSym n m.toNat) s2_11
      -- 2.13. thm:odd-reciprocity M := m, N := n, k := 4·j + 1, from H7, 1, 2.9
      have s2_13 : jacobiSym m n.toNat * jacobiSym n m.toNat = (-1) ^ (h * (4 * j + 1)).toNat := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.OddReciprocity.odd_reciprocity (M := m) hH5 (N := n) hH3 hH7 (h := h) s1a s1b (k := 4 * j + 1) (add_nonneg (mul_nonneg (by norm_num) (s2_8a)) (by norm_num)) s2_9)
      -- 2.14. algebra
      have s2_14 : h + h * (4 * j + 1) = 2 * (h * (2 * j + 1)) := by ring1
      -- 2.15. mun:minus-one-even-power
      have s2_15 : ((-1) ^ (2 * (h * (2 * j + 1))).toNat : ℤ) = 1 := by (have hyp := (Parley.Items.Stdlib.Numbers.mun_minus_one_even_power (n := h * (2 * j + 1))); simp only [parley_zpow_toNat (n := 2 * (h * (2 * j + 1))) (h := mul_nonneg (by norm_num) (mul_nonneg (s1a) (add_nonneg (mul_nonneg (by norm_num) (s2_8a)) (by norm_num))))] at hyp ⊢; exact_mod_cast hyp)
      -- 2.16. mun:legendre-symbol-integer
      -- 2.17. mun:legendre-symbol-integer
      -- 2.18. calculation
      calc jacobiSym m n.toNat * jacobiSym a m.toNat = jacobiSym m n.toNat * ((-1) ^ h.toNat * jacobiSym n m.toNat) := congrArg (fun t : ℤ => jacobiSym m n.toNat * t) s2_12
        _ = (-1) ^ h.toNat * (jacobiSym m n.toNat * jacobiSym n m.toNat) := by ring1
        _ = (-1) ^ h.toNat * (-1) ^ (h * (4 * j + 1)).toNat := congrArg (fun t : ℤ => (-1) ^ h.toNat * t) s2_13
        _ = (-1) ^ (h + h * (4 * j + 1)).toNat := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_sum (a := (-1 : ℤ)) (m := h) s1a (n := h * (4 * j + 1)) (mul_nonneg (s1a) (add_nonneg (mul_nonneg (by norm_num) (s2_8a)) (by norm_num)))).symm
        _ = (-1) ^ (2 * (h * (2 * j + 1))).toNat := by (have hyp := congrArg (fun t : ℤ => (((-1) ^ t.toNat) : ℤ)) s2_14; push_cast at hyp ⊢; exact_mod_cast hyp)
        _ = 1 := s2_15
  -- 3. lem:size-coprime, from H4, H7
  have s3 : (Int.gcd a m : ℤ) = 1 := by exact (Parley.Proofs.Annals.MarkedCircles.SizeCoprime.size_coprime (a := a) (n := n) hH3 hH4 (e := m) hH7)
  -- 4. lem:symbol-squared, from 3
  have s4 : jacobiSym a m.toNat * jacobiSym a m.toNat = 1 := by exact (Parley.Proofs.Annals.MarkedCircles.SymbolSquared.symbol_squared (a := a) (n := m) hH5 s3)
  -- 5. mun:legendre-symbol-integer
  -- 6. mun:legendre-symbol-integer
  -- 7. lem:same-sign u := (m | n), v := (a | m), from 2, 4, 5, 6
  exact (Parley.Proofs.Annals.MarkedCircles.SameSign.same_sign (u := jacobiSym m n.toNat) (v := jacobiSym a m.toNat) s2 s4)

end Parley.Proofs.Annals.MarkedCircles.TurnedOver
