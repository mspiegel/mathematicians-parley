module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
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
public import Parley.Proofs.Annals.MarkedCircles.MinusOneOverFiveMore
public import Parley.Proofs.Annals.MarkedCircles.NaturalSymbolsAgree
public import Parley.Proofs.Annals.MarkedCircles.PositiveSide
public import Parley.Proofs.Annals.MarkedCircles.SizeNotOne

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.SymbolsAgree

theorem symbols_agree (a : ℤ) (hH2 : (8 : ℤ) ∣ a - 5) (n : ℤ) (hH3 : 0 < n) (hH4 : a = n ∨ a = -n) (b : ℤ) (hH6 : (8 : ℤ) ∣ b - 5) (m : ℤ) (hH7 : 0 < m) (hH8 : b = m ∨ b = -m) (hH9 : a + b > 0) (e : ℤ) (hH11 : (Int.gcd e n : ℤ) = 1) (hH12 : (Int.gcd e m : ℤ) = 1) (z : ℤ) (hH14 : 2 ^ 2 * ((a + b) * e) + 2 ^ 2 * (a * b) = z ^ 2) :
    jacobiSym e n.toNat = jacobiSym e m.toNat := by
  -- 1. contradiction
  have s1 : e ≠ 0 := by
    intro hS
    -- 1.1. substitute e = 0 (S) into H11
    have s1_1 : (Int.gcd (0 : ℤ) n : ℤ) = 1 := by (have hyp := Eq.subst (motive := (fun t : ℤ => (Int.gcd t n : ℤ) = 1)) hS hH11; push_cast at hyp ⊢; exact_mod_cast hyp)
    -- 1.2. calculation
    have s1_2 : (Int.gcd (0 : ℤ) n : ℤ) = n := by
      calc (Int.gcd (0 : ℤ) n : ℤ) = (Int.gcd n (0 : ℤ) : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_commutes (a := (0 : ℤ)) (b := n))
        _ = n := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_zero (n := n) (le_of_lt hH3))
    -- 1.3. transitivity, from 1.2, 1.1
    have s1_3 : n = 1 := by exact Eq.trans s1_2.symm s1_1
    -- 1.4. lem:size-not-one, from H2, H4
    have s1_4 : n ≠ 1 := by exact (Parley.Proofs.Annals.MarkedCircles.SizeNotOne.size_not_one (a := a) hH2 (n := n) hH3 hH4)
    exact s1_4 s1_3
  -- 2. mun:integer-sign
  have s2 : 0 ≤ e ∨ 0 ≤ -e := by exact (Parley.Items.Stdlib.Numbers.mun_integer_sign (n := e))
  -- 3. cases, from 2
  rcases s2 with hC1 | hC2
  · skip
    -- 3.1. mun:nat0-nonzero, from C1, 1
    have s3_1 : 0 < e := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_nonzero (m := e) hC1 s1)
    -- 3.2. algebra, from H14
    have s3_2 : z ^ 2 - 2 ^ 2 * (a * b) = e * (2 ^ 2 * (a + b)) := by linear_combination (-1) * hH14
    -- 3.3. lem:natural-symbols-agree t := 2²·(a + b), from H2, H4, H6, H8, H11, H12, 3.1, 3.2
    exact (Parley.Proofs.Annals.MarkedCircles.NaturalSymbolsAgree.natural_symbols_agree (a := a) hH2 (n := n) hH3 hH4 (b := b) hH6 (m := m) hH7 hH8 (e := e) s3_1 hH11 hH12 (z := z) (t := 2 ^ 2 * (a + b)) s3_2)
  · skip
    -- 3.4. contradiction
    have s3_4 : -e ≠ 0 := by
      intro hS1
      -- 3.4.1. algebra, from S1
      have s3_4_1 : e = 0 := by linear_combination (-1) * hS1
      exact s1 s3_4_1
    -- 3.5. mun:nat0-nonzero, from C2, 3.4
    have s3_5 : 0 < -e := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_nonzero (m := -e) hC2 s3_4)
    -- 3.6. mun:product-positive, from H9
    have r795_1 : -e > 0 := by linarith only [s3_5]
    have s3_6 : (a + b) * -e > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_positive (x := a + b) (y := -e) hH9 r795_1)
    -- 3.7. mun:square-nonneg
    have s3_7 : z ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := z))
    -- 3.8. inequalities
    have s3_8 : 2 ^ 2 * ((a + b) * -e) > 0 := by linarith only [s3_6]
    -- 3.9. inequalities, from 3.7, 3.8
    have s3_9 : z ^ 2 + 2 ^ 2 * ((a + b) * -e) > 0 := by linarith only [s3_7, s3_8]
    -- 3.10. substitute
    have s3_10 : 2 ^ 2 * (a * b) > 0 := by
      have c1 : z ^ 2 + 2 ^ 2 * ((a + b) * -e) = 2 ^ 2 * (a * b) := by linear_combination (-1) * hH14
      have row1 : 2 ^ 2 * (a * b) > 0 := Eq.subst (motive := (fun t : ℤ => t > 0)) c1 s3_9
      exact row1
    -- 3.11. inequalities
    have s3_11 : a * b > 0 := by linarith only [s3_10]
    -- 3.12. lem:positive-side, from H4, H9, 3.11
    have s3_12 : a = n := by exact (Parley.Proofs.Annals.MarkedCircles.PositiveSide.positive_side (a := a) (b := b) hH9 s3_11 (n := n) hH3 hH4)
    -- 3.13. inequalities, from H9
    have s3_13 : b + a > 0 := by linarith only [hH9]
    -- 3.14. substitute
    have s3_14 : b * a > 0 := by
      have c1 : a * b = b * a := by ring1
      have row1 : b * a > 0 := Eq.subst (motive := (fun t : ℤ => t > 0)) c1 s3_11
      exact row1
    -- 3.15. lem:positive-side a := b, b := a, n := m, from H8, 3.13, 3.14
    have s3_15 : b = m := by exact (Parley.Proofs.Annals.MarkedCircles.PositiveSide.positive_side (a := b) (b := a) s3_13 s3_14 (n := m) hH7 hH8)
    -- 3.16. substitute a = n (line 3.12) into H2
    have s3_16 : (8 : ℤ) ∣ n - 5 := Eq.subst (motive := (fun t : ℤ => (8 : ℤ) ∣ t - 5)) s3_12 hH2
    -- 3.17. substitute b = m (line 3.15) into H6
    have s3_17 : (8 : ℤ) ∣ m - 5 := Eq.subst (motive := (fun t : ℤ => (8 : ℤ) ∣ t - 5)) s3_15 hH6
    -- 3.18. lem:minus-one-over-five-more, from 3.16
    have s3_18 : jacobiSym (-1 : ℤ) n.toNat = 1 := by exact (Parley.Proofs.Annals.MarkedCircles.MinusOneOverFiveMore.minus_one_over_five_more (n := n) hH3 s3_16)
    -- 3.19. lem:minus-one-over-five-more n := m, from 3.17
    have s3_19 : jacobiSym (-1 : ℤ) m.toNat = 1 := by exact (Parley.Proofs.Annals.MarkedCircles.MinusOneOverFiveMore.minus_one_over_five_more (n := m) hH7 s3_17)
    -- 3.20. calculation
    have s3_20 : (Int.gcd (-e) n : ℤ) = 1 := by
      calc (Int.gcd (-e) n : ℤ) = (Int.gcd e n : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_negative (a := e) (b := n))
        _ = 1 := hH11
    -- 3.21. calculation
    have s3_21 : (Int.gcd (-e) m : ℤ) = 1 := by
      calc (Int.gcd (-e) m : ℤ) = (Int.gcd e m : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_negative (a := e) (b := m))
        _ = 1 := hH12
    -- 3.22. algebra, from H14
    have s3_22 : z ^ 2 - 2 ^ 2 * (a * b) = -e * (2 ^ 2 * -(a + b)) := by linear_combination (-1) * hH14
    -- 3.23. lem:natural-symbols-agree e := −e, t := 2²·(−(a + b)), from H2, H4, H6, H8, 3.5, 3.20, 3.21, 3.22
    have s3_23 : jacobiSym (-e) n.toNat = jacobiSym (-e) m.toNat := by exact (Parley.Proofs.Annals.MarkedCircles.NaturalSymbolsAgree.natural_symbols_agree (a := a) hH2 (n := n) hH3 hH4 (b := b) hH6 (m := m) hH7 hH8 (e := -e) s3_5 s3_20 s3_21 (z := z) (t := 2 ^ 2 * -(a + b)) s3_22)
    -- 3.24. algebra
    have s3_24 : e = -1 * -e := by ring1
    -- 3.25. calculation
    calc jacobiSym e n.toNat = jacobiSym (-1 * -e) n.toNat := congrArg (fun t : ℤ => jacobiSym t n.toNat) s3_24
      _ = jacobiSym (-1 : ℤ) n.toNat * jacobiSym (-e) n.toNat := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_product (a := (-1 : ℤ)) (b := -e) (n := n) hH3)
      _ = 1 * jacobiSym (-e) n.toNat := congrArg (fun t : ℤ => t * jacobiSym (-e) n.toNat) s3_18
      _ = 1 * jacobiSym (-e) m.toNat := congrArg (fun t : ℤ => 1 * t) s3_23
      _ = jacobiSym (-1 : ℤ) m.toNat * jacobiSym (-e) m.toNat := congrArg (fun t : ℤ => t * jacobiSym (-e) m.toNat) s3_19.symm
      _ = jacobiSym (-1 * -e) m.toNat := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_product (a := (-1 : ℤ)) (b := -e) (n := m) hH7).symm
      _ = jacobiSym e m.toNat := congrArg (fun t : ℤ => jacobiSym t m.toNat) s3_24.symm

end Parley.Proofs.Annals.MarkedCircles.SymbolsAgree
