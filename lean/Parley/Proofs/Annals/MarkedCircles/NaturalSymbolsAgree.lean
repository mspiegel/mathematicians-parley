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
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Parley.Items.Stdlib.Divisibility
public import Parley.Proofs.Annals.MarkedCircles.CoprimeFactor
public import Parley.Proofs.Annals.MarkedCircles.SameSign
public import Parley.Proofs.Annals.MarkedCircles.SizeCoprime
public import Parley.Proofs.Annals.MarkedCircles.SymbolByOddPart
public import Parley.Proofs.Annals.MarkedCircles.SymbolSquared
public import Parley.Proofs.Hammack.CongruentSameGcd.CongruentSameGcd
public import Parley.Proofs.Wiedijk.PerfectNumbers.OddPart
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentByMultiple

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.NaturalSymbolsAgree

lemma natural_symbols_agree (a : ℤ) (hH2 : (8 : ℤ) ∣ a - 5) (n : ℤ) (hH3 : 0 < n) (hH4 : a = n ∨ a = -n) (b : ℤ) (hH6 : (8 : ℤ) ∣ b - 5) (m : ℤ) (hH7 : 0 < m) (hH8 : b = m ∨ b = -m) (e : ℤ) (hH9 : 0 < e) (hH10 : (Int.gcd e n : ℤ) = 1) (hH11 : (Int.gcd e m : ℤ) = 1) (z : ℤ) (t : ℤ) (hH14 : z ^ 2 - 2 ^ 2 * (a * b) = e * t) :
    jacobiSym e n.toNat = jacobiSym e m.toNat := by
  -- 1. obtain i: lem:odd-part n := e
  obtain ⟨i, s1a, s1b⟩ := (Parley.Proofs.Wiedijk.PerfectNumbers.OddPart.odd_part (n := e) hH9)
  -- 2. obtain w from line 1
  obtain ⟨w, s2a, ⟨s2b, s2c⟩⟩ := s1b
  -- 3. substitute e = 2^i·w (line 2) into H10
  have s3 : (Int.gcd (2 ^ i.toNat * w) n : ℤ) = 1 := Eq.subst (motive := (fun u : ℤ => (Int.gcd u n : ℤ) = 1)) s2c hH10
  -- 4. substitute e = 2^i·w (line 2) into H11
  have s4 : (Int.gcd (2 ^ i.toNat * w) m : ℤ) = 1 := Eq.subst (motive := (fun u : ℤ => (Int.gcd u m : ℤ) = 1)) s2c hH11
  -- 5. lem:coprime-factor, from 3
  have s5 : (Int.gcd w n : ℤ) = 1 := by exact (Parley.Proofs.Annals.MarkedCircles.CoprimeFactor.coprime_factor (x := (2 ^ i.toNat : ℤ)) (y := w) (n := n) hH3 s3)
  -- 6. lem:coprime-factor, from 4
  have s6 : (Int.gcd w m : ℤ) = 1 := by exact (Parley.Proofs.Annals.MarkedCircles.CoprimeFactor.coprime_factor (x := (2 ^ i.toNat : ℤ)) (y := w) (n := m) hH7 s4)
  -- 7. lem:size-coprime, from H4, 5
  have s7 : (Int.gcd a w : ℤ) = 1 := by exact (Parley.Proofs.Annals.MarkedCircles.SizeCoprime.size_coprime (a := a) (n := n) hH3 hH4 (e := w) s5)
  -- 8. lem:size-coprime, from H8, 6
  have s8 : (Int.gcd b w : ℤ) = 1 := by exact (Parley.Proofs.Annals.MarkedCircles.SizeCoprime.size_coprime (a := b) (n := m) hH7 hH8 (e := w) s6)
  -- 9. mun:coprime-product, from 7, 8
  have s9 : (Int.gcd (a * b) w : ℤ) = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_coprime_product (x := a) (y := b) (n := w) s2a s7 s8)
  -- 10. mun:odd-not-divisible, from 2
  have s10 : ¬ (2 : ℤ) ∣ w := by exact (Parley.Items.Stdlib.Divisibility.mun_odd_not_divisible (n := w) s2b)
  -- 11. mun:prime-coprime p := 2, a := w, from 10
  have r585_1 : Nat.Prime (2 : ℤ).toNat := by exact Parley.Items.Stdlib.Divisibility.mun_two_prime
  have s11 : (Int.gcd (2 : ℤ) w : ℤ) = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_prime_coprime (p := (2 : ℤ)) (by norm_num) r585_1 (a := w) s10)
  -- 12. mun:coprime-power, from 11
  have s12 : (Int.gcd (2 ^ 2 : ℤ) w : ℤ) = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_coprime_power (a := (2 : ℤ)) (b := w) (k := (2 : ℤ)) (by norm_num) s11)
  -- 13. mun:coprime-product, from 9, 12
  have s13 : (Int.gcd (2 ^ 2 * (a * b)) w : ℤ) = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_coprime_product (x := (2 ^ 2 : ℤ)) (y := a * b) (n := w) s2a s12 s9)
  -- 14. lem:congruent-by-multiple a := z², b := 2²·(a·b), n := w, t := 2^i·t
  have r595_1 : z ^ 2 - 2 ^ 2 * (a * b) = w * (2 ^ i.toNat * t) := by linear_combination hH14 + (t) * s2c
  have s14 : z ^ 2 ≡ 2 ^ 2 * (a * b) [ZMOD w] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentByMultiple.congruent_by_multiple (a := z ^ 2) (b := 2 ^ 2 * (a * b)) (n := w) s2a (t := 2 ^ i.toNat * t) r595_1)
  -- 15. calculation
  have s15 : (Int.gcd (z * z) w : ℤ) = 1 := by
    calc (Int.gcd (z * z) w : ℤ) = (Int.gcd (z ^ 2) w : ℤ) := by rw [show (Int.gcd (z ^ 2) w : ℤ) = (Int.gcd (z * z) w : ℤ) by ring_nf]
      _ = (Int.gcd (2 ^ 2 * (a * b)) w : ℤ) := by exact (Parley.Proofs.Hammack.CongruentSameGcd.CongruentSameGcd.congruent_same_gcd (a := z ^ 2) (b := 2 ^ 2 * (a * b)) (n := w) s2a s14)
      _ = 1 := s13
  -- 16. lem:coprime-factor, from 15
  have s16 : (Int.gcd z w : ℤ) = 1 := by exact (Parley.Proofs.Annals.MarkedCircles.CoprimeFactor.coprime_factor (x := z) (y := z) (n := w) s2a s15)
  -- 17. thm:symbol-of-square, from 11
  have s17 : jacobiSym (2 ^ 2 : ℤ) w.toNat = 1 := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_of_square (a := (2 : ℤ)) (n := w) s2a s11)
  -- 18. mun:legendre-symbol-integer
  -- 19. mun:legendre-symbol-integer
  -- 20. mun:legendre-symbol-integer
  -- 21. calculation
  have s21 : jacobiSym a w.toNat * jacobiSym b w.toNat = 1 := by
    calc jacobiSym a w.toNat * jacobiSym b w.toNat = jacobiSym (a * b) w.toNat := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_product (a := a) (b := b) (n := w) s2a).symm
      _ = 1 * jacobiSym (a * b) w.toNat := by
          refine (show jacobiSym (a * b) w.toNat = 1 * jacobiSym (a * b) w.toNat ↔ jacobiSym (a * b) w.toNat = jacobiSym (a * b) w.toNat by simp only [one_mul]).mpr ?_
          ring1
      _ = jacobiSym (2 ^ 2 : ℤ) w.toNat * jacobiSym (a * b) w.toNat := congrArg (fun u : ℤ => u * jacobiSym (a * b) w.toNat) s17.symm
      _ = jacobiSym (2 ^ 2 * (a * b)) w.toNat := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_product (a := (2 ^ 2 : ℤ)) (b := a * b) (n := w) s2a).symm
      _ = jacobiSym (z ^ 2) w.toNat := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_congruent (a := 2 ^ 2 * (a * b)) (b := z ^ 2) (n := w) s2a s2b s14.symm)
      _ = 1 := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_of_square (a := z) (n := w) s2a s16)
  -- 22. lem:symbol-squared, from 8
  have s22 : jacobiSym b w.toNat * jacobiSym b w.toNat = 1 := by exact (Parley.Proofs.Annals.MarkedCircles.SymbolSquared.symbol_squared (a := b) (n := w) s2a s8)
  -- 23. lem:same-sign u := (a | w), v := (b | w), from 18, 19, 21, 22
  have s23 : jacobiSym a w.toNat = jacobiSym b w.toNat := by exact (Parley.Proofs.Annals.MarkedCircles.SameSign.same_sign (u := jacobiSym a w.toNat) (v := jacobiSym b w.toNat) s21 s22)
  -- 24. calculation
  calc jacobiSym e n.toNat = jacobiSym (2 ^ i.toNat * w) n.toNat := congrArg (fun u : ℤ => jacobiSym u n.toNat) s2c
    _ = (-1) ^ i.toNat * jacobiSym a w.toNat := by exact (Parley.Proofs.Annals.MarkedCircles.SymbolByOddPart.symbol_by_odd_part (a := a) hH2 (n := n) hH3 hH4 (i := i) s1a (w := w) s2a s2b s3)
    _ = (-1) ^ i.toNat * jacobiSym b w.toNat := congrArg (fun u : ℤ => (-1) ^ i.toNat * u) s23
    _ = jacobiSym (2 ^ i.toNat * w) m.toNat := by exact (Parley.Proofs.Annals.MarkedCircles.SymbolByOddPart.symbol_by_odd_part (a := b) hH6 (n := m) hH7 hH8 (i := i) s1a (w := w) s2a s2b s4).symm
    _ = jacobiSym e m.toNat := congrArg (fun u : ℤ => jacobiSym u m.toNat) s2c.symm

end Parley.Proofs.Annals.MarkedCircles.NaturalSymbolsAgree
