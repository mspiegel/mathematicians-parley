module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.GroupWithZero.Basic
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
public import Parley.Items.Proofs.Annals.TouchingCircles
public import Parley.Items.Stdlib.Divisibility
public import Parley.Proofs.Annals.CirclePacking.CongruentModuloSize
public import Parley.Proofs.Annals.CirclePacking.CoprimeToSize
public import Parley.Proofs.Annals.CirclePacking.DividesSize
public import Parley.Proofs.Annals.CirclePacking.EndNotZero
public import Parley.Proofs.Annals.CirclePacking.MarkPasses
public import Parley.Proofs.Annals.CirclePacking.OddNeighbour
public import Parley.Proofs.Annals.CirclePacking.SizeOfInteger
public import Parley.Proofs.Annals.CirclePacking.SizeSquared
public import Parley.Proofs.Annals.MarkedCircles.CoprimeFactor
public import Parley.Proofs.Annals.MarkedCircles.FurtherMarked
public import Parley.Proofs.Annals.MarkedCircles.MarkedValue
public import Parley.Proofs.Annals.MarkedCircles.SizeOdd
public import Parley.Proofs.Annals.TouchingCircles.FurtherNeighbour
public import Parley.Proofs.Annals.TouchingCircles.SideNotZero
public import Parley.Proofs.Annals.TouchingCircles.SidesExchanged
public import Parley.Proofs.Wiedijk.PerfectNumbers.OddPart

/-! Written from proofs/annals/circle-packing.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.CirclePacking.EndNotSquare

theorem end_not_square (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : ((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2) ∧ a + b + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d))) (n : ℤ) (hH6 : 0 < n) (hH7 : a = n ∨ a = -n) (hH8 : ∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n])) (w : ℤ) :
    c ≠ w ^ 2 := by
  -- the theorem. contradiction
  intro hS
  -- 1. thm:end-not-zero, from H5
  have s1 : c ≠ 0 := by exact (Parley.Proofs.Annals.CirclePacking.EndNotZero.end_not_zero (a := a) (b := b) (c := c) (d := d) hH5)
  -- 2. contradiction
  have s2 : w ≠ 0 := by
    intro hS1
    -- 2.1. substitute w = 0 (S1) into S
    have s2_1 : c = 0 ^ 2 := Eq.subst (motive := (fun t : ℤ => c = t ^ 2)) hS1 hS
    -- 2.2. algebra, from 2.1
    have s2_2 : c = 0 := by linear_combination s2_1
    exact s1 s2_2
  -- 3. obtain r: lem:size-of-integer, from 2
  obtain ⟨r, s3a, s3b⟩ := (Parley.Proofs.Annals.CirclePacking.SizeOfInteger.size_of_integer (a := w) s2)
  -- 4. calculation
  have s4 : c = r ^ 2 := by
    calc c = w ^ 2 := hS
      _ = r ^ 2 := by exact (Parley.Proofs.Annals.CirclePacking.SizeSquared.size_squared (a := w) (n := r) s3a s3b)
  -- 5. membership, from 4
  have s5 : 0 < c := lt_of_lt_of_eq (pow_pos (s3a) _) (s4).symm
  -- 6. obtain i: lem:odd-part n := c, from 5
  obtain ⟨i, s6a, s6b⟩ := (Parley.Proofs.Wiedijk.PerfectNumbers.OddPart.odd_part (n := c) s5)
  -- 7. obtain q from line 6
  obtain ⟨q, s7a, ⟨s7b, s7c⟩⟩ := s6b
  -- 8. mun:divides-multiple
  have r880_1 : q ∣ q := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_self (n := q))
  have s8 : q ∣ q * 2 ^ i.toNat := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_multiple (e := q) (a := q) (x := (2 ^ i.toNat : ℤ)) r880_1)
  -- 9. substitute
  have s9 : q ∣ c := by
    have c1 : q * 2 ^ i.toNat = c := by linear_combination (-1) * s7c
    have row1 : q ∣ c := Eq.subst (motive := (fun t : ℤ => q ∣ t)) c1 s8
    exact row1
  -- 10. obtain k: lem:odd-neighbour, from H5, 7, 9
  obtain ⟨k, s10⟩ := (Parley.Proofs.Annals.CirclePacking.OddNeighbour.odd_neighbour (a := a) (b := b) (c := c) (d := d) hH5 (q := q) s7a s7b s9)
  set! g : ℤ := (a + c) * (2 * k) ^ 2 - (a + c + b - d) * (2 * k) + b with hD1
  set! y : ℤ := (a + c) * (2 * k - 1) ^ 2 - (a + c + b - d) * (2 * k - 1) + b with hD2
  -- 11. substitute g = (a + c)·(2·k)² − (a + c + b − d)·(2·k) + b (D1) into line 10
  have s11 : (Int.gcd g q : ℤ) = 1 := Eq.subst (motive := (fun t : ℤ => (Int.gcd t q : ℤ) = 1)) hD1.symm s10
  -- 12. thm:further-neighbour, from D1, D2, H5
  have s12 : ((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ g - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ y) ∧ 2 * (a ^ 2 + g ^ 2 + c ^ 2 + y ^ 2) = (a + g + c + y) ^ 2) ∧ a + g + c + y > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ g) ∧ p ∣ c) ∧ p ∣ y)) := by exact (Parley.Proofs.Annals.TouchingCircles.FurtherNeighbour.further_neighbour (a := a) (b := b) (c := c) (d := d) hH5 (k := k) (n := g) (by rw [hD1]) (y := y) (by rw [hD2]))
  -- 13. algebra, from D1
  have s13 : g - (c * (2 * k) ^ 2 - (c + b - d) * (2 * k) + b) = a * ((2 * k) ^ 2 - 2 * k) := by
    simp only [hD1] at ⊢
    ring1
  -- 14. lem:congruent-modulo-size x := g, y := c·(2·k)² − (c + b − d)·(2·k) + b, k := (2·k)² − 2·k, from H7, 13
  have s14 : g ≡ c * (2 * k) ^ 2 - (c + b - d) * (2 * k) + b [ZMOD n] := by exact (Parley.Proofs.Annals.CirclePacking.CongruentModuloSize.congruent_modulo_size (a := a) (n := n) hH6 hH7 (x := g) (y := c * (2 * k) ^ 2 - (c + b - d) * (2 * k) + b) (k := (2 * k) ^ 2 - 2 * k) s13)
  -- 15. algebra, from D2
  have s15 : y - (c * (2 * k - 1) ^ 2 - (c + b - d) * (2 * k - 1) + b) = a * ((2 * k - 1) ^ 2 - (2 * k - 1)) := by
    simp only [hD2] at ⊢
    ring1
  -- 16. lem:congruent-modulo-size x := y, y := c·(2·k − 1)² − (c + b − d)·(2·k − 1) + b, k := (2·k − 1)² − (2·k − 1), from H7, 15
  have s16 : y ≡ c * (2 * k - 1) ^ 2 - (c + b - d) * (2 * k - 1) + b [ZMOD n] := by exact (Parley.Proofs.Annals.CirclePacking.CongruentModuloSize.congruent_modulo_size (a := a) (n := n) hH6 hH7 (x := y) (y := c * (2 * k - 1) ^ 2 - (c + b - d) * (2 * k - 1) + b) (k := (2 * k - 1) ^ 2 - (2 * k - 1)) s15)
  -- 17. lem:further-marked x := 2·k, from H8, 14, 16
  have s17 : ∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (g ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ y ≡ v * (s + t) ^ 2 [ZMOD n]) := by exact (Parley.Proofs.Annals.MarkedCircles.FurtherMarked.further_marked (n := n) hH6 (b := b) (c := c) (d := d) hH8 (x := 2 * k) (g := g) s14 (y := y) s16)
  -- 18. thm:sides-exchanged, from 12
  have s18 : ((((((8 : ℤ) ∣ g - 5 ∧ (8 : ℤ) ∣ a - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ y) ∧ 2 * (g ^ 2 + a ^ 2 + c ^ 2 + y ^ 2) = (g + a + c + y) ^ 2) ∧ g + a + c + y > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ g) ∧ p ∣ a) ∧ p ∣ c) ∧ p ∣ y)) := by exact (Parley.Proofs.Annals.TouchingCircles.SidesExchanged.sides_exchanged (a := a) (b := g) (c := c) (d := y) s12)
  -- 19. def:touching, from 18
  have s19 : (8 : ℤ) ∣ g - 5 := s18.1.1.1.1.1.1
  -- 20. lem:side-not-zero, from 19
  have s20 : g ≠ 0 := by exact (Parley.Proofs.Annals.TouchingCircles.SideNotZero.side_not_zero (x := g) s19)
  -- 21. obtain l: lem:size-of-integer, from 20
  obtain ⟨l, s21a, s21b⟩ := (Parley.Proofs.Annals.CirclePacking.SizeOfInteger.size_of_integer (a := g) s20)
  -- 22. lem:size-odd, from 19, 21
  have s22 : True ∧ ¬ (2 : ℤ) ∣ l := by exact (Parley.Proofs.Annals.MarkedCircles.SizeOdd.size_odd (a := g) s19 (n := l) s21a s21b)
  -- 23. lem:divides-size a := g, n := l, p := l, from 21
  have r936_1 : l ∣ l := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_self (n := l))
  have s23 : l ∣ g := by exact (Parley.Proofs.Annals.CirclePacking.DividesSize.divides_size (a := g) (n := l) s21a s21b (p := l) r936_1)
  -- 24. thm:mark-passes a := g, b := a, d := y, n := l, m := n, from H7, 17, 18, 21
  have s24 : ∃ v : ℤ, jacobiSym v l.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (a ≡ v * s ^ 2 [ZMOD l] ∧ c ≡ v * t ^ 2 [ZMOD l]) ∧ y ≡ v * (s + t) ^ 2 [ZMOD l]) := by exact (Parley.Proofs.Annals.CirclePacking.MarkPasses.mark_passes (a := g) (b := a) (c := c) (d := y) s18 (n := l) s21a s21b (m := n) hH6 hH7 s17)
  -- 25. lem:coprime-to-size, from 7, 11, 22, 23
  have s25 : (Int.gcd c l : ℤ) = 1 := by exact (Parley.Proofs.Annals.CirclePacking.CoprimeToSize.coprime_to_size (c := c) (lt_of_lt_of_eq (mul_pos (pow_pos (by norm_num) _) (s7a)) (s7c).symm) (i := i) s6a (q := q) s7a s7c (g := g) s11 (l := l) s21a s22 s23)
  -- 26. algebra
  have s26 : c - (a * 0 ^ 2 - (a + c - y) * 0 + c) = g * 0 := by ring1
  -- 27. lem:congruent-modulo-size a := g, n := l, x := c, y := a·0² − (a + c − y)·0 + c, k := 0, from 21, 26
  have s27 : c ≡ a * 0 ^ 2 - (a + c - y) * 0 + c [ZMOD l] := by exact (Parley.Proofs.Annals.CirclePacking.CongruentModuloSize.congruent_modulo_size (a := g) (n := l) s21a s21b (x := c) (y := a * 0 ^ 2 - (a + c - y) * 0 + c) (k := (0 : ℤ)) s26)
  -- 28. thm:marked-value n := l, b := a, d := y, x := 0, e := c, from 22, 24, 25, 27
  have s28 : jacobiSym c l.toNat = -1 := by exact (Parley.Proofs.Annals.MarkedCircles.MarkedValue.marked_value (n := l) s21a s22 (b := a) (c := c) (d := y) s24 (x := (0 : ℤ)) (e := c) s27 s25)
  -- 29. substitute
  have s29 : (Int.gcd (w * w) l : ℤ) = 1 := by
    have c1 : c = w * w := by linear_combination hS
    have row1 : (Int.gcd (w * w) l : ℤ) = 1 := Eq.subst (motive := (fun t : ℤ => (Int.gcd t l : ℤ) = 1)) c1 s25
    exact row1
  -- 30. lem:coprime-factor x := w, y := w, from 29
  have s30 : (Int.gcd w l : ℤ) = 1 := by exact (Parley.Proofs.Annals.MarkedCircles.CoprimeFactor.coprime_factor (x := w) (y := w) (n := l) s21a s29)
  -- 31. calculation
  have s31 : (-1 : ℤ) = 1 := by
    calc (-1 : ℤ) = jacobiSym c l.toNat := s28.symm
      _ = jacobiSym (w ^ 2) l.toNat := congrArg (fun t : ℤ => jacobiSym t l.toNat) hS
      _ = 1 := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_of_square (a := w) (n := l) s21a s30)
  exact absurd s31 (by norm_num)

end Parley.Proofs.Annals.CirclePacking.EndNotSquare
