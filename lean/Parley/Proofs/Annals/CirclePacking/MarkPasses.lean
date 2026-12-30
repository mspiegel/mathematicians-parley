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
public import Parley.Proofs.Annals.CirclePacking.CommonNeighbour
public import Parley.Proofs.Annals.CirclePacking.CongruentModuloSize
public import Parley.Proofs.Annals.CirclePacking.DividesTimes
public import Parley.Proofs.Annals.MarkedCircles.CoprimeDivisors
public import Parley.Proofs.Annals.MarkedCircles.MarkedFromValue
public import Parley.Proofs.Annals.MarkedCircles.MarkedValue
public import Parley.Proofs.Annals.MarkedCircles.MultipleOfCongruent
public import Parley.Proofs.Annals.MarkedCircles.SizeOdd
public import Parley.Proofs.Annals.MarkedCircles.SymbolsAgree
public import Parley.Proofs.Annals.TouchingCircles.GapSquare
public import Parley.Proofs.Annals.TouchingCircles.SidesSum

/-! Written from proofs/annals/circle-packing.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.CirclePacking.MarkPasses

theorem mark_passes (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : ((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2) ∧ a + b + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d))) (n : ℤ) (hH6 : 0 < n) (hH7 : a = n ∨ a = -n) (m : ℤ) (hH8 : 0 < m) (hH9 : b = m ∨ b = -m) (hH10 : ∃ v : ℤ, jacobiSym v m.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (a ≡ v * s ^ 2 [ZMOD m] ∧ c ≡ v * t ^ 2 [ZMOD m]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD m])) :
    (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n])) := by
  -- 1. def:touching, from H5
  have s1 : (8 : ℤ) ∣ a - 5 := hH5.1.1.1.1.1.1
  -- 2. def:touching, from H5
  have s2 : (8 : ℤ) ∣ b - 5 := hH5.1.1.1.1.1.2
  -- 3. lem:size-odd, from H7, 1
  have s3 : True ∧ ¬ (2 : ℤ) ∣ n := by exact (Parley.Proofs.Annals.MarkedCircles.SizeOdd.size_odd (a := a) s1 (n := n) hH6 hH7)
  -- 4. lem:size-odd a := b, n := m, from H9, 2
  have s4 : True ∧ ¬ (2 : ℤ) ∣ m := by exact (Parley.Proofs.Annals.MarkedCircles.SizeOdd.size_odd (a := b) s2 (n := m) hH8 hH9)
  -- 5. obtain x: lem:common-neighbour, from H5, H7, H9
  obtain ⟨x, s5⟩ := (Parley.Proofs.Annals.CirclePacking.CommonNeighbour.common_neighbour (a := a) (b := b) (c := c) (d := d) hH5 (n := n) hH6 hH7 (m := m) hH8 hH9)
  set! e : ℤ := (a + b) * x ^ 2 + -(a + b + c - d) * x + c with hD1
  -- 6. substitute e = (a + b)·x² + (−(a + b + c − d))·x + c (D1) into line 5
  have s6 : (Int.gcd e (n * m) : ℤ) = 1 := Eq.subst (motive := (fun t : ℤ => (Int.gcd t (n * m) : ℤ) = 1)) hD1.symm s5
  -- 7. lem:coprime-divisors x := e, y := e, n := n·m, from 6
  have r292_1 : e ∣ e := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_self (n := e))
  have r292_2 : m ∣ n * m := by exact (Parley.Proofs.Annals.CirclePacking.DividesTimes.divides_times (n := n) hH6 (m := m) hH8)
  have s7 : (Int.gcd e m : ℤ) = 1 := by exact (Parley.Proofs.Annals.MarkedCircles.CoprimeDivisors.coprime_divisors (x := e) (n := n * m) (mul_pos (hH6) (hH8)) s6 (y := e) r292_1 (m := m) hH8 r292_2)
  -- 8. mun:divides-multiple
  have r297_1 : n ∣ n := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_self (n := n))
  have s8 : n ∣ n * m := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_multiple (e := n) (a := n) (x := m) r297_1)
  -- 9. lem:coprime-divisors x := e, y := e, n := n·m, m := n, from 6, 8
  have r301_1 : e ∣ e := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_self (n := e))
  have s9 : (Int.gcd e n : ℤ) = 1 := by exact (Parley.Proofs.Annals.MarkedCircles.CoprimeDivisors.coprime_divisors (x := e) (n := n * m) (mul_pos (hH6) (hH8)) s6 (y := e) r301_1 (m := n) hH6 s8)
  -- 10. algebra, from D1
  have s10 : e - (a * x ^ 2 - (a + c - d) * x + c) = b * (x ^ 2 - x) := by
    simp only [hD1] at ⊢
    ring1
  -- 11. lem:congruent-modulo-size a := b, n := m, x := e, y := a·x² − (a + c − d)·x + c, k := x² − x, from H9, 10
  have s11 : e ≡ a * x ^ 2 - (a + c - d) * x + c [ZMOD m] := by exact (Parley.Proofs.Annals.CirclePacking.CongruentModuloSize.congruent_modulo_size (a := b) (n := m) hH8 hH9 (x := e) (y := a * x ^ 2 - (a + c - d) * x + c) (k := x ^ 2 - x) s10)
  -- 12. thm:marked-value n := m, b := a, from H10, 4, 7, 11
  have s12 : jacobiSym e m.toNat = -1 := by exact (Parley.Proofs.Annals.MarkedCircles.MarkedValue.marked_value (n := m) hH8 s4 (b := a) (c := c) (d := d) hH10 (x := x) (e := e) s11 s7)
  -- 13. def:touching, from H5
  have s13 : 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2 := hH5.1.1.2
  -- 14. calculation
  have s14 : 2 ^ 2 * ((a + b) * e) + 2 ^ 2 * (a * b) = (2 * (a + b) * x - (a + b + c - d)) ^ 2 := by
    calc 2 ^ 2 * ((a + b) * e) + 2 ^ 2 * (a * b) = 2 ^ 2 * ((a + b) * ((a + b) * x ^ 2 + -(a + b + c - d) * x + c)) + 2 ^ 2 * (a * b) := congrArg (fun t : ℤ => 2 ^ 2 * ((a + b) * t) + 2 ^ 2 * (a * b)) hD1
      _ = (2 * (a + b) * x - (a + b + c - d)) ^ 2 := by linear_combination (-1) * s13
  -- 15. thm:sides-sum, from H5
  have s15 : a + b > 0 := by exact (Parley.Proofs.Annals.TouchingCircles.SidesSum.sides_sum (a := a) (b := b) (c := c) (d := d) hH5)
  -- 16. thm:symbols-agree z := 2·(a + b)·x − (a + b + c − d), from H7, H9, 1, 2, 7, 9, 14, 15
  have s16 : jacobiSym e n.toNat = jacobiSym e m.toNat := by exact (Parley.Proofs.Annals.MarkedCircles.SymbolsAgree.symbols_agree (a := a) s1 (n := n) hH6 hH7 (b := b) s2 (m := m) hH8 hH9 s15 (e := e) s9 s7 (z := 2 * (a + b) * x - (a + b + c - d)) s14)
  -- 17. transitivity, from 16, 12
  have s17 : jacobiSym e n.toNat = -1 := by exact Eq.trans s16 s12
  -- 18. algebra, from D1
  have s18 : e - (b * x ^ 2 - (b + c - d) * x + c) = a * (x ^ 2 - x) := by
    simp only [hD1] at ⊢
    ring1
  -- 19. lem:congruent-modulo-size x := e, y := b·x² − (b + c − d)·x + c, k := x² − x, from H7, 18
  have s19 : e ≡ b * x ^ 2 - (b + c - d) * x + c [ZMOD n] := by exact (Parley.Proofs.Annals.CirclePacking.CongruentModuloSize.congruent_modulo_size (a := a) (n := n) hH6 hH7 (x := e) (y := b * x ^ 2 - (b + c - d) * x + c) (k := x ^ 2 - x) s18)
  -- 20. thm:gap-square, from H5
  have s20 : (b + c - d) ^ 2 - 4 * (b * c) = a * (2 * (b + c + d) - a) := by exact (Parley.Proofs.Annals.TouchingCircles.GapSquare.gap_square (a := a) (b := b) (c := c) (d := d) hH5)
  -- 21. lem:congruent-modulo-size x := (b + c − d)², y := 4·(b·c), k := 2·(b + c + d) − a, from H7, 20
  have s21 : (b + c - d) ^ 2 ≡ 4 * (b * c) [ZMOD n] := by exact (Parley.Proofs.Annals.CirclePacking.CongruentModuloSize.congruent_modulo_size (a := a) (n := n) hH6 hH7 (x := (b + c - d) ^ 2) (y := 4 * (b * c)) (k := 2 * (b + c + d) - a) s20)
  -- 22. obtain r: lem:multiple-of-congruent, from 21
  obtain ⟨r, s22⟩ := (Parley.Proofs.Annals.MarkedCircles.MultipleOfCongruent.multiple_of_congruent (a := (b + c - d) ^ 2) (b := 4 * (b * c)) (n := n) hH6 s21)
  -- 23. algebra, from 22
  have s23 : (b + c - d) ^ 2 - 2 ^ 2 * (b * c) = n * r := by linear_combination s22
  -- 24. thm:marked-from-value, from 3, 9, 17, 19, 23
  exact (Parley.Proofs.Annals.MarkedCircles.MarkedFromValue.marked_from_value (n := n) hH6 s3 (b := b) (c := c) (d := d) (r := r) s23 (x := x) (e := e) s19 s9 s17)

end Parley.Proofs.Annals.CirclePacking.MarkPasses
