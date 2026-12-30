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
public import Parley.Proofs.Annals.MarkedCircles.InverseModulo
public import Parley.Proofs.Annals.MarkedCircles.MarkedBySquares
public import Parley.Proofs.Annals.MarkedCircles.MultipleOfCongruent
public import Parley.Proofs.Annals.MarkedCircles.SquareOverInverse
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentByMultiple

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.MarkedFromValue

theorem marked_from_value (n : ℤ) (hH1 : 0 < n) (hH2 : True ∧ ¬ (2 : ℤ) ∣ n) (b : ℤ) (c : ℤ) (d : ℤ) (r : ℤ) (hH7 : (b + c - d) ^ 2 - 2 ^ 2 * (b * c) = n * r) (x : ℤ) (e : ℤ) (hH10 : e ≡ b * x ^ 2 - (b + c - d) * x + c [ZMOD n]) (hH11 : (Int.gcd e n : ℤ) = 1) (hH12 : jacobiSym e n.toNat = -1) :
    (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n])) := by
  set! p : ℤ := 2 * b * x - (b + c - d) with hD2
  set! q : ℤ := 2 * c - (b + c - d) * x with hD3
  -- 1. mun:odd-not-divisible, from H2
  have s1 : ¬ (2 : ℤ) ∣ n := by exact (Parley.Items.Stdlib.Divisibility.mun_odd_not_divisible (n := n) hH2)
  -- 2. mun:prime-coprime p := 2, a := n, from 1
  have r1181_1 : Nat.Prime (2 : ℤ).toNat := by exact Parley.Items.Stdlib.Divisibility.mun_two_prime
  have s2 : (Int.gcd (2 : ℤ) n : ℤ) = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_prime_coprime (p := (2 : ℤ)) (by norm_num) r1181_1 (a := n) s1)
  -- 3. mun:coprime-product, from H11, 2
  have s3 : (Int.gcd (2 * e) n : ℤ) = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_coprime_product (x := (2 : ℤ)) (y := e) (n := n) hH1 s2 hH11)
  -- 4. obtain u: lem:inverse-modulo a := 2·e, from 3
  obtain ⟨u, s4⟩ := (Parley.Proofs.Annals.MarkedCircles.InverseModulo.inverse_modulo (a := 2 * e) (n := n) hH1 s3)
  -- 5. obtain l: lem:multiple-of-congruent a := e, b := b·x² − (b + c − d)·x + c, from H10
  obtain ⟨l, s5⟩ := (Parley.Proofs.Annals.MarkedCircles.MultipleOfCongruent.multiple_of_congruent (a := e) (b := b * x ^ 2 - (b + c - d) * x + c) (n := n) hH1 hH10)
  -- 6. calculation
  have s6 : p ^ 2 - 2 ^ 2 * (b * e) = n * (r - 2 ^ 2 * (b * l)) := by
    calc p ^ 2 - 2 ^ 2 * (b * e) = (2 * b * x - (b + c - d)) ^ 2 - 2 ^ 2 * (b * e) := congrArg (fun t : ℤ => t ^ 2 - 2 ^ 2 * (b * e)) hD2
      _ = (b + c - d) ^ 2 - 2 ^ 2 * (b * c) - 2 ^ 2 * (b * (e - (b * x ^ 2 - (b + c - d) * x + c))) := by ring1
      _ = n * r - 2 ^ 2 * (b * (e - (b * x ^ 2 - (b + c - d) * x + c))) := congrArg (fun t : ℤ => t - 2 ^ 2 * (b * (e - (b * x ^ 2 - (b + c - d) * x + c)))) hH7
      _ = n * r - 2 ^ 2 * (b * (n * l)) := congrArg (fun t : ℤ => n * r - 2 ^ 2 * (b * t)) s5
      _ = n * (r - 2 ^ 2 * (b * l)) := by ring1
  -- 7. calculation
  have s7 : q ^ 2 - 2 ^ 2 * (c * e) = n * (r * x ^ 2 - 2 ^ 2 * (c * l)) := by
    calc q ^ 2 - 2 ^ 2 * (c * e) = (2 * c - (b + c - d) * x) ^ 2 - 2 ^ 2 * (c * e) := congrArg (fun t : ℤ => t ^ 2 - 2 ^ 2 * (c * e)) hD3
      _ = ((b + c - d) ^ 2 - 2 ^ 2 * (b * c)) * x ^ 2 - 2 ^ 2 * (c * (e - (b * x ^ 2 - (b + c - d) * x + c))) := by ring1
      _ = n * r * x ^ 2 - 2 ^ 2 * (c * (e - (b * x ^ 2 - (b + c - d) * x + c))) := congrArg (fun t : ℤ => t * x ^ 2 - 2 ^ 2 * (c * (e - (b * x ^ 2 - (b + c - d) * x + c)))) hH7
      _ = n * r * x ^ 2 - 2 ^ 2 * (c * (n * l)) := congrArg (fun t : ℤ => n * r * x ^ 2 - 2 ^ 2 * (c * t)) s5
      _ = n * (r * x ^ 2 - 2 ^ 2 * (c * l)) := by ring1
  -- 8. calculation
  have s8 : (p + q) ^ 2 - 2 ^ 2 * (d * e) = n * (r * (x - 1) ^ 2 - 2 ^ 2 * (d * l)) := by
    calc (p + q) ^ 2 - 2 ^ 2 * (d * e) = (2 * b * x - (b + c - d) + q) ^ 2 - 2 ^ 2 * (d * e) := congrArg (fun t : ℤ => (t + q) ^ 2 - 2 ^ 2 * (d * e)) hD2
      _ = (2 * b * x - (b + c - d) + (2 * c - (b + c - d) * x)) ^ 2 - 2 ^ 2 * (d * e) := congrArg (fun t : ℤ => (2 * b * x - (b + c - d) + t) ^ 2 - 2 ^ 2 * (d * e)) hD3
      _ = ((b + c - d) ^ 2 - 2 ^ 2 * (b * c)) * (x - 1) ^ 2 - 2 ^ 2 * (d * (e - (b * x ^ 2 - (b + c - d) * x + c))) := by ring1
      _ = n * r * (x - 1) ^ 2 - 2 ^ 2 * (d * (e - (b * x ^ 2 - (b + c - d) * x + c))) := congrArg (fun t : ℤ => t * (x - 1) ^ 2 - 2 ^ 2 * (d * (e - (b * x ^ 2 - (b + c - d) * x + c)))) hH7
      _ = n * r * (x - 1) ^ 2 - 2 ^ 2 * (d * (n * l)) := congrArg (fun t : ℤ => n * r * (x - 1) ^ 2 - 2 ^ 2 * (d * t)) s5
      _ = n * (r * (x - 1) ^ 2 - 2 ^ 2 * (d * l)) := by ring1
  -- 9. lem:congruent-by-multiple a := p², b := 2²·(b·e), t := r − 2²·(b·l), from 6
  have s9 : p ^ 2 ≡ 2 ^ 2 * (b * e) [ZMOD n] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentByMultiple.congruent_by_multiple (a := p ^ 2) (b := 2 ^ 2 * (b * e)) (n := n) hH1 (t := r - 2 ^ 2 * (b * l)) s6)
  -- 10. lem:congruent-by-multiple a := q², b := 2²·(c·e), t := r·x² − 2²·(c·l), from 7
  have s10 : q ^ 2 ≡ 2 ^ 2 * (c * e) [ZMOD n] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentByMultiple.congruent_by_multiple (a := q ^ 2) (b := 2 ^ 2 * (c * e)) (n := n) hH1 (t := r * x ^ 2 - 2 ^ 2 * (c * l)) s7)
  -- 11. lem:congruent-by-multiple a := (p + q)², b := 2²·(d·e), t := r·(x − 1)² − 2²·(d·l), from 8
  have s11 : (p + q) ^ 2 ≡ 2 ^ 2 * (d * e) [ZMOD n] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentByMultiple.congruent_by_multiple (a := (p + q) ^ 2) (b := 2 ^ 2 * (d * e)) (n := n) hH1 (t := r * (x - 1) ^ 2 - 2 ^ 2 * (d * l)) s8)
  -- 12. lem:square-over-inverse w := b, z := p, from 4, 9
  have s12 : b ≡ e * (u * p) ^ 2 [ZMOD n] := by exact (Parley.Proofs.Annals.MarkedCircles.SquareOverInverse.square_over_inverse (n := n) hH1 (e := e) (u := u) s4 (w := b) (z := p) s9)
  -- 13. lem:square-over-inverse w := c, z := q, from 4, 10
  have s13 : c ≡ e * (u * q) ^ 2 [ZMOD n] := by exact (Parley.Proofs.Annals.MarkedCircles.SquareOverInverse.square_over_inverse (n := n) hH1 (e := e) (u := u) s4 (w := c) (z := q) s10)
  -- 14. lem:square-over-inverse w := d, z := p + q, from 4, 11
  have s14 : d ≡ e * (u * (p + q)) ^ 2 [ZMOD n] := by exact (Parley.Proofs.Annals.MarkedCircles.SquareOverInverse.square_over_inverse (n := n) hH1 (e := e) (u := u) s4 (w := d) (z := p + q) s11)
  -- 15. algebra
  have s15 : e * (u * (p + q)) ^ 2 = e * (u * p + u * q) ^ 2 := by ring1
  -- 16. substitute e·(u·(p + q))² = e·(u·p + u·q)² (line 15) into line 14
  have s16 : d ≡ e * (u * p + u * q) ^ 2 [ZMOD n] := Eq.subst (motive := (fun t : ℤ => d ≡ t [ZMOD n])) s15 s14
  -- 17. lem:marked-by-squares v := e, s := u·p, t := u·q, from H12, 12, 13, 16
  exact (Parley.Proofs.Annals.MarkedCircles.MarkedBySquares.marked_by_squares (n := n) hH1 (b := b) (c := c) (d := d) (v := e) hH12 (s := u * p) (t := u * q) s12 s13 s16)

end Parley.Proofs.Annals.MarkedCircles.MarkedFromValue
