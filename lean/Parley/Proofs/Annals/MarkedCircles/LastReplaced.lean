module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Proofs.Annals.MarkedCircles
public import Parley.Proofs.Annals.MarkedCircles.MarkedBySquares
public import Parley.Proofs.Annals.MarkedCircles.MultipleOfCongruent
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentByMultiple

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.LastReplaced

lemma last_replaced (n : ℤ) (hH1 : 0 < n) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : ∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n])) (e : ℤ) (hH7 : e ≡ 2 * (b + c) - d [ZMOD n]) :
    (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ e ≡ v * (s + t) ^ 2 [ZMOD n])) := by
  -- 1. D1, from H5
  have s1 : ∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n]) := hH5
  -- 2. obtain v from line 1
  obtain ⟨v, ⟨s2a, s2b⟩⟩ := s1
  -- 3. obtain s, t from line 2
  obtain ⟨s, t, ⟨⟨s3a, s3b⟩, s3c⟩⟩ := s2b
  -- 4. obtain i: lem:multiple-of-congruent, from 3
  obtain ⟨i, s4⟩ := (Parley.Proofs.Annals.MarkedCircles.MultipleOfCongruent.multiple_of_congruent (a := b) (b := v * s ^ 2) (n := n) hH1 s3a)
  -- 5. obtain j: lem:multiple-of-congruent, from 3
  obtain ⟨j, s5⟩ := (Parley.Proofs.Annals.MarkedCircles.MultipleOfCongruent.multiple_of_congruent (a := c) (b := v * t ^ 2) (n := n) hH1 s3b)
  -- 6. obtain k: lem:multiple-of-congruent, from 3
  obtain ⟨k, s6⟩ := (Parley.Proofs.Annals.MarkedCircles.MultipleOfCongruent.multiple_of_congruent (a := d) (b := v * (s + t) ^ 2) (n := n) hH1 s3c)
  -- 7. obtain l: lem:multiple-of-congruent a := e, b := 2·(b + c) − d, from H7
  obtain ⟨l, s7⟩ := (Parley.Proofs.Annals.MarkedCircles.MultipleOfCongruent.multiple_of_congruent (a := e) (b := 2 * (b + c) - d) (n := n) hH1 hH7)
  -- 8. algebra
  have s8 : v * t ^ 2 = v * (-t) ^ 2 := by ring1
  -- 9. substitute v·t² = v·(−t)² (line 8) into line 3
  have s9 : c ≡ v * (-t) ^ 2 [ZMOD n] := Eq.subst (motive := (fun u : ℤ => c ≡ u [ZMOD n])) s8 s3b
  -- 10. lem:congruent-by-multiple a := e, b := v·(s + (−t))², t := l + 2·i + 2·j − k
  have r961_1 : e - v * (s + -t) ^ 2 = n * (l + 2 * i + 2 * j - k) := by linear_combination (2) * s4 + (2) * s5 + (-1) * s6 + s7
  have s10 : e ≡ v * (s + -t) ^ 2 [ZMOD n] := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.CongruentByMultiple.congruent_by_multiple (a := e) (b := v * (s + -t) ^ 2) (n := n) hH1 (t := l + 2 * i + 2 * j - k) r961_1)
  -- 11. lem:marked-by-squares t := −t, from 2, 3, 9, 10
  exact (Parley.Proofs.Annals.MarkedCircles.MarkedBySquares.marked_by_squares (n := n) hH1 (b := b) (c := c) (d := e) (v := v) s2a (s := s) (t := -t) s3a s9 s10)

end Parley.Proofs.Annals.MarkedCircles.LastReplaced
