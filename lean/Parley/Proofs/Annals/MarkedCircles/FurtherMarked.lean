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
public import Parley.Proofs.Annals.MarkedCircles.ValueAsSquare

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.FurtherMarked

lemma further_marked (n : ℤ) (hH1 : 0 < n) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : ∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n])) (x : ℤ) (g : ℤ) (hH8 : g ≡ c * x ^ 2 - (c + b - d) * x + b [ZMOD n]) (y : ℤ) (hH10 : y ≡ c * (x - 1) ^ 2 - (c + b - d) * (x - 1) + b [ZMOD n]) :
    (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (g ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ y ≡ v * (s + t) ^ 2 [ZMOD n])) := by
  -- 1. D1, from H5
  have s1 : ∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n]) := hH5
  -- 2. obtain v from line 1
  obtain ⟨v, ⟨s2a, s2b⟩⟩ := s1
  -- 3. obtain s, t from line 2
  obtain ⟨s, t, ⟨⟨s3a, s3b⟩, s3c⟩⟩ := s2b
  -- 4. substitute
  have s4 : d ≡ v * (t + s) ^ 2 [ZMOD n] := by
    have c1 : s + t = t + s := by ring1
    have row1 : d ≡ v * (t + s) ^ 2 [ZMOD n] := Eq.subst (motive := (fun u : ℤ => d ≡ v * u ^ 2 [ZMOD n])) c1 s3c
    exact row1
  -- 5. lem:value-as-square b := c, c := b, s := t, t := s, from 3, 4
  have s5 : c * x ^ 2 - (c + b - d) * x + b ≡ v * (t * x + s) ^ 2 [ZMOD n] := by exact (Parley.Proofs.Annals.MarkedCircles.ValueAsSquare.value_as_square (n := n) hH1 (b := c) (c := b) (d := d) (v := v) (s := t) (t := s) s3b s3a s4 (x := x))
  -- 6. lem:value-as-square b := c, c := b, s := t, t := s, x := x − 1, from 3, 4
  have s6 : c * (x - 1) ^ 2 - (c + b - d) * (x - 1) + b ≡ v * (t * (x - 1) + s) ^ 2 [ZMOD n] := by exact (Parley.Proofs.Annals.MarkedCircles.ValueAsSquare.value_as_square (n := n) hH1 (b := c) (c := b) (d := d) (v := v) (s := t) (t := s) s3b s3a s4 (x := x - 1))
  -- 7. calculation
  have s7 : g ≡ v * (t * x + s) ^ 2 [ZMOD n] := by
    calc g ≡ c * x ^ 2 - (c + b - d) * x + b [ZMOD n] := hH8
      _ ≡ v * (t * x + s) ^ 2 [ZMOD n] := s5
  -- 8. calculation
  have s8 : y ≡ v * (t * (x - 1) + s) ^ 2 [ZMOD n] := by
    calc y ≡ c * (x - 1) ^ 2 - (c + b - d) * (x - 1) + b [ZMOD n] := hH10
      _ ≡ v * (t * (x - 1) + s) ^ 2 [ZMOD n] := s6
  -- 9. algebra
  have s9 : v * (t * (x - 1) + s) ^ 2 = v * (t * x + s + -t) ^ 2 := by ring1
  -- 10. substitute v·(t·(x − 1) + s)² = v·((t·x + s) + (−t))² (line 9) into line 8
  have s10 : y ≡ v * (t * x + s + -t) ^ 2 [ZMOD n] := Eq.subst (motive := (fun u : ℤ => y ≡ u [ZMOD n])) s9 s8
  -- 11. algebra
  have s11 : v * t ^ 2 = v * (-t) ^ 2 := by ring1
  -- 12. substitute v·t² = v·(−t)² (line 11) into line 3
  have s12 : c ≡ v * (-t) ^ 2 [ZMOD n] := Eq.subst (motive := (fun u : ℤ => c ≡ u [ZMOD n])) s11 s3b
  -- 13. lem:marked-by-squares b := g, d := y, s := t·x + s, t := −t, from 2, 7, 10, 12
  exact (Parley.Proofs.Annals.MarkedCircles.MarkedBySquares.marked_by_squares (n := n) hH1 (b := g) (c := c) (d := y) (v := v) s2a (s := t * x + s) (t := -t) s7 s12 s10)

end Parley.Proofs.Annals.MarkedCircles.FurtherMarked
