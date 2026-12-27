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

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.FirstTwoExchanged

lemma first_two_exchanged (n : ℤ) (hH1 : 0 < n) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : ∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n])) :
    (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (c ≡ v * s ^ 2 [ZMOD n] ∧ b ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n])) := by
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
  -- 5. lem:marked-by-squares s := t, t := s, from 2, 3, 4
  exact (Parley.Proofs.Annals.MarkedCircles.MarkedBySquares.marked_by_squares (n := n) hH1 (b := c) (c := b) (d := d) (v := v) s2a (s := t) (t := s) s3b s3a s4)

end Parley.Proofs.Annals.MarkedCircles.FirstTwoExchanged
