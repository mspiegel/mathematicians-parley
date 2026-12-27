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

namespace Parley.Proofs.Annals.MarkedCircles.LastTwoExchanged

lemma last_two_exchanged (n : ℤ) (hH1 : 0 < n) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : ∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n])) :
    (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ d ≡ v * t ^ 2 [ZMOD n]) ∧ c ≡ v * (s + t) ^ 2 [ZMOD n])) := by
  -- 1. D1, from H5
  have s1 : ∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n]) := hH5
  -- 2. obtain v from line 1
  obtain ⟨v, ⟨s2a, s2b⟩⟩ := s1
  -- 3. obtain s, t from line 2
  obtain ⟨s, t, ⟨⟨s3a, s3b⟩, s3c⟩⟩ := s2b
  -- 4. algebra
  have s4 : v * (s + t) ^ 2 = v * (-(s + t)) ^ 2 := by ring1
  -- 5. substitute v·(s + t)² = v·(−(s + t))² (line 4) into line 3
  have s5 : d ≡ v * (-(s + t)) ^ 2 [ZMOD n] := Eq.subst (motive := (fun u : ℤ => d ≡ u [ZMOD n])) s4 s3c
  -- 6. algebra
  have s6 : v * t ^ 2 = v * (s + -(s + t)) ^ 2 := by ring1
  -- 7. substitute v·t² = v·(s + (−(s + t)))² (line 6) into line 3
  have s7 : c ≡ v * (s + -(s + t)) ^ 2 [ZMOD n] := Eq.subst (motive := (fun u : ℤ => c ≡ u [ZMOD n])) s6 s3b
  -- 8. lem:marked-by-squares c := d, d := c, t := −(s + t), from 2, 3, 5, 7
  exact (Parley.Proofs.Annals.MarkedCircles.MarkedBySquares.marked_by_squares (n := n) hH1 (b := b) (c := d) (d := c) (v := v) s2a (s := s) (t := -(s + t)) s3a s5 s7)

end Parley.Proofs.Annals.MarkedCircles.LastTwoExchanged
