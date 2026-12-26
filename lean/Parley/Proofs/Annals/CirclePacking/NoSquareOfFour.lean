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
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Proofs.Annals.CirclePacking
public import Parley.Items.Proofs.Annals.TouchingCircles
public import Parley.Proofs.Annals.CirclePacking.EndNotSquare
public import Parley.Proofs.Annals.CirclePacking.FiveMoreNotSquare
public import Parley.Proofs.Annals.MarkedCircles.LastTwoExchanged
public import Parley.Proofs.Annals.TouchingCircles.EndsExchanged

/-! Written from proofs/annals/circle-packing.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.CirclePacking.NoSquareOfFour

lemma no_square_of_four (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : (((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2) ∧ a + b + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d))) ∧ (∃ n : ℤ, 0 < n ∧ ((a = n ∨ a = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n]))))) (w : ℤ) :
    (((a ≠ w ^ 2 ∧ b ≠ w ^ 2) ∧ c ≠ w ^ 2) ∧ d ≠ w ^ 2) := by
  -- 1. D3, from H5
  have s1 : ((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2) ∧ a + b + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d)) := hH5.1
  -- 2. D3, from H5
  have s2 : ∃ n : ℤ, 0 < n ∧ ((a = n ∨ a = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n]))) := hH5.2
  -- 3. obtain n from line 2
  obtain ⟨n, s3a, ⟨s3b, s3c⟩⟩ := s2
  -- 4. def:touching, from 1
  have s4 : (8 : ℤ) ∣ a - 5 := s1.1.1.1.1.1.1
  -- 5. def:touching, from 1
  have s5 : (8 : ℤ) ∣ b - 5 := s1.1.1.1.1.1.2
  -- 6. thm:five-more-not-square, from 4
  have s6 : a ≠ w ^ 2 := by exact (Parley.Proofs.Annals.CirclePacking.FiveMoreNotSquare.five_more_not_square (a := a) s4 (w := w))
  -- 7. thm:five-more-not-square, from 5
  have s7 : b ≠ w ^ 2 := by exact (Parley.Proofs.Annals.CirclePacking.FiveMoreNotSquare.five_more_not_square (a := b) s5 (w := w))
  -- 8. thm:end-not-square, from 1, 3
  have s8 : c ≠ w ^ 2 := by exact (Parley.Proofs.Annals.CirclePacking.EndNotSquare.end_not_square (a := a) (b := b) (c := c) (d := d) s1 (n := n) s3a s3b s3c (w := w))
  -- 9. thm:ends-exchanged, from 1
  have s9 : ((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ d) ∧ (4 : ℤ) ∣ c) ∧ 2 * (a ^ 2 + b ^ 2 + d ^ 2 + c ^ 2) = (a + b + d + c) ^ 2) ∧ a + b + d + c > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ d) ∧ p ∣ c)) := by exact (Parley.Proofs.Annals.TouchingCircles.EndsExchanged.ends_exchanged (a := a) (b := b) (c := c) (d := d) s1)
  -- 10. lem:last-two-exchanged, from 3
  have s10 : ∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ d ≡ v * t ^ 2 [ZMOD n]) ∧ c ≡ v * (s + t) ^ 2 [ZMOD n]) := by exact (Parley.Proofs.Annals.MarkedCircles.LastTwoExchanged.last_two_exchanged (n := n) s3a (b := b) (c := c) (d := d) s3c)
  -- 11. thm:end-not-square, from 3, 9, 10
  have s11 : d ≠ w ^ 2 := by exact (Parley.Proofs.Annals.CirclePacking.EndNotSquare.end_not_square (a := a) (b := b) (c := d) (d := c) s9 (n := n) s3a s3b s10 (w := w))
  -- 12. join 6, 7, 8, 11
  exact ⟨⟨⟨s6, s7⟩, s8⟩, s11⟩

end Parley.Proofs.Annals.CirclePacking.NoSquareOfFour
