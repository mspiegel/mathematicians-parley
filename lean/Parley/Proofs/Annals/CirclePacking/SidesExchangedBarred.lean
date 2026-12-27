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
public import Parley.Proofs.Annals.CirclePacking.MarkPasses
public import Parley.Proofs.Annals.CirclePacking.SizeOfInteger
public import Parley.Proofs.Annals.TouchingCircles.SideNotZero
public import Parley.Proofs.Annals.TouchingCircles.SidesExchanged

/-! Written from proofs/annals/circle-packing.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.CirclePacking.SidesExchangedBarred

lemma sides_exchanged_barred (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : (((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2) ∧ a + b + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d))) ∧ (∃ n : ℤ, 0 < n ∧ ((a = n ∨ a = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n]))))) :
    ((((((((8 : ℤ) ∣ b - 5 ∧ (8 : ℤ) ∣ a - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (b ^ 2 + a ^ 2 + c ^ 2 + d ^ 2) = (b + a + c + d) ^ 2) ∧ b + a + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ b) ∧ p ∣ a) ∧ p ∣ c) ∧ p ∣ d))) ∧ (∃ n : ℤ, 0 < n ∧ ((b = n ∨ b = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (a ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n]))))) := by
  -- 1. D3, from H5
  have s1 : ((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2) ∧ a + b + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d)) := hH5.1
  -- 2. D3, from H5
  have s2 : ∃ n : ℤ, 0 < n ∧ ((a = n ∨ a = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n]))) := hH5.2
  -- 3. obtain n from line 2
  obtain ⟨n, s3a, ⟨s3b, s3c⟩⟩ := s2
  -- 4. thm:sides-exchanged, from 1
  have s4 : ((((((8 : ℤ) ∣ b - 5 ∧ (8 : ℤ) ∣ a - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (b ^ 2 + a ^ 2 + c ^ 2 + d ^ 2) = (b + a + c + d) ^ 2) ∧ b + a + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ b) ∧ p ∣ a) ∧ p ∣ c) ∧ p ∣ d)) := by exact (Parley.Proofs.Annals.TouchingCircles.SidesExchanged.sides_exchanged (a := a) (b := b) (c := c) (d := d) s1)
  -- 5. def:touching, from 1
  have s5 : (8 : ℤ) ∣ b - 5 := s1.1.1.1.1.1.2
  -- 6. lem:side-not-zero, from 5
  have s6 : b ≠ 0 := by exact (Parley.Proofs.Annals.TouchingCircles.SideNotZero.side_not_zero (x := b) s5)
  -- 7. obtain m: lem:size-of-integer, from 6
  obtain ⟨m, s7a, s7b⟩ := (Parley.Proofs.Annals.CirclePacking.SizeOfInteger.size_of_integer (a := b) s6)
  -- 8. thm:mark-passes a := b, b := a, n := m, m := n, from 3, 4, 7
  have s8 : ∃ v : ℤ, jacobiSym v m.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (a ≡ v * s ^ 2 [ZMOD m] ∧ c ≡ v * t ^ 2 [ZMOD m]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD m]) := by exact (Parley.Proofs.Annals.CirclePacking.MarkPasses.mark_passes (a := b) (b := a) (c := c) (d := d) s4 (n := m) s7a s7b (m := n) s3a s3b s3c)
  -- 9. exhibit, from 7, 8
  have s9 : ∃ n : ℤ, 0 < n ∧ ((b = n ∨ b = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (a ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n]))) := ⟨m, s7a, ⟨s7b, s8⟩⟩
  -- 10. D3, from 4, 9
  exact ⟨s4, s9⟩

end Parley.Proofs.Annals.CirclePacking.SidesExchangedBarred
