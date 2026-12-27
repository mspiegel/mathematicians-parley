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
public import Parley.Proofs.Annals.CirclePacking.BarredRenamed
public import Parley.Proofs.Annals.CirclePacking.EndSwappedBarred
public import Parley.Proofs.Annals.CirclePacking.EndsExchangedBarred
public import Parley.Proofs.Annals.CirclePacking.SecondSideSwappedBarred
public import Parley.Proofs.Annals.CirclePacking.SidesExchangedBarred

/-! Written from proofs/annals/circle-packing.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.CirclePacking.BarredAfterSwap

lemma barred_after_swap (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : (((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2) ∧ a + b + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d))) ∧ (∃ n : ℤ, 0 < n ∧ ((a = n ∨ a = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n]))))) (p : ℤ) (q : ℤ) (r : ℤ) (s : ℤ) (hH10 : ((((p = 2 * (b + c + d) - a ∧ q = b) ∧ r = c) ∧ s = d ∨ ((p = a ∧ q = 2 * (a + c + d) - b) ∧ r = c) ∧ s = d) ∨ ((p = a ∧ q = b) ∧ r = 2 * (a + b + d) - c) ∧ s = d) ∨ ((p = a ∧ q = b) ∧ r = c) ∧ s = 2 * (a + b + c) - d) :
    ((((((((8 : ℤ) ∣ p - 5 ∧ (8 : ℤ) ∣ q - 5) ∧ (4 : ℤ) ∣ r) ∧ (4 : ℤ) ∣ s) ∧ 2 * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) = (p + q + r + s) ^ 2) ∧ p + q + r + s > 0) ∧ ¬ (∃ e : ℤ, 0 < e ∧ ((((Nat.Prime e.toNat ∧ e ∣ p) ∧ e ∣ q) ∧ e ∣ r) ∧ e ∣ s))) ∧ (∃ n : ℤ, 0 < n ∧ ((p = n ∨ p = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ a : ℤ, ∃ t : ℤ, (q ≡ v * a ^ 2 [ZMOD n] ∧ r ≡ v * t ^ 2 [ZMOD n]) ∧ s ≡ v * (a + t) ^ 2 [ZMOD n]))))) := by
  -- 1. cases, from H10
  rcases hH10 with ((hC1 | hC2) | hC3) | hC4
  · skip
    -- 1.1. lem:sides-exchanged-barred, from H5
    have s1_1 : (((((((8 : ℤ) ∣ b - 5 ∧ (8 : ℤ) ∣ a - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (b ^ 2 + a ^ 2 + c ^ 2 + d ^ 2) = (b + a + c + d) ^ 2) ∧ b + a + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ b) ∧ p ∣ a) ∧ p ∣ c) ∧ p ∣ d))) ∧ (∃ n : ℤ, 0 < n ∧ ((b = n ∨ b = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (a ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n])))) := by exact (Parley.Proofs.Annals.CirclePacking.SidesExchangedBarred.sides_exchanged_barred (a := a) (b := b) (c := c) (d := d) hH5)
    -- 1.2. lem:second-side-swapped-barred a := b, b := a, from 1.1
    have s1_2 : (((((((8 : ℤ) ∣ b - 5 ∧ (8 : ℤ) ∣ 2 * (b + c + d) - a - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (b ^ 2 + (2 * (b + c + d) - a) ^ 2 + c ^ 2 + d ^ 2) = (b + (2 * (b + c + d) - a) + c + d) ^ 2) ∧ b + (2 * (b + c + d) - a) + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ b) ∧ p ∣ 2 * (b + c + d) - a) ∧ p ∣ c) ∧ p ∣ d))) ∧ (∃ n : ℤ, 0 < n ∧ ((b = n ∨ b = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (2 * (b + c + d) - a ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n])))) := by exact (Parley.Proofs.Annals.CirclePacking.SecondSideSwappedBarred.second_side_swapped_barred (a := b) (b := a) (c := c) (d := d) s1_1)
    -- 1.3. lem:sides-exchanged-barred, from 1.2
    have s1_3 : (((((((8 : ℤ) ∣ 2 * (b + c + d) - a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * ((2 * (b + c + d) - a) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (2 * (b + c + d) - a + b + c + d) ^ 2) ∧ 2 * (b + c + d) - a + b + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ 2 * (b + c + d) - a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d))) ∧ (∃ n : ℤ, 0 < n ∧ ((2 * (b + c + d) - a = n ∨ 2 * (b + c + d) - a = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n])))) := by exact (Parley.Proofs.Annals.CirclePacking.SidesExchangedBarred.sides_exchanged_barred (a := b) (b := 2 * (b + c + d) - a) (c := c) (d := d) s1_2)
    -- 1.4. lem:barred-renamed p := 2·(b + c + d) − a, q := b, r := c, s := d, a := p, b := q, c := r, d := s, from C1, 1.3
    exact (Parley.Proofs.Annals.CirclePacking.BarredRenamed.barred_renamed (p := 2 * (b + c + d) - a) (q := b) (r := c) (s := d) s1_3 (a := p) (b := q) (c := r) (d := s) hC1)
  · skip
    -- 1.5. lem:second-side-swapped-barred, from H5
    have s1_5 : (((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ 2 * (a + c + d) - b - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (a ^ 2 + (2 * (a + c + d) - b) ^ 2 + c ^ 2 + d ^ 2) = (a + (2 * (a + c + d) - b) + c + d) ^ 2) ∧ a + (2 * (a + c + d) - b) + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ 2 * (a + c + d) - b) ∧ p ∣ c) ∧ p ∣ d))) ∧ (∃ n : ℤ, 0 < n ∧ ((a = n ∨ a = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (2 * (a + c + d) - b ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n])))) := by exact (Parley.Proofs.Annals.CirclePacking.SecondSideSwappedBarred.second_side_swapped_barred (a := a) (b := b) (c := c) (d := d) hH5)
    -- 1.6. lem:barred-renamed p := a, q := 2·(a + c + d) − b, r := c, s := d, a := p, b := q, c := r, d := s, from C2, 1.5
    exact (Parley.Proofs.Annals.CirclePacking.BarredRenamed.barred_renamed (p := a) (q := 2 * (a + c + d) - b) (r := c) (s := d) s1_5 (a := p) (b := q) (c := r) (d := s) hC2)
  · skip
    -- 1.7. lem:end-swapped-barred, from H5
    have s1_7 : (((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ 2 * (a + b + d) - c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (a ^ 2 + b ^ 2 + (2 * (a + b + d) - c) ^ 2 + d ^ 2) = (a + b + (2 * (a + b + d) - c) + d) ^ 2) ∧ a + b + (2 * (a + b + d) - c) + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ 2 * (a + b + d) - c) ∧ p ∣ d))) ∧ (∃ n : ℤ, 0 < n ∧ ((a = n ∨ a = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ 2 * (a + b + d) - c ≡ v * t ^ 2 [ZMOD n]) ∧ d ≡ v * (s + t) ^ 2 [ZMOD n])))) := by exact (Parley.Proofs.Annals.CirclePacking.EndSwappedBarred.end_swapped_barred (a := a) (b := b) (c := c) (d := d) hH5)
    -- 1.8. lem:barred-renamed p := a, q := b, r := 2·(a + b + d) − c, s := d, a := p, b := q, c := r, d := s, from C3, 1.7
    exact (Parley.Proofs.Annals.CirclePacking.BarredRenamed.barred_renamed (p := a) (q := b) (r := 2 * (a + b + d) - c) (s := d) s1_7 (a := p) (b := q) (c := r) (d := s) hC3)
  · skip
    -- 1.9. lem:ends-exchanged-barred, from H5
    have s1_9 : (((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ d) ∧ (4 : ℤ) ∣ c) ∧ 2 * (a ^ 2 + b ^ 2 + d ^ 2 + c ^ 2) = (a + b + d + c) ^ 2) ∧ a + b + d + c > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ d) ∧ p ∣ c))) ∧ (∃ n : ℤ, 0 < n ∧ ((a = n ∨ a = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ d ≡ v * t ^ 2 [ZMOD n]) ∧ c ≡ v * (s + t) ^ 2 [ZMOD n])))) := by exact (Parley.Proofs.Annals.CirclePacking.EndsExchangedBarred.ends_exchanged_barred (a := a) (b := b) (c := c) (d := d) hH5)
    -- 1.10. lem:end-swapped-barred c := d, d := c, from 1.9
    have s1_10 : (((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ 2 * (a + b + c) - d) ∧ (4 : ℤ) ∣ c) ∧ 2 * (a ^ 2 + b ^ 2 + (2 * (a + b + c) - d) ^ 2 + c ^ 2) = (a + b + (2 * (a + b + c) - d) + c) ^ 2) ∧ a + b + (2 * (a + b + c) - d) + c > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ 2 * (a + b + c) - d) ∧ p ∣ c))) ∧ (∃ n : ℤ, 0 < n ∧ ((a = n ∨ a = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ 2 * (a + b + c) - d ≡ v * t ^ 2 [ZMOD n]) ∧ c ≡ v * (s + t) ^ 2 [ZMOD n])))) := by exact (Parley.Proofs.Annals.CirclePacking.EndSwappedBarred.end_swapped_barred (a := a) (b := b) (c := d) (d := c) s1_9)
    -- 1.11. lem:ends-exchanged-barred, from 1.10
    have s1_11 : (((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ 2 * (a + b + c) - d) ∧ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + (2 * (a + b + c) - d) ^ 2) = (a + b + c + (2 * (a + b + c) - d)) ^ 2) ∧ a + b + c + (2 * (a + b + c) - d) > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ 2 * (a + b + c) - d))) ∧ (∃ n : ℤ, 0 < n ∧ ((a = n ∨ a = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b ≡ v * s ^ 2 [ZMOD n] ∧ c ≡ v * t ^ 2 [ZMOD n]) ∧ 2 * (a + b + c) - d ≡ v * (s + t) ^ 2 [ZMOD n])))) := by exact (Parley.Proofs.Annals.CirclePacking.EndsExchangedBarred.ends_exchanged_barred (a := a) (b := b) (c := 2 * (a + b + c) - d) (d := c) s1_10)
    -- 1.12. lem:barred-renamed p := a, q := b, r := c, s := 2·(a + b + c) − d, a := p, b := q, c := r, d := s, from C4, 1.11
    exact (Parley.Proofs.Annals.CirclePacking.BarredRenamed.barred_renamed (p := a) (q := b) (r := c) (s := 2 * (a + b + c) - d) s1_11 (a := p) (b := q) (c := r) (d := s) hC4)

end Parley.Proofs.Annals.CirclePacking.BarredAfterSwap
