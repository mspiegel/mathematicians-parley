module

public import Functions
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
public import Parley.Proofs.Annals.CirclePacking.BarredAfterSwap
public import Parley.Proofs.Annals.CirclePacking.BarredRenamed
public import Parley.Proofs.Annals.CirclePacking.FirstCirclesBarred
public import Parley.Proofs.Annals.CirclePacking.NoSquareOfFour

/-! Written from proofs/annals/circle-packing.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.CirclePacking.NoSquareCurvature

theorem no_square_curvature (a : ℤ → ℤ) (b : ℤ → ℤ) (c : ℤ → ℤ) (d : ℤ → ℤ) (hH5 : ((a 0 = -3 ∧ b 0 = 5) ∧ c 0 = 8) ∧ d 0 = 8) (hH6 : ∀ n : ℤ, 0 ≤ n → ((((a (n + 1) = 2 * (b n + c n + d n) - a n ∧ b (n + 1) = b n) ∧ c (n + 1) = c n) ∧ d (n + 1) = d n ∨ ((a (n + 1) = a n ∧ b (n + 1) = 2 * (a n + c n + d n) - b n) ∧ c (n + 1) = c n) ∧ d (n + 1) = d n) ∨ ((a (n + 1) = a n ∧ b (n + 1) = b n) ∧ c (n + 1) = 2 * (a n + b n + d n) - c n) ∧ d (n + 1) = d n) ∨ ((a (n + 1) = a n ∧ b (n + 1) = b n) ∧ c (n + 1) = c n) ∧ d (n + 1) = 2 * (a n + b n + c n) - d n) :
    (∀ n : ℤ, 0 ≤ n → (∀ w : ℤ, ((a n ≠ w ^ 2 ∧ b n ≠ w ^ 2) ∧ c n ≠ w ^ 2) ∧ d n ≠ w ^ 2)) := by
  -- 1. induction on n starting at 0
  have s1 : ∀ n : ℤ, 0 ≤ n → (((((((8 : ℤ) ∣ a n - 5 ∧ (8 : ℤ) ∣ b n - 5) ∧ (4 : ℤ) ∣ c n) ∧ (4 : ℤ) ∣ d n) ∧ 2 * (a n ^ 2 + b n ^ 2 + c n ^ 2 + d n ^ 2) = (a n + b n + c n + d n) ^ 2) ∧ a n + b n + c n + d n > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a n) ∧ p ∣ b n) ∧ p ∣ c n) ∧ p ∣ d n))) ∧ (∃ e : ℤ, 0 < e ∧ ((a n = e ∨ a n = -e) ∧ (∃ v : ℤ, jacobiSym v e.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b n ≡ v * s ^ 2 [ZMOD e] ∧ c n ≡ v * t ^ 2 [ZMOD e]) ∧ d n ≡ v * (s + t) ^ 2 [ZMOD e])))) := by
    intro n h_n
    replace h_n : 0 ≤ n := by omega
    induction n, h_n using LeanBridges.Functions.le_induction with
    | base =>
      -- 1.1. lem:barred-renamed p := −3, q := 5, r := 8, s := 8, from H5
      have r1320_1 : (((((((8 : ℤ) ∣ (-3 - 5 : ℤ) ∧ (8 : ℤ) ∣ (5 - 5 : ℤ)) ∧ (4 : ℤ) ∣ (8 : ℤ)) ∧ (4 : ℤ) ∣ (8 : ℤ)) ∧ (2 * ((-3) ^ 2 + 5 ^ 2 + 8 ^ 2 + 8 ^ 2) : ℤ) = (-3 + 5 + 8 + 8) ^ 2) ∧ (-3 + 5 + 8 + 8 : ℤ) > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ (-3 : ℤ)) ∧ p ∣ (5 : ℤ)) ∧ p ∣ (8 : ℤ)) ∧ p ∣ (8 : ℤ)))) ∧ (∃ n : ℤ, 0 < n ∧ ((-3 = n ∨ -3 = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, ((5 : ℤ) ≡ v * s ^ 2 [ZMOD n] ∧ (8 : ℤ) ≡ v * t ^ 2 [ZMOD n]) ∧ (8 : ℤ) ≡ v * (s + t) ^ 2 [ZMOD n])))) := by exact Parley.Proofs.Annals.CirclePacking.FirstCirclesBarred.first_circles_barred
      exact (Parley.Proofs.Annals.CirclePacking.BarredRenamed.barred_renamed (p := (-3 : ℤ)) (q := (5 : ℤ)) (r := (8 : ℤ)) (s := (8 : ℤ)) r1320_1 (a := a 0) (b := b 0) (c := c 0) (d := d 0) hH5)
    | succ n hK1 hIH =>
      -- 1.2. lem:barred-after-swap a := a(n), b := b(n), c := c(n), d := d(n), from H1, H2, H3, H4, H6, IH
      exact (Parley.Proofs.Annals.CirclePacking.BarredAfterSwap.barred_after_swap (a := a n) (b := b n) (c := c n) (d := d n) hIH (p := a (n + 1)) (q := b (n + 1)) (r := c (n + 1)) (s := d (n + 1)) (hH6 n hK1))
  -- 2. proof
  intro n hK2
  intro w
  -- 2.1. instantiate n := n in line 1
  have s2_1 : (((((((8 : ℤ) ∣ a n - 5 ∧ (8 : ℤ) ∣ b n - 5) ∧ (4 : ℤ) ∣ c n) ∧ (4 : ℤ) ∣ d n) ∧ 2 * (a n ^ 2 + b n ^ 2 + c n ^ 2 + d n ^ 2) = (a n + b n + c n + d n) ^ 2) ∧ a n + b n + c n + d n > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a n) ∧ p ∣ b n) ∧ p ∣ c n) ∧ p ∣ d n))) ∧ (∃ e : ℤ, 0 < e ∧ ((a n = e ∨ a n = -e) ∧ (∃ v : ℤ, jacobiSym v e.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, (b n ≡ v * s ^ 2 [ZMOD e] ∧ c n ≡ v * t ^ 2 [ZMOD e]) ∧ d n ≡ v * (s + t) ^ 2 [ZMOD e])))) := by exact (s1 n hK2)
  -- 2.2. lem:no-square-of-four, from H1, H2, H3, H4, 2.1
  exact ⟨⟨⟨by exact ((Parley.Proofs.Annals.CirclePacking.NoSquareOfFour.no_square_of_four (a := a n) (b := b n) (c := c n) (d := d n) s2_1 (w := w))).1.1.1, by exact ((Parley.Proofs.Annals.CirclePacking.NoSquareOfFour.no_square_of_four (a := a n) (b := b n) (c := c n) (d := d n) s2_1 (w := w))).1.1.2⟩, by exact ((Parley.Proofs.Annals.CirclePacking.NoSquareOfFour.no_square_of_four (a := a n) (b := b n) (c := c n) (d := d n) s2_1 (w := w))).1.2⟩, by exact ((Parley.Proofs.Annals.CirclePacking.NoSquareOfFour.no_square_of_four (a := a n) (b := b n) (c := c n) (d := d n) s2_1 (w := w))).2⟩

end Parley.Proofs.Annals.CirclePacking.NoSquareCurvature
