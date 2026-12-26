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
public import Mathlib.Tactic.NormNum.Core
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
public import Parley.Items.Stdlib.Reasoning
public import Parley.Proofs.Annals.MarkedCircles.MarkedBySquares
public import Parley.Proofs.Annals.TouchingCircles.FirstCircles
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.SymbolOfTwoAtThree

/-! Written from proofs/annals/circle-packing.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.CirclePacking.FirstCirclesBarred

lemma first_circles_barred :
    ((((((((8 : ℤ) ∣ (-3 - 5 : ℤ) ∧ (8 : ℤ) ∣ (5 - 5 : ℤ)) ∧ (4 : ℤ) ∣ (8 : ℤ)) ∧ (4 : ℤ) ∣ (8 : ℤ)) ∧ (2 * ((-3) ^ 2 + 5 ^ 2 + 8 ^ 2 + 8 ^ 2) : ℤ) = (-3 + 5 + 8 + 8) ^ 2) ∧ (-3 + 5 + 8 + 8 : ℤ) > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ (-3 : ℤ)) ∧ p ∣ (5 : ℤ)) ∧ p ∣ (8 : ℤ)) ∧ p ∣ (8 : ℤ)))) ∧ (∃ n : ℤ, 0 < n ∧ ((-3 = n ∨ -3 = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, ((5 : ℤ) ≡ v * s ^ 2 [ZMOD n] ∧ (8 : ℤ) ≡ v * t ^ 2 [ZMOD n]) ∧ (8 : ℤ) ≡ v * (s + t) ^ 2 [ZMOD n]))))) := by
  -- 1. thm:first-circles
  have s1 : ((((((8 : ℤ) ∣ (-3 - 5 : ℤ) ∧ (8 : ℤ) ∣ (5 - 5 : ℤ)) ∧ (4 : ℤ) ∣ (8 : ℤ)) ∧ (4 : ℤ) ∣ (8 : ℤ)) ∧ (2 * ((-3) ^ 2 + 5 ^ 2 + 8 ^ 2 + 8 ^ 2) : ℤ) = (-3 + 5 + 8 + 8) ^ 2) ∧ (-3 + 5 + 8 + 8 : ℤ) > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ (-3 : ℤ)) ∧ p ∣ (5 : ℤ)) ∧ p ∣ (8 : ℤ)) ∧ p ∣ (8 : ℤ))) := by exact Parley.Proofs.Annals.TouchingCircles.FirstCircles.first_circles
  -- 2. thm:symbol-of-two-at-three n := 3, j := 0
  have s2 : jacobiSym (2 : ℤ) (3 : ℤ).toNat = -1 := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.SymbolOfTwoAtThree.symbol_of_two_at_three (n := (3 : ℤ)) (by norm_num) (j := (0 : ℤ)) (by norm_num) (by norm_num))
  -- 3. arithmetic
  have s3 : (5 : ℤ) ≡ (2 * 1 ^ 2 : ℤ) [ZMOD (3 : ℤ)] := by norm_num
  -- 4. arithmetic
  have s4 : (8 : ℤ) ≡ (2 * 1 ^ 2 : ℤ) [ZMOD (3 : ℤ)] := by norm_num
  -- 5. arithmetic
  have s5 : (8 : ℤ) ≡ (2 * (1 + 1) ^ 2 : ℤ) [ZMOD (3 : ℤ)] := by norm_num
  -- 6. lem:marked-by-squares v := 2, s := 1, t := 1, from 2, 3, 4, 5
  have s6 : ∃ v : ℤ, jacobiSym v (3 : ℤ).toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, ((5 : ℤ) ≡ v * s ^ 2 [ZMOD (3 : ℤ)] ∧ (8 : ℤ) ≡ v * t ^ 2 [ZMOD (3 : ℤ)]) ∧ (8 : ℤ) ≡ v * (s + t) ^ 2 [ZMOD (3 : ℤ)]) := by exact (Parley.Proofs.Annals.MarkedCircles.MarkedBySquares.marked_by_squares (n := (3 : ℤ)) (by norm_num) (b := (5 : ℤ)) (c := (8 : ℤ)) (d := (8 : ℤ)) (v := (2 : ℤ)) s2 (s := (1 : ℤ)) (t := (1 : ℤ)) s3 s4 s5)
  -- 7. mun:or-right
  have s7 : (-3 : ℤ) = 3 ∨ (-3 : ℤ) = -3 := by exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := (-3 : ℤ) = 3) (Q := (-3 : ℤ) = -3) (by norm_num))
  -- 8. exhibit, from 6, 7
  have s8 : ∃ n : ℤ, 0 < n ∧ ((-3 = n ∨ -3 = -n) ∧ (∃ v : ℤ, jacobiSym v n.toNat = -1 ∧ (∃ s : ℤ, ∃ t : ℤ, ((5 : ℤ) ≡ v * s ^ 2 [ZMOD n] ∧ (8 : ℤ) ≡ v * t ^ 2 [ZMOD n]) ∧ (8 : ℤ) ≡ v * (s + t) ^ 2 [ZMOD n]))) := ⟨(3 : ℤ), by norm_num, ⟨s7, s6⟩⟩
  -- 9. D3, from 1, 8
  exact ⟨s1, s8⟩

end Parley.Proofs.Annals.CirclePacking.FirstCirclesBarred
