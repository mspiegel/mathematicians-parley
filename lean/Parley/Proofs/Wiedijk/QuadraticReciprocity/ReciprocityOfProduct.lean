module

public import PowerTactics
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.ReciprocityOfProduct

lemma reciprocity_of_product (A : ℤ) (hH1 : 0 < A) (B : ℤ) (hH2 : 0 < B) (N : ℤ) (hH3 : 0 < N) (a : ℤ) (hH4 : 0 ≤ a) (b : ℤ) (hH5 : 0 ≤ b) (k : ℤ) (hH6 : 0 ≤ k) (hH7 : jacobiSym A N.toNat * jacobiSym N A.toNat = (-1) ^ (a * k).toNat) (hH8 : jacobiSym B N.toNat * jacobiSym N B.toNat = (-1) ^ (b * k).toNat) :
    jacobiSym (A * B) N.toNat * jacobiSym N (A * B).toNat = (-1) ^ ((2 * a * b + a + b) * k).toNat := by
  -- 1. mun:legendre-symbol-integer
  -- 2. mun:legendre-symbol-integer
  -- 3. mun:legendre-symbol-integer
  -- 4. mun:legendre-symbol-integer
  -- 5. thm:symbol-product
  have s5 : jacobiSym (A * B) N.toNat = jacobiSym A N.toNat * jacobiSym B N.toNat := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_product (a := A) (b := B) (n := N) hH3)
  -- 6. thm:symbol-of-product
  have s6 : jacobiSym N (A * B).toNat = jacobiSym N A.toNat * jacobiSym N B.toNat := by exact (Parley.Items.Stdlib.Divisibility.thm_symbol_of_product (a := N) (m := A) hH1 (n := B) hH2)
  -- 7. mun:minus-one-even-power
  have s7 : ((-1) ^ (2 * (a * b * k)).toNat : ℤ) = 1 := by (have hyp := (Parley.Items.Stdlib.Numbers.mun_minus_one_even_power (n := a * b * k)); simp only [parley_zpow_toNat (n := 2 * (a * b * k)) (h := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (hH4) (hH5)) (hH6)))] at hyp ⊢; exact_mod_cast hyp)
  -- 8. mun:exponent-sum
  have s8 : ((-1) ^ (a * k + b * k).toNat : ℤ) = (-1) ^ (a * k).toNat * (-1) ^ (b * k).toNat := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_sum (a := (-1 : ℤ)) (m := a * k) (mul_nonneg (hH4) (hH6)) (n := b * k) (mul_nonneg (hH5) (hH6)))
  -- 9. algebra
  have s9 : 2 * (a * b * k) + (a * k + b * k) = (2 * a * b + a + b) * k := by ring1
  -- 10. calculation
  calc jacobiSym (A * B) N.toNat * jacobiSym N (A * B).toNat = jacobiSym A N.toNat * jacobiSym B N.toNat * jacobiSym N (A * B).toNat := congrArg (fun t : ℤ => t * jacobiSym N (A * B).toNat) s5
    _ = jacobiSym A N.toNat * jacobiSym B N.toNat * (jacobiSym N A.toNat * jacobiSym N B.toNat) := congrArg (fun t : ℤ => jacobiSym A N.toNat * jacobiSym B N.toNat * t) s6
    _ = jacobiSym A N.toNat * jacobiSym N A.toNat * (jacobiSym B N.toNat * jacobiSym N B.toNat) := by ring1
    _ = (-1) ^ (a * k).toNat * (jacobiSym B N.toNat * jacobiSym N B.toNat) := congrArg (fun t : ℤ => t * (jacobiSym B N.toNat * jacobiSym N B.toNat)) hH7
    _ = (-1) ^ (a * k).toNat * (-1) ^ (b * k).toNat := congrArg (fun t : ℤ => (-1) ^ (a * k).toNat * t) hH8
    _ = 1 * ((-1) ^ (a * k).toNat * (-1) ^ (b * k).toNat) := by
        refine (show (-1) ^ (a * k).toNat * (-1) ^ (b * k).toNat = 1 * ((-1) ^ (a * k).toNat * (-1) ^ (b * k).toNat) ↔ ((-1) ^ (a * k).toNat * (-1) ^ (b * k).toNat : ℤ) = (-1) ^ (a * k).toNat * (-1) ^ (b * k).toNat by simp only [one_mul]).mpr ?_
        ring1
    _ = 1 * (-1) ^ (a * k + b * k).toNat := congrArg (fun t : ℤ => 1 * t) s8.symm
    _ = (-1) ^ (2 * (a * b * k)).toNat * (-1) ^ (a * k + b * k).toNat := congrArg (fun t : ℤ => t * (-1) ^ (a * k + b * k).toNat) s7.symm
    _ = (-1) ^ (2 * (a * b * k) + (a * k + b * k)).toNat := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_sum (a := (-1 : ℤ)) (m := 2 * (a * b * k)) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (hH4) (hH5)) (hH6))) (n := a * k + b * k) (add_nonneg (mul_nonneg (hH4) (hH6)) (mul_nonneg (hH5) (hH6)))).symm
    _ = (-1) ^ ((2 * a * b + a + b) * k).toNat := by (have hyp := congrArg (fun t : ℤ => (((-1) ^ t.toNat) : ℤ)) s9; push_cast at hyp ⊢; exact_mod_cast hyp)

end Parley.Proofs.Wiedijk.QuadraticReciprocity.ReciprocityOfProduct
