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
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Annals.MarkedCircles.FiveMore
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.SymbolOfMinusOne

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.MinusOneOverFiveMore

lemma minus_one_over_five_more (n : ℤ) (hH1 : 0 < n) (hH2 : (8 : ℤ) ∣ n - 5) :
    jacobiSym (-1 : ℤ) n.toNat = 1 := by
  -- 1. obtain j: lem:five-more, from H2
  obtain ⟨j, s1a, s1b⟩ := (Parley.Proofs.Annals.MarkedCircles.FiveMore.five_more (n := n) hH1 hH2)
  -- 2. algebra, from 1
  have s2 : n = 2 * (2 * (2 * j + 1)) + 1 := by linear_combination s1b
  -- 3. calculation
  calc jacobiSym (-1 : ℤ) n.toNat = (-1) ^ (2 * (2 * j + 1)).toNat := by exact (Parley.Proofs.Wiedijk.QuadraticReciprocity.SymbolOfMinusOne.symbol_of_minus_one (m := n) hH1 (h := 2 * (2 * j + 1)) (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num) (s1a)) (by norm_num))) s2)
    _ = 1 := by (have hyp := (Parley.Items.Stdlib.Numbers.mun_minus_one_even_power (n := 2 * j + 1)); simp only [parley_zpow_toNat (n := 2 * (2 * j + 1)) (h := mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num) (s1a)) (by norm_num)))] at hyp ⊢; exact_mod_cast hyp)

end Parley.Proofs.Annals.MarkedCircles.MinusOneOverFiveMore
