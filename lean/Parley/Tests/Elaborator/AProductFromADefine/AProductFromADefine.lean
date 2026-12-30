module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Sums

/-! Written from tests/elaborator/a-product-from-a-define.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AProductFromADefine.AProductFromADefine

theorem a_product_from_a_define (n : ℤ) (hH1 : 0 < n) (p : ℤ) (hH2 : 0 < p) (S : ℤ) :
    (∏ i ∈ Finset.Icc (1 : ℤ) n, ((0 - i) ^ p.toNat : ℤ)) + p * S - (∏ i ∈ Finset.Icc (1 : ℤ) n, ((0 - i) ^ p.toNat : ℤ)) = p * S := by
  set! h : ℝ → ℝ := fun x : ℝ => ∏ i ∈ Finset.Icc (1 : ℤ) n, ((x + 0 - (i : ℝ)) ^ p.toNat : ℝ) with hD1
  set! A : ℝ := h 0 + (p : ℝ) * (S : ℝ) with hD2
  -- 1. algebra, from D1, D2
  have s1 : A - (∏ i ∈ Finset.Icc (1 : ℤ) n, ((0 - (i : ℝ)) ^ p.toNat : ℝ)) = (p : ℝ) * (S : ℝ) := by
    simp only [hD1, hD2] at ⊢
    push_cast at ⊢
    simp only [zero_add]
    ring1
  -- 2. restate D1, D2, 1
  (have hyp := s1; simp only [hD2, hD1] at hyp ⊢; push_cast at hyp ⊢; simp only [zero_add] at hyp ⊢; exact_mod_cast hyp)

end Parley.Tests.Elaborator.AProductFromADefine.AProductFromADefine
