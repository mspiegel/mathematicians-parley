module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set

/-! Written from tests/elaborator/a-product-from-a-define.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AProductFromADefine.AProductBoundedByItsDefine

theorem a_product_bounded_by_its_define (n : ℤ) (hH1 : 0 < n) (ξ : ℝ) (c : ℝ) (hH4 : abs (∏ i ∈ Finset.Icc (1 : ℤ) n, (ξ - (i : ℝ) : ℝ)) ≤ c) :
    abs (∏ i ∈ Finset.Icc (1 : ℤ) n, (ξ + 0 - (i : ℝ) : ℝ)) ≤ c := by
  set! h : ℝ → ℝ := fun x : ℝ => ∏ i ∈ Finset.Icc (1 : ℤ) n, (x + 0 - (i : ℝ) : ℝ) with hD1
  -- 1. restate D1, H4
  have s1 : abs (h ξ) ≤ c := by (have hyp := hH4; simp only [hD1] at hyp ⊢; push_cast at hyp ⊢; simp only [add_zero] at hyp ⊢; exact hyp)
  -- 2. restate D1, 1
  exact s1

end Parley.Tests.Elaborator.AProductFromADefine.AProductBoundedByItsDefine
