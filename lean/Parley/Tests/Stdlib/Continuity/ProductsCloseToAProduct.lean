module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Stdlib.Continuity.ProductClose

/-! Written from tests/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Continuity.ProductsCloseToAProduct

theorem products_close_to_a_product (p : ℝ) (q : ℝ) :
    (∃ η : ℝ, η > 0 ∧ (∀ s : ℝ, ∀ t : ℝ, abs (s - p) < η ∧ abs (t - q) < η → abs (s * t - p * q) < 1)) := by
  -- 1. thm:product-close a := p, b := q, ε := 1
  exact (Parley.Stdlib.Continuity.ProductClose.product_close (a := p) (b := q) (ε := (1 : ℝ)) (by norm_num))

end Parley.Tests.Stdlib.Continuity.ProductsCloseToAProduct
