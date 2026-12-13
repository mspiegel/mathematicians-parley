module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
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
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Stdlib.Polynomials.ProductOfLinearFactors

/-! Written from tests/stdlib/polynomials.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Polynomials.ARealProductOfLinearFactors

theorem a_real_product_of_linear_factors (m : ℤ) (hH1 : 0 ≤ m) (p : ℤ → ℝ) (q : ℤ → ℝ) :
    (∃ c : ℤ → ℝ, Set.MapsTo c (Set.Icc (0 : ℤ) m : Set ℤ) (Set.univ : Set ℝ) ∧ (∀ t : ℝ, (∏ x ∈ Finset.Icc (1 : ℤ) m, (t * p x - q x : ℝ)) = (∑ k ∈ Finset.Icc (0 : ℤ) m, (c k * t ^ k.toNat : ℝ)))) := by
  -- 1. thm:product-of-linear-factors
  exact (Parley.Stdlib.Polynomials.ProductOfLinearFactors.product_of_linear_factors (m := m) hH1 (p := p) (q := q))

end Parley.Tests.Stdlib.Polynomials.ARealProductOfLinearFactors
