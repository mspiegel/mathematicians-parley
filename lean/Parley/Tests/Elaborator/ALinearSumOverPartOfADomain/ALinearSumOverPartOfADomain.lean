module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Complex.Basic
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
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sums

/-! Written from tests/elaborator/a-linear-sum-over-part-of-a-domain.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALinearSumOverPartOfADomain.ALinearSumOverPartOfADomain

theorem a_linear_sum_over_part_of_a_domain (n : ℤ) (hH1 : 0 < n) (P : ℂ) (w : ℤ → ℂ) :
    0 * P + (∑ k ∈ Finset.Icc (1 : ℤ) n, (w k * P : ℂ)) = (∑ k ∈ Finset.Icc (1 : ℤ) n, (w k * P : ℂ)) := by
  -- 1. proof
  -- what this block shows, Lean's types give
  -- 2. calculation
  ring1

end Parley.Tests.Elaborator.ALinearSumOverPartOfADomain.ALinearSumOverPartOfADomain
