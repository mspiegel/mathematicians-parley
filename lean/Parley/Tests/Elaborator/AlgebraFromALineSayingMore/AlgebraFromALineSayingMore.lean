module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set

/-! Written from tests/elaborator/algebra-from-a-line-saying-more.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AlgebraFromALineSayingMore.AlgebraFromALineSayingMore

theorem algebra_from_a_line_saying_more (M : ℝ) (u : ℝ → ℝ) (k : ℝ) (hH4 : ∃ v : ℝ → ℝ, Set.MapsTo v (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ (v 0 = M ∧ (∀ ε : ℝ, ε > 0 → abs (v ε - 0) < ε))) :
    (∃ a : ℝ, M = a + u k) := by
  -- 1. obtain v from H4
  obtain ⟨v, _, ⟨s1a, s1b⟩⟩ := hH4
  set! w : ℝ → ℝ := fun x : ℝ => v x - 1 * u (x + k) with hD1
  -- 2. membership, from D1, H2, 1
  -- 3. algebra, from D1, 1
  have s3 : M = w 0 + u k := by
    simp only [hD1] at ⊢
    push_cast at ⊢
    simp only [zero_add, one_mul]
    linear_combination (-1) * s1a
  -- 4. exhibit, from 2, 3
  exact ⟨w 0, s3⟩

end Parley.Tests.Elaborator.AlgebraFromALineSayingMore.AlgebraFromALineSayingMore
