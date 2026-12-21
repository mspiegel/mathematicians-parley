module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Limits.LimitConstant

/-! Written from tests/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Limits.ALimitOfAConstant

theorem a_limit_of_a_constant (u : ℝ → ℝ) (c : ℝ) (hH3 : ∀ t : ℝ, u t = 5) (hH4 : (Set.Ioo (c - 1) (c + 1) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ)) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (u x - 5) < ε))) := by
  -- 1. thm:limit-constant A := ℝ, f := u, a := c, C := 5, r := 1, from H3, H4
  have r175_1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  exact (Parley.Stdlib.Limits.LimitConstant.limit_constant (A := (Set.univ : Set ℝ)) r175_1 (f := u) (Set.mapsTo_univ _ _) (a := c) (C := (5 : ℝ)) (r := (1 : ℝ)) (by norm_num) hH4 (by simpa only [Set.mem_univ, forall_const] using hH3))

end Parley.Tests.Stdlib.Limits.ALimitOfAConstant
