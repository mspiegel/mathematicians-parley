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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Limits.LimitBoundedNear

/-! Written from tests/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Limits.AFunctionBoundedNearItsLimit

theorem a_function_bounded_near_its_limit (u : ℝ → ℝ) (c : ℝ) (K : ℝ) (hH4 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (u x - K) < ε))) :
    (∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (u x) < abs K + 1)) := by
  -- 1. thm:limit-bounded-near D := ℝ, f := u, a := c, L := K, from H4
  have r147_1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  have hI : ∃ δ : ℝ, δ > 0 ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (u x) < abs K + 1) := by (have hyp := ((Parley.Stdlib.Limits.LimitBoundedNear.limit_bounded_near (D := (Set.univ : Set ℝ)) r147_1 (f := u) (Set.mapsTo_univ _ _) (a := c) (L := K) hH4)); simp only [Set.mem_univ, true_implies] at hyp; exact hyp)
  exact hI

end Parley.Tests.Stdlib.Limits.AFunctionBoundedNearItsLimit
