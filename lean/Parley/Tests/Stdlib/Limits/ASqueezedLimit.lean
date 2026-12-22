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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Limits.LimitSqueeze

/-! Written from tests/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Limits.ASqueezedLimit

theorem a_squeezed_limit (u : ℝ → ℝ) (v : ℝ → ℝ) (w : ℝ → ℝ) (c : ℝ) (K : ℝ) (hH6 : ∀ t : ℝ, 0 < abs (t - c) ∧ abs (t - c) < 1 → v t ≤ u t ∧ u t ≤ w t) (hH7 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (v x - K) < ε))) (hH8 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (w x - K) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (u x - K) < ε))) := by
  -- 1. thm:limit-squeeze D := ℝ, f := u, g := v, h := w, a := c, L := K, r := 1, from H6, H7, H8
  have r218_1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  exact (Parley.Stdlib.Limits.LimitSqueeze.limit_squeeze (D := (Set.univ : Set ℝ)) r218_1 (f := u) (Set.mapsTo_univ _ _) (g := v) (Set.mapsTo_univ _ _) (h := w) (Set.mapsTo_univ _ _) (a := c) (L := K) (r := (1 : ℝ)) (by norm_num) (by simpa only [Set.mem_univ, forall_const] using hH6) hH7 hH8)

end Parley.Tests.Stdlib.Limits.ASqueezedLimit
