module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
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
public import Parley.Stdlib.Limits.LimitLocal

/-! Written from tests/stdlib/limits.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Limits.ALimitOfAnAgreeingFunction

theorem a_limit_of_an_agreeing_function (u : ℝ → ℝ) (v : ℝ → ℝ) (c : ℝ) (K : ℝ) (hH5 : (Set.Ioo (c - 1) (c + 1) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ) ∩ (Set.univ : Set ℝ)) (hH6 : ∀ t ∈ (Set.Ioo (c - 1) (c + 1) : Set ℝ) \ ({c} : Set ℝ), u t = v t) (hH7 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (u x - K) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (v x - K) < ε))) := by
  -- 1. thm:limit-local D := ℝ, E := ℝ, f := u, g := v, a := c, L := K, r := 1, from H5, H6, H7
  have r200_1 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  exact (Parley.Stdlib.Limits.LimitLocal.limit_local (D := (Set.univ : Set ℝ)) r200_1 (E := (Set.univ : Set ℝ)) r200_1 (f := u) (Set.mapsTo_univ _ _) (g := v) (Set.mapsTo_univ _ _) (a := c) (L := K) (r := (1 : ℝ)) (by norm_num) hH5 hH6 hH7)

end Parley.Tests.Stdlib.Limits.ALimitOfAnAgreeingFunction
