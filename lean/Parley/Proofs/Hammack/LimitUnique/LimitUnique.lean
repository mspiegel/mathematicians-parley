module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Proofs.Hammack.LimitUnique.LimitOrder

/-! Written from proofs/hammack/limit-unique.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.LimitUnique.LimitUnique

theorem limit_unique (f : ℝ → ℝ) (c : ℝ) (L : ℝ) (M : ℝ) (hH5 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - L) < ε))) (hH6 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (f x - M) < ε))) :
    L = M := by
  -- 1. lem:limit-order, from H5, H6
  have s1 : M ≤ L := by exact (Parley.Proofs.Hammack.LimitUnique.LimitOrder.limit_order (f := f) (c := c) (L := L) (M := M) hH5 hH6)
  -- 2. lem:limit-order L := M, M := L, from H5, H6
  have s2 : L ≤ M := by exact (Parley.Proofs.Hammack.LimitUnique.LimitOrder.limit_order (f := f) (c := c) (L := M) (M := L) hH6 hH5)
  -- 3. antisymmetry, from 1, 2
  exact le_antisymm s2 s1

end Parley.Proofs.Hammack.LimitUnique.LimitUnique
