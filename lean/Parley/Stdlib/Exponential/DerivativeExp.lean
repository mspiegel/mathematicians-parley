module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Exponential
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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Exponential.DerivativeExpMultiple

/-! Written from corpus/stdlib/exponential.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Exponential.DerivativeExp

theorem derivative_exp (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (h : ℝ → ℝ) (hH2 : Set.MapsTo h D (Set.univ : Set ℝ)) (c : ℝ) (r : ℝ) (hH5 : r > 0) (hH6 : (Set.Ioo (c - r) (c + r) : Set ℝ) ⊆ D) (hH7 : ∀ x ∈ D, h x = Real.exp x) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - Real.exp c) < ε))) := by
  -- 1. proof
  have s1 : ∀ x ∈ D, h x = Real.exp (1 * x) := by
    intro x hK1
    -- 1.1. mun:in-subset, from H1, K1
    -- 1.2. calculation
    calc h x = Real.exp x := by exact (hH7 x hK1)
      _ = Real.exp (1 * x) := by
          refine (show Real.exp x = Real.exp (1 * x) ↔ Real.exp x = Real.exp x by simp only [one_mul]).mpr ?_
          ring1
  -- 2. thm:derivative-exp-multiple s := 1, from H1, H2, H5, H6, 1
  have s2 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - 1 * Real.exp (1 * c)) < ε)) := by exact (Parley.Stdlib.Exponential.DerivativeExpMultiple.derivative_exp_multiple (D := D) hH1 (h := h) (Set.mapsTo_univ _ _) (s := (1 : ℝ)) (c := c) (r := r) hH5 hH6 s1)
  -- 3. algebra
  have s3 : 1 * Real.exp (1 * c) = Real.exp c := by
    refine (show 1 * Real.exp (1 * c) = Real.exp c ↔ Real.exp c = Real.exp c by simp only [one_mul]).mpr ?_
    ring1
  -- 4. substitute 1·exp(1·c) = exp(c) (line 3) into line 2
  exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - t) < ε)))) s3 s2

end Parley.Stdlib.Exponential.DerivativeExp
