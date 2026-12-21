module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.DerivativeLinear

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.DerivativeConstant

theorem derivative_constant (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (h : ℝ → ℝ) (hH2 : Set.MapsTo h D (Set.univ : Set ℝ)) (C : ℝ) (c : ℝ) (r : ℝ) (hH6 : r > 0) (hH7 : (Set.Ioo (c - r) (c + r) : Set ℝ) ⊆ D) (hH8 : ∀ x ∈ D, h x = C) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - 0) < ε))) := by
  -- 1. proof
  have s1 : ∀ x ∈ D, h x = 0 * x + C := by
    intro x hK1
    -- 1.1. mun:in-subset, from H1, K1
    -- 1.2. algebra, from H8, 1.1
    linear_combination (hH8 x hK1)
  -- 2. thm:derivative-linear m := 0, b := C, from H1, H2, H6, H7, 1
  exact (Parley.Stdlib.Derivatives.DerivativeLinear.derivative_linear (D := D) hH1 (h := h) (Set.mapsTo_univ _ _) (m := (0 : ℝ)) (b := C) (c := c) (r := r) hH6 hH7 s1)

end Parley.Stdlib.Derivatives.DerivativeConstant
