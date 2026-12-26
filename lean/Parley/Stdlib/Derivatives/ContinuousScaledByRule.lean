module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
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
public import Parley.Stdlib.Derivatives.ContinuousCombination

/-! Written from corpus/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Derivatives.ContinuousScaledByRule

theorem continuous_scaled_by_rule (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (h : ℝ → ℝ) (hH3 : Set.MapsTo h D (Set.univ : Set ℝ)) (k : ℝ) (hH5 : ∀ x ∈ D, h x = k * f x) (hH6 : D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x - f c) < ε)))) :
    (D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (h x - h c) < ε)))) := by
  -- 1. proof
  have s1 : ∀ x ∈ D, h x = k * f x - 0 * f x := by
    intro x hK1
    -- 1.1. calculation
    calc h x = k * f x := by exact (hH5 x hK1)
      _ = k * f x - 0 * f x := by ring1
  -- 2. mun:subset-self
  have s2 : D ⊆ D := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := D))
  -- 3. mun:continuous-combination E := D, g := f, p := k, q := 0, from H1, H6, 1, 2
  exact (Parley.Stdlib.Derivatives.ContinuousCombination.continuous_combination (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (g := f) (Set.mapsTo_univ _ _) (h := h) (Set.mapsTo_univ _ _) (p := k) (q := (0 : ℝ)) s1 (E := D) s2 hH6 hH6)

end Parley.Stdlib.Derivatives.ContinuousScaledByRule
