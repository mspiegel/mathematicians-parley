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
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Stdlib.Derivatives.ContinuousRestricted

/-! Written from tests/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Derivatives.AFunctionContinuousOnItsRestriction

theorem a_function_continuous_on_its_restriction (E : Set ℝ) (hH1 : E ⊆ (Set.univ : Set ℝ)) (T : Set ℝ) (hH2 : T ⊆ E) (h : ℝ → ℝ) (hH3 : Set.MapsTo h E (Set.univ : Set ℝ)) (hH4 : T ⊆ E ∧ (∀ c ∈ T, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ T, abs (x - c) < δ → abs (h x - h c) < ε)))) (k : ℝ → ℝ) (hH5 : Set.MapsTo k T (Set.univ : Set ℝ)) (hH6 : ∀ y ∈ T, k y = h y) :
    (T ⊆ T ∧ (∀ c ∈ T, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ T, abs (x - c) < δ → abs (k x - k c) < ε)))) := by
  -- 1. mun:continuous-restricted D := E, E := T, f := h, g := k, from H1, H2, H4, H6
  exact (Parley.Stdlib.Derivatives.ContinuousRestricted.continuous_restricted (D := E) hH1 (E := T) hH2 (f := h) (Set.mapsTo_univ _ _) (g := k) (Set.mapsTo_univ _ _) hH6 hH4)

end Parley.Tests.Stdlib.Derivatives.AFunctionContinuousOnItsRestriction
