module

public import Reasoning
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
public import Parley.Stdlib.Derivatives.DerivativeLocalOn

/-! Written from tests/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Derivatives.EqualFunctionsHaveOneDerivative

theorem equal_functions_have_one_derivative (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (E : Set ℝ) (hH2 : E ⊆ (Set.univ : Set ℝ)) (V : Set ℝ) (hH3 : V ⊆ D) (hH4 : V ⊆ E) (hH5 : V ⊆ (Set.univ : Set ℝ) ∧ (∀ x ∈ V, ∃ δ : ℝ, δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ V)) (h : ℝ → ℝ) (hH6 : Set.MapsTo h D (Set.univ : Set ℝ)) (H : ℝ → ℝ) (hH7 : Set.MapsTo H E (Set.univ : Set ℝ)) (hH8 : ∀ y ∈ V, H y = h y) (hH9 : ∀ c ∈ V, ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - L) < ε))) :
    (∀ y ∈ V, (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ E) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((H x - H c) / (x - c) - L) < ε)))) y = (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - L) < ε)))) y) := by
  -- 1. thm:derivative-local-on U := V, f := h, F := H, from H1, H2, H3, H4, H5, H8, H9
  exact (Parley.Stdlib.Derivatives.DerivativeLocalOn.derivative_local_on (D := D) hH1 (E := E) hH2 (U := V) hH3 hH4 hH5 (f := h) (Set.mapsTo_univ _ _) (F := H) (Set.mapsTo_univ _ _) hH8 hH9).2

end Parley.Tests.Stdlib.Derivatives.EqualFunctionsHaveOneDerivative
