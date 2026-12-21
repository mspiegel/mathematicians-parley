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
public import Parley.Stdlib.Derivatives.CauchyMeanValue

/-! Written from tests/stdlib/derivative-theorems.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.DerivativeTheorems.ACurveHasATangentParallelToItsChord

theorem a_curve_has_a_tangent_parallel_to_its_chord (A : Set ℝ) (hH1 : A ⊆ (Set.univ : Set ℝ)) (p : ℝ) (q : ℝ) (hH4 : p < q) (hH5 : (Set.Icc p q : Set ℝ) ⊆ A) (u : ℝ → ℝ) (hH6 : Set.MapsTo u A (Set.univ : Set ℝ)) (v : ℝ → ℝ) (hH7 : Set.MapsTo v A (Set.univ : Set ℝ)) (hH8 : (Set.Icc p q : Set ℝ) ⊆ A ∧ (∀ c ∈ (Set.Icc p q : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc p q : Set ℝ), abs (x - c) < δ → abs (u x - u c) < ε)))) (hH9 : (Set.Icc p q : Set ℝ) ⊆ A ∧ (∀ c ∈ (Set.Icc p q : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc p q : Set ℝ), abs (x - c) < δ → abs (v x - v c) < ε)))) (hH10 : ∀ c ∈ (Set.Ioo p q : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ A) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((u x - u c) / (x - c) - L) < ε))) (hH11 : ∀ c ∈ (Set.Ioo p q : Set ℝ), ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ A) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((v x - v c) / (x - c) - L) < ε))) :
    (∃ t ∈ (Set.Ioo p q : Set ℝ), (u q - u p) * (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ A) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((v x - v c) / (x - c) - L) < ε)))) t = (v q - v p) * (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ A) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((u x - u c) / (x - c) - L) < ε)))) t) := by
  -- 1. thm:cauchy-mean-value D := A, a := p, b := q, f := u, g := v, from H1, H4, H5, H6, H7, H8, H9, H10, H11
  exact (Parley.Stdlib.Derivatives.CauchyMeanValue.cauchy_mean_value (D := A) hH1 (a := p) (b := q) hH4 hH5 (f := u) (Set.mapsTo_univ _ _) (g := v) (Set.mapsTo_univ _ _) hH8 hH9 hH10 hH11)

end Parley.Tests.Stdlib.DerivativeTheorems.ACurveHasATangentParallelToItsChord
