module

public import Reasoning
public import Batteries.Util.ExtendedBinder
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
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Stdlib.Derivatives.DerivativeLinear
public import Parley.Stdlib.Derivatives.DerivativeValue

/-! Written from tests/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Derivatives.TheDerivativeOfALineAtAPoint

theorem the_derivative_of_a_line_at_a_point (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (h : ℝ → ℝ) (hH2 : Set.MapsTo h D (Set.univ : Set ℝ)) (c : ℝ) (hH4 : (Set.Ioo (c - 1) (c + 1) : Set ℝ) ⊆ D) (hH5 : ∀ x ∈ D, h x = 3 * x + 1) :
    c ∈ {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - L) < ε))} ∧ (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - L) < ε)))) c = 3 := by
  -- 1. thm:derivative-linear m := 3, b := 1, r := 1, from H1, H2, H4, H5
  have s1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - 3) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeLinear.derivative_linear (D := D) hH1 (h := h) (Set.mapsTo_univ _ _) (m := (3 : ℝ)) (b := (1 : ℝ)) (c := c) (r := (1 : ℝ)) (by norm_num) hH4 hH5)
  -- 2. thm:derivative-value f := h, L := 3, from H1, H2, 1
  have s2a : c ∈ {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - L) < ε))} := by exact (Parley.Stdlib.Derivatives.DerivativeValue.derivative_value (D := D) hH1 (f := h) (Set.mapsTo_univ _ _) (c := c) (L := (3 : ℝ)) s1).1
  have s2b : (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((h x - h c) / (x - c) - L) < ε)))) c = 3 := by exact (Parley.Stdlib.Derivatives.DerivativeValue.derivative_value (D := D) hH1 (f := h) (Set.mapsTo_univ _ _) (c := c) (L := (3 : ℝ)) s1).2
  exact ⟨s2a, s2b⟩

end Parley.Tests.Stdlib.Derivatives.TheDerivativeOfALineAtAPoint
