module

public import Reasoning
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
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
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.DerivativeLinear
public import Parley.Stdlib.Derivatives.DerivativeValue
public import Parley.Stdlib.Derivatives.InsideIntervalNeighbourhood
public import Parley.Stdlib.Derivatives.OpenWithinClosed

/-! Written from tests/stdlib/derivatives.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Derivatives.TheSlopeOfALine

theorem the_slope_of_a_line (g : ℝ → ℝ) (hH1 : Set.MapsTo g (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) (Set.univ : Set ℝ)) (hH2 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), g x = 2 * x) :
    (∀ x ∈ (Set.Ioo (0 : ℝ) (1 : ℝ) : Set ℝ), (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) x = 2) := by
  -- 1. proof
  intro x hK1
  -- 1.1. obtain r: mun:inside-interval-neighbourhood a := 0, b := 1, c := x, from K1
  obtain ⟨r, ⟨s1_1a, s1_1b⟩⟩ := (Parley.Stdlib.Derivatives.InsideIntervalNeighbourhood.inside_interval_neighbourhood (a := (0 : ℝ)) (b := (1 : ℝ)) (c := x) hK1)
  -- 1.2. mun:open-within-closed a := 0, b := 1
  have s1_2 : (Set.Ioo (0 : ℝ) (1 : ℝ) : Set ℝ) ⊆ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := by exact (Parley.Stdlib.Derivatives.OpenWithinClosed.open_within_closed (a := (0 : ℝ)) (b := (1 : ℝ)))
  -- 1.3. mun:subset-transitive Y := (0, 1), from 1.1, 1.2
  have s1_3 : (Set.Ioo (x - r) (x + r) : Set ℝ) ⊆ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_transitive (X := (Set.Ioo (x - r) (x + r) : Set ℝ)) (Y := (Set.Ioo (0 : ℝ) (1 : ℝ) : Set ℝ)) (Z := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) s1_1b s1_2)
  -- 1.4. mun:interval-real a := 0, b := 1
  have s1_4 : (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := (0 : ℝ)) (b := (1 : ℝ)))
  -- 1.5. thm:derivative-linear D := [0, 1], h := g, m := 2, b := 0, c := x, from H2, 1.1, 1.3, 1.4
  have s1_5 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((g a - g x) / (a - x) - 2) < ε)) := by exact (Parley.Stdlib.Derivatives.DerivativeLinear.derivative_linear (D := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) s1_4 (h := g) (Set.mapsTo_univ _ _) (m := (2 : ℝ)) (b := (0 : ℝ)) (c := x) (r := r) s1_1a s1_3 (by simpa only [add_zero] using hH2))
  -- 1.6. thm:derivative-value D := [0, 1], f := g, c := x, L := 2, from 1.4, 1.5
  exact (Parley.Stdlib.Derivatives.DerivativeValue.derivative_value (D := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) s1_4 (f := g) (Set.mapsTo_univ _ _) (c := x) (L := (2 : ℝ)) s1_5).2

end Parley.Tests.Stdlib.Derivatives.TheSlopeOfALine
