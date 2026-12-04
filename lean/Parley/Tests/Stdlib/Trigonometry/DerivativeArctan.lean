module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Trigonometry

/-! Written from tests/stdlib/trigonometry.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Trigonometry.DerivativeArctan

theorem derivative_arctan (E : Set ℝ) (hH1 : E ⊆ (Set.univ : Set ℝ)) (V : Set ℝ) (hH2 : V ⊆ E) (hH3 : IsOpen V) (h : ℝ → ℝ) (hH4 : Set.MapsTo h E (Set.univ : Set ℝ)) (hH5 : ∀ y ∈ E, h y = Real.arctan y) :
    (∀ x ∈ V, E ∈ nhds x ∧ DifferentiableAt ℝ h x) ∧ (∀ y ∈ V, (deriv h) y = 1 / (1 + y ^ 2)) := by
  -- 1. proof
  have s1 : ∀ y ∈ V, 1 + y ^ 2 > 0 := by
    intro y hK1
    -- 1.1. mun:in-subset X := V, Y := E, u := y, from H2, K1
    have s1_1 : y ∈ E := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := V) (Y := E) (u := y) hH2 hK1)
    -- 1.2. mun:in-subset X := E, Y := ℝ, u := y, from H1, 1.1
    -- 1.3. mun:square-nonneg, from 1.2
    have s1_3 : y ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := y))
    -- 1.4. inequalities, from 1.2, 1.3
    linarith only [s1_3]
  -- 2. thm:trigonometry-derivative-arctan D := E, U := V, g := h, from H1, H2, H3, H5
  have r177_1 : ∀ y ∈ V, 1 + y ^ 2 > 0 := by exact s1
  have s2a : ∀ x ∈ V, E ∈ nhds x ∧ DifferentiableAt ℝ h x := by exact (Parley.Items.Stdlib.Trigonometry.thm_derivative_arctan_1 (g := h) (D := E) (U := V) hH1 hH2 hH3 hH5)
  have s2b : ∀ y ∈ V, (deriv h) y = 1 / (1 + y ^ 2) := by exact (Parley.Items.Stdlib.Trigonometry.thm_derivative_arctan_2 (g := h) (D := E) (U := V) hH1 hH2 hH3 hH5)
  exact ⟨s2a, s2b⟩

end Parley.Tests.Stdlib.Trigonometry.DerivativeArctan
