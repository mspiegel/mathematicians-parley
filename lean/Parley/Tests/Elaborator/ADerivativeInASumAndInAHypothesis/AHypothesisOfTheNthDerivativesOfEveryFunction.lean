module

public import Reasoning
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Basic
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
public import Parley.Items.Stdlib.Derivatives
public import Parley.Items.Stdlib.Sets
public import Parley.Stdlib.Derivatives.DerivativeFunction

/-! Written from tests/elaborator/a-derivative-in-a-sum-and-in-a-hypothesis.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADerivativeInASumAndInAHypothesis.AHypothesisOfTheNthDerivativesOfEveryFunction

theorem a_hypothesis_of_the_nth_derivatives_of_every_function (c : ℝ) (n : ℤ) (hH2 : 0 ≤ n) (hH3 : ∀ D ∈ 𝒫 (Set.univ : Set ℝ), ∀ g : ℝ → ℝ, Set.MapsTo g D (Set.univ : Set ℝ) → c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative g D n).2 → (Parley.Items.Stdlib.Derivatives.nthDerivative g D n).1 c = 0) :
    (∀ D ∈ 𝒫 (Set.univ : Set ℝ), ∀ g : ℝ → ℝ, Set.MapsTo g D (Set.univ : Set ℝ) → c ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))} n).2 → (Parley.Items.Stdlib.Derivatives.nthDerivative (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε))} n).1 c = 0) := by
  -- 1. proof
  intro D hK1
  intro g hK2
  intro hA1
  -- 1.1. mun:set-builder-subset
  have s1_1 : {t : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((g x - g t) / (x - t) - L) < ε))} ⊆ (Set.univ : Set ℝ) := by simpa only [Set.sep_univ, Set.mem_ofPred_eq, gt_iff_lt] using (Parley.Items.Stdlib.Sets.mun_set_builder_subset (P := (fun t : ℝ => ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((g x - g t) / (x - t) - L) < ε)))) (X := (Set.univ : Set ℝ)))
  -- 1.2. mun:derivative-function, from K1, K2
  have s1_2 : Set.MapsTo (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) {t : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((g x - g t) / (x - t) - L) < ε))} (Set.univ : Set ℝ) := by exact (Parley.Stdlib.Derivatives.DerivativeFunction.derivative_function (D := D) hK1 (f := g) (Set.mapsTo_univ _ _))
  -- 1.3. instantiate D := {t ∈ ℝ : g is differentiable at t}, g := g′ in H3, from A1, 1.1, 1.2
  exact (hH3 {t : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (t - δ) (t + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - t) ∧ abs (x - t) < δ → abs ((g x - g t) / (x - t) - L) < ε))} s1_1 (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((g x - g c) / (x - c) - L) < ε)))) (Set.mapsTo_univ _ _) hA1)

end Parley.Tests.Elaborator.ADerivativeInASumAndInAHypothesis.AHypothesisOfTheNthDerivativesOfEveryFunction
