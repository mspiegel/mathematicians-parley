module

public import Functions
public import Reasoning
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Parley.Stdlib.Derivatives.NextDerivative

/-! Written from tests/elaborator/a-derivative-put-at-a-letter-its-define-binds.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADerivativePutAtALetterItsDefineBinds.ADerivativePutInTwoSentences

theorem a_derivative_put_in_two_sentences (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (k : ℤ) (hH3 : 0 ≤ k) (x : ℝ) (hH5 : x ∈ {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c) / (x - c) - L) < ε))} ∧ (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c) / (x - c) - L) < ε)))) x = 5) :
    (x ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).2 ∧ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).1 x = 5) := by
  -- 1. thm:next-derivative, from H1, H2
  have s1 : LeanBridges.Functions.SameFunction (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c) / (x - c) - L) < ε)))) (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).1 {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D k).1 c) / (x - c) - L) < ε))} (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).2 := by exact (Parley.Stdlib.Derivatives.NextDerivative.next_derivative (D := D) hH1 (f := f) (Set.mapsTo_univ _ _) (k := k) hH3)
  -- 2. substitute (f⁽ᵏ⁾)′ = f⁽ᵏ⁺¹⁾ (line 1) into H5
  have s2a : x ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).2 := (show x ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).2 ∧ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).1 x = 5 by simpa only [(s1).value (hH5.1), (s1).1] using hH5).1
  have s2b : (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).1 x = 5 := (show x ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).2 ∧ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (k + 1)).1 x = 5 by simpa only [(s1).value (hH5.1), (s1).1] using hH5).2
  exact ⟨s2a, s2b⟩

end Parley.Tests.Elaborator.ADerivativePutAtALetterItsDefineBinds.ADerivativePutInTwoSentences
