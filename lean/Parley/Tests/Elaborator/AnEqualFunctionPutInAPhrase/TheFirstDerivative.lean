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
public import Parley.Items.Stdlib.Derivatives

/-! Written from tests/elaborator/an-equal-function-put-in-a-phrase.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnEqualFunctionPutInAPhrase.TheFirstDerivative

theorem the_first_derivative (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) :
    LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 + 1 : ℤ)).1 (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε)))) (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 + 1 : ℤ)).2 {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - L) < ε))} := by
  -- 1. def:nth-derivative
  have s1 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 f (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).2 D := by exact ⟨congrArg Prod.snd (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 f D), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 f D)) t⟩
  -- 2. def:nth-derivative
  have s2 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 + 1 : ℤ)).1 (fun c : ℝ => LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 c) / (x - c) - L) < ε)))) (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 + 1 : ℤ)).2 {c : ℝ | ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).2) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (((Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 x - (Parley.Items.Stdlib.Derivatives.nthDerivative f D (0 : ℤ)).1 c) / (x - c) - L) < ε))} := by exact ⟨congrArg Prod.snd (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_2 f D (0 : ℤ) (by norm_num)), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_2 f D (0 : ℤ) (by norm_num))) t⟩
  -- 3. substitute f⁽⁰⁾ = f (line 1) into line 2
  simpa only [↓Parley.Items.Stdlib.Derivatives.def_differentiable_at_congr_f (h' := s1), ↓Parley.Items.Stdlib.Derivatives.def_has_derivative_congr_f (h' := s1)] using s2

end Parley.Tests.Elaborator.AnEqualFunctionPutInAPhrase.TheFirstDerivative
