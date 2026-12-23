module

public import Functions
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Derivatives

/-! Written from tests/elaborator/an-equal-function-put-in-a-phrase.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnEqualFunctionPutInAPhrase.AnEqualFunctionNamedAsThePhraseBinds

theorem an_equal_function_named_as_the_phrase_binds (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (x : ℝ → ℝ) (hH3 : Set.MapsTo x D (Set.univ : Set ℝ)) (c : ℝ) (hH5 : LeanBridges.Functions.SameFunction f x D D) (hH6 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs ((f x - f c) / (x - c) - 2) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ D) ∧ (∀ a : ℝ, 0 < abs (a - c) ∧ abs (a - c) < δ → abs ((x a - x c) / (a - c) - 2) < ε))) := by
  -- 1. substitute f = x (H5) into H6
  simpa only [↓Parley.Items.Stdlib.Derivatives.def_has_derivative_congr_f (h' := hH5)] using hH6

end Parley.Tests.Elaborator.AnEqualFunctionPutInAPhrase.AnEqualFunctionNamedAsThePhraseBinds
