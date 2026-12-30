module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder

/-! Written from tests/elaborator/a-phrase-of-a-function-defined-in-the-statement.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.APhraseOfAFunctionDefinedInTheStatement.ContinuityOfADefinedFunctionOnADefinedSet

theorem continuity_of_a_defined_function_on_a_defined_set (q : ℝ → ℝ) (hD2 : ∀ x : ℝ, x ∈ {x : ℝ | x > 0} → q x = x) (hH1 : {x : ℝ | x > 0} ⊆ {x : ℝ | x > 0} ∧ (∀ c ∈ {x : ℝ | x > 0}, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ a ∈ {x : ℝ | x > 0}, abs (a - c) < δ → abs (q a - q c) < ε)))) :
    ({x : ℝ | x > 0} ⊆ {x : ℝ | x > 0} ∧ (∀ c ∈ {x : ℝ | x > 0}, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ a ∈ {x : ℝ | x > 0}, abs (a - c) < δ → abs (q a - q c) < ε)))) := by
  set! D : Set ℝ := {x : ℝ | x > 0} with hD1
  change D ⊆ {x : ℝ | x > 0} ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (q x - q c) < ε))) at hH1
  change ∀ x : ℝ, x ∈ D → q x = x at hD2
  change (D ⊆ D ∧ (∀ c ∈ D, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (q x - q c) < ε))))
  -- 1. restate H1
  exact hH1

end Parley.Tests.Elaborator.APhraseOfAFunctionDefinedInTheStatement.ContinuityOfADefinedFunctionOnADefinedSet
