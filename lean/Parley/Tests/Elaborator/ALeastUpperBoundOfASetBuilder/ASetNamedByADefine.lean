module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Calculus

/-! Written from tests/elaborator/a-least-upper-bound-of-a-set-builder.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALeastUpperBoundOfASetBuilder.ASetNamedByADefine

theorem a_set_named_by_a_define (g : ℝ → ℝ) (x : ℝ) (c : ℝ) (hH4 : (∀ s ∈ {y : ℝ | y + 1 = g x}, s ≤ c) ∧ (∀ u : ℝ, (∀ s ∈ {y : ℝ | y + 1 = g x}, s ≤ u) → c ≤ u)) :
    (∀ u : ℝ, (∀ s ∈ {y : ℝ | y + 1 = g x}, s ≤ u) → c ≤ u) := by
  set! P : Set ℝ := {y : ℝ | y + 1 = g x} with hD3
  -- 1. def:least-upper-bound S := P, from D3, H4
  have s1a : ∀ s ∈ P, s ≤ c := hH4.1
  have s1b : ∀ u : ℝ, (∀ s ∈ P, s ≤ u) → c ≤ u := hH4.2
  -- 2. substitute P = {y ∈ ℝ : y + 1 = g(x)} (D3) into line 1
  exact Eq.subst (motive := (fun t : Set ℝ => ∀ u : ℝ, (∀ s ∈ t, s ≤ u) → c ≤ u)) hD3 s1b

end Parley.Tests.Elaborator.ALeastUpperBoundOfASetBuilder.ASetNamedByADefine
