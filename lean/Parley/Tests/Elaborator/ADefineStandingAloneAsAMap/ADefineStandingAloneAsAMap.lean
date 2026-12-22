module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Stdlib.Continuity.ContinuousLinear

/-! Written from tests/elaborator/a-define-standing-alone-as-a-map.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADefineStandingAloneAsAMap.ADefineStandingAloneAsAMap

theorem a_define_standing_alone_as_a_map (a : ℝ) (b : ℝ) :
    ((Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ d ∈ (Set.Icc a b : Set ℝ), abs (d - c) < δ → abs ((fun x : ℝ => 2 * x + 0) d - (fun x : ℝ => 2 * x + 0) c) < ε)))) := by
  -- 1. mun:interval-real
  have s1 : (Set.Icc a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := a) (b := b))
  set h : ℝ → ℝ := fun x : ℝ => 2 * x + 0 with hD1
  -- 2. thm:continuous-linear D := [a, b], m := 2, b := 0, from D1, 1
  have s2 : (Set.Icc a b : Set ℝ) ⊆ (Set.Icc a b : Set ℝ) ∧ (∀ c ∈ (Set.Icc a b : Set ℝ), ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Icc a b : Set ℝ), abs (x - c) < δ → abs (h x - h c) < ε))) := by
    simp only [hD1] at ⊢
    push_cast at ⊢
    (have h := (Parley.Stdlib.Continuity.ContinuousLinear.continuous_linear (D := (Set.Icc a b : Set ℝ)) s1 (m := (2 : ℝ)) (b := (0 : ℝ))); push_cast at h; exact h)
  -- 3. restate D1, 2
  exact s2

end Parley.Tests.Elaborator.ADefineStandingAloneAsAMap.ADefineStandingAloneAsAMap
