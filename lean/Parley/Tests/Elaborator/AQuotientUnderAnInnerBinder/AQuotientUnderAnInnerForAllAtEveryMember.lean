module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder

/-! Written from tests/elaborator/a-quotient-under-an-inner-binder.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AQuotientUnderAnInnerBinder.AQuotientUnderAnInnerForAllAtEveryMember

theorem a_quotient_under_an_inner_for_all_at_every_member (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH3 : Set.MapsTo g D (Set.univ : Set ℝ)) (hH4 : ∀ x ∈ D, g x ≠ 0) (hH5 : ∀ c ∈ D, ∀ x ∈ D, abs (x - c) < 1 → abs (f x / g x - f c / g c) < 1) :
    (∀ c ∈ D, ∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x / g x - f c / g c) < 1)) := by
  -- 1. proof
  have r44_1 : ∀ x ∈ D, g x ≠ 0 := by exact hH4
  intro c hK1
  -- 1.1. instantiate c := c in H5, from H4, K1
  have s1_1 : ∀ x ∈ D, abs (x - c) < 1 → abs (f x / g x - f c / g c) < 1 := by intro x h_x; exact (hH5 c hK1 x h_x)
  -- 1.2. exhibit, from H4, 1.1
  exact ⟨(1 : ℝ), ⟨by norm_num, s1_1⟩⟩

end Parley.Tests.Elaborator.AQuotientUnderAnInnerBinder.AQuotientUnderAnInnerForAllAtEveryMember
