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

namespace Parley.Tests.Elaborator.AQuotientUnderAnInnerBinder.AQuotientUnderAnInnerForAll

theorem a_quotient_under_an_inner_for_all (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (g : ℝ → ℝ) (hH3 : Set.MapsTo g D (Set.univ : Set ℝ)) (hH4 : ∀ x ∈ D, g x ≠ 0) (c : ℝ) (hH5 : c ∈ D) (hH6 : ∀ x ∈ D, abs (x - c) < 1 → abs (f x / g x - f c / g c) < 1) :
    (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D, abs (x - c) < δ → abs (f x / g x - f c / g c) < 1)) := by
  -- 1. exhibit, from H4, H6
  exact ⟨(1 : ℝ), ⟨by norm_num, hH6⟩⟩

end Parley.Tests.Elaborator.AQuotientUnderAnInnerBinder.AQuotientUnderAnInnerForAll
