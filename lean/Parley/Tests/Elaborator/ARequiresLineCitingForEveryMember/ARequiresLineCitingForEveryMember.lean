module

public import Polynomials
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Polynomials

/-! Written from tests/elaborator/a-requires-line-citing-for-every-member.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ARequiresLineCitingForEveryMember.ARequiresLineCitingForEveryMember

theorem a_requires_line_citing_for_every_member (F : ℂ → ℂ) (hH2 : F ∈ LeanBridges.Polynomials.integerPolynomials) :
    (∀ x : ℝ, ∃ m : ℝ, (m : ℂ) = F (x : ℂ)) := by
  set f : ℝ → ℂ := fun x : ℝ => F (x : ℂ) with hD1
  -- 1. mun:function-into
  have r16_1 : ∀ x : ℝ, ∃ m : ℝ, (m : ℂ) = f x := by
    intro x
    simp only [hD1] at ⊢
    push_cast at ⊢
    (have h := (Parley.Items.Stdlib.Polynomials.mun_integer_polynomial_real (F := F) hH2 (x := x)); push_cast at h; exact h)
  obtain ⟨f, r16_1_eq⟩ : ∃ f' : ℝ → ℝ, ∀ x : ℝ, (f' x : ℂ) = f x := ⟨fun x => (r16_1 x).choose, fun x => (r16_1 x).choose_spec⟩
  have hD1_f : ∀ x : ℝ, (f x : ℂ) = F (x : ℂ) := fun x => (r16_1_eq x).trans (by simp only [hD1])
  -- 2. proof
  intro x
  -- 2.1. mun:function-value, from K1, 1
  -- 2.2. D1, from K1
  have s2_2 : (f x : ℂ) = F (x : ℂ) := by simp (disch := omega) only [hD1_f]
  -- 2.3. substitute f(x) = F(x) (line 2.2) into line 2.1
  exact ⟨f x, by exact_mod_cast s2_2⟩

end Parley.Tests.Elaborator.ARequiresLineCitingForEveryMember.ARequiresLineCitingForEveryMember
