module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/a-let-cited-under-a-block-letter-of-its-name.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALetCitedUnderABlockLetterOfItsName.AQuotientOffItsPointIsReal

theorem a_quotient_off_its_point_is_real (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (f : ℝ → ℝ) (hH2 : Set.MapsTo f D (Set.univ : Set ℝ)) (c : ℝ) (hH3 : c ∈ D) :
    (∀ x ∈ D, x ≠ c → True) := by
  -- 1. mun:in-subset, from H1, H3
  have r16_1 : ∀ x ∈ D \ ({c} : Set ℝ), x ≠ c := by
    intro x h_x
    have hI : x ≠ c := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := D) (a := c) (u := x))).mp h_x).2)
    exact hI
  set! q : ℝ → ℝ := fun x : ℝ => (f x - f c) / (x - c) with hD1
  -- 2. proof
  intro x hK1
  intro hA1
  -- 2.1. mun:remove-member u := x, Y := D, a := c, from A1, K1
  have s2_1 : x ∈ D \ ({c} : Set ℝ) := ((Parley.Items.Stdlib.Sets.mun_remove_member (Y := D) (a := c) (u := x))).mpr ⟨hK1, hA1⟩
  -- 2.2. mun:in-subset, from H1, K1
  -- 2.3. algebra, from A1, 1, 2.2
  have s2_3 : x - c ≠ 0 := by intro hyp; exact hA1 (by linear_combination hyp)
  -- 2.4. membership, from D1, H2, H3, K1, 1, 2.1, 2.2, 2.3
  -- 2.5. D1, from 2.1
  have r37_1 : x - c ≠ 0 := by exact s2_3
  have s2_5 : q x = (f x - f c) / (x - c) := by simp (disch := omega) only [hD1]
  -- 2.6. substitute
  have r41_1 : x ∈ D \ ({c} : Set ℝ) := by exact s2_1
  have r41_2 : x - c ≠ 0 := by exact s2_3
  exact trivial

end Parley.Tests.Elaborator.ALetCitedUnderABlockLetterOfItsName.AQuotientOffItsPointIsReal
