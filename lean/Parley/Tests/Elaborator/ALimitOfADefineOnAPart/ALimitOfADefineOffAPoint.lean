module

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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Limits
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/a-limit-of-a-define-on-a-part.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALimitOfADefineOnAPart.ALimitOfADefineOffAPoint

theorem a_limit_of_a_define_off_a_point (D : Set ℝ) (hH1 : D ⊆ (Set.univ : Set ℝ)) (c : ℝ) (L : ℝ) (h : ℝ → ℝ) (hH4 : Set.MapsTo h (D \ ({c} : Set ℝ)) (Set.univ : Set ℝ)) (k : ℝ → ℝ) (hD1 : ∀ x : ℝ, x ∈ D \ ({c} : Set ℝ) → k x = h x + 1) (hH5 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (k x - L) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ D \ ({c} : Set ℝ), 0 < abs (x - c) ∧ abs (x - c) < δ → abs (k x - L) < ε))) := by
  -- 1. def:limit f := k, a := c, from H5
  have s1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (k x - L) < ε)) := hH5
  -- 2. proof
  intro ε
  intro hA1
  -- 2.1. instantiate ε := ε in line 1, from A1
  have s2_1 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ D \ ({c} : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (k x - L) < ε) := by exact (s1 ε hA1)
  -- 2.2. obtain r from line 2.1
  obtain ⟨r, ⟨⟨s2_2a, s2_2b⟩, s2_2c⟩⟩ := s2_1
  -- 2.3. proof
  have s2_3 : ∀ x ∈ D \ ({c} : Set ℝ), 0 < abs (x - c) ∧ abs (x - c) < r → abs (k x - L) < ε := by
    intro x hK2
    intro hA2
    -- 2.3.1. mun:remove-member, from K2
    have s2_3_1 : x ∈ D ∧ x ≠ c := ⟨by exact (((Parley.Items.Stdlib.Sets.mun_remove_member (Y := D) (a := c) (u := x))).mp hK2).1, by
      have hI : x ≠ c := by exact ((((Parley.Items.Stdlib.Sets.mun_remove_member (Y := D) (a := c) (u := x))).mp hK2).2)
      exact hI⟩
    -- 2.3.2. mun:in-subset, from H1, 2.3.1
    -- 2.3.3. instantiate x := x in line 2.2, from A2, 2.3.2
    exact (s2_2c x hA2)
  -- 2.4. exhibit, from 2.2, 2.3
  exact ⟨r, ⟨s2_2a, s2_3⟩⟩

end Parley.Tests.Elaborator.ALimitOfADefineOnAPart.ALimitOfADefineOffAPoint
