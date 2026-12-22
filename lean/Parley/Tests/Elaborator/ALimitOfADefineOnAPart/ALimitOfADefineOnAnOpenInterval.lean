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
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Limits
public import Parley.Items.Stdlib.Sets

/-! Written from tests/elaborator/a-limit-of-a-define-on-a-part.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALimitOfADefineOnAPart.ALimitOfADefineOnAnOpenInterval

theorem a_limit_of_a_define_on_an_open_interval (a : ℝ) (b : ℝ) (c : ℝ) (L : ℝ) (h : ℝ → ℝ) (hH5 : Set.MapsTo h (Set.Ioo a b : Set ℝ) (Set.univ : Set ℝ)) (k : ℝ → ℝ) (hD1 : ∀ x : ℝ, x ∈ (Set.Ioo a b : Set ℝ) → k x = h x + 1) (hH6 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (k x - L) < ε))) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, δ > 0 ∧ (∀ x ∈ (Set.Ioo a b : Set ℝ), 0 < abs (x - c) ∧ abs (x - c) < δ → abs (k x - L) < ε))) := by
  -- 1. def:limit f := k, a := c, from H6
  have s1 : ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (k x - L) < ε)) := hH6
  -- 2. proof
  intro ε
  intro hA1
  -- 2.1. instantiate ε := ε in line 1, from A1
  have s2_1 : ∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) \ ({c} : Set ℝ) ⊆ (Set.Ioo a b : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - c) ∧ abs (x - c) < δ → abs (k x - L) < ε) := by exact (s1 ε hA1)
  -- 2.2. obtain r from line 2.1
  obtain ⟨r, ⟨⟨s2_2a, s2_2b⟩, s2_2c⟩⟩ := s2_1
  -- 2.3. proof
  have s2_3 : ∀ x ∈ (Set.Ioo a b : Set ℝ), 0 < abs (x - c) ∧ abs (x - c) < r → abs (k x - L) < ε := by
    intro x hK2
    intro hA2
    -- 2.3.1. mun:in-subset, from K2
    have r83_1 : (Set.Ioo a b : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := a) (b := b))
    -- 2.3.2. instantiate x := x in line 2.2, from A2, 2.3.1
    exact (s2_2c x hA2)
  -- 2.4. exhibit, from 2.2, 2.3
  exact ⟨r, ⟨s2_2a, s2_3⟩⟩

end Parley.Tests.Elaborator.ALimitOfADefineOnAPart.ALimitOfADefineOnAnOpenInterval
