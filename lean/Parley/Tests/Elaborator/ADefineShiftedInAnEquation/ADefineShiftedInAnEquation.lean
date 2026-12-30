module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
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
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Functions

/-! Written from tests/elaborator/a-define-shifted-in-an-equation.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADefineShiftedInAnEquation.ADefineShiftedInAnEquation

theorem a_define_shifted_in_an_equation (k : ℤ) (hH1 : 0 < k) (hH2 : ∃ u : ℝ → ℝ, Set.MapsTo u (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ u 0 = 1) :
    (∃ t : ℝ → ℝ, Set.MapsTo t (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ t (-(k : ℝ)) = 1) := by
  -- 1. obtain u from H2
  obtain ⟨u, _, s1⟩ := hH2
  set! s : ℝ → ℝ := fun x : ℝ => u (x + (k : ℝ)) with hD1
  -- 2. algebra, from D1
  have s2 : ∀ x : ℝ, s x = u (x - -(k : ℝ)) := by
    intro x
    simp only [hD1] at ⊢
    push_cast at ⊢
    rw [show u (x - -(k : ℝ)) = u (x + (k : ℝ)) by ring_nf]
  -- 3. membership, from D1, 1
  -- 4. mun:function-into, from 3
  -- 5. instantiate x := −k in line 2
  have s5 : s (-(k : ℝ)) = u (-(k : ℝ) - -(k : ℝ)) := by exact (s2 (-(k : ℝ)))
  -- 6. calculation
  have s6 : s (-(k : ℝ)) = 1 := by
    calc s (-(k : ℝ)) = u (-(k : ℝ) - -(k : ℝ)) := s5
      _ = u 0 := by rw [show u (-(k : ℝ) - -(k : ℝ)) = u 0 by ring_nf]
      _ = 1 := s1
  -- 7. exhibit, from 4, 6
  exact ⟨s, Set.mapsTo_univ _ _, s6⟩

end Parley.Tests.Elaborator.ADefineShiftedInAnEquation.ADefineShiftedInAnEquation
