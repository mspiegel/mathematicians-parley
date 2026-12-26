module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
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
public import Parley.Tests.Elaborator.AnEquationAnObtainLaysDownInAnAnd.ClimbedAgain

/-! Written from tests/elaborator/an-equation-an-obtain-lays-down-in-an-and.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnEquationAnObtainLaysDownInAnAnd.PutIntoAnotherLine

theorem put_into_another_line (g : ℝ → ℝ) (s : ℝ) (y : ℝ) (hH4 : ∃ h : ℝ → ℝ, Set.MapsTo h (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((h 0 = 0 ∧ (∀ u : ℝ, h u ≤ g u * s)) ∧ h s = y)) :
    (∃ k : ℝ → ℝ, Set.MapsTo k (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ k s = y + 0 * s) := by
  -- 1. obtain h from H4
  obtain ⟨h, _, s1⟩ := hH4
  -- 2. obtain k: lem:climbed-again, from 1
  obtain ⟨k, _, s2⟩ := (Parley.Tests.Elaborator.AnEquationAnObtainLaysDownInAnAnd.ClimbedAgain.climbed_again (g := g) (s := s) (h := h) s1.1)
  -- 3. substitute h(s) = y (line 1) into line 2
  have s3 : k s = y + 0 * s := Eq.subst (motive := (fun t : ℝ => k s = t + 0 * s)) s1.2 s2.2
  -- 4. exhibit, from 2, 3
  exact ⟨k, Set.mapsTo_univ _ _, s3⟩

end Parley.Tests.Elaborator.AnEquationAnObtainLaysDownInAnAnd.PutIntoAnotherLine
