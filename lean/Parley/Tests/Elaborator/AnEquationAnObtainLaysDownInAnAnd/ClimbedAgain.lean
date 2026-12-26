module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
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
public import Mathlib.Tactic.Ring.Basic

/-! Written from tests/elaborator/an-equation-an-obtain-lays-down-in-an-and.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnEquationAnObtainLaysDownInAnAnd.ClimbedAgain

lemma climbed_again (g : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ) (hH4 : h 0 = 0 ∧ (∀ u : ℝ, h u ≤ g u * s)) :
    (∃ k : ℝ → ℝ, Set.MapsTo k (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((k 0 = 0 ∧ (∀ u : ℝ, k u ≤ g u * s)) ∧ k s = h s + 0 * s)) := by
  -- 1. algebra
  have s1 : h s = h s + 0 * s := by ring1
  -- 2. exhibit, from H3, H4, 1
  exact ⟨h, Set.mapsTo_univ _ _, ⟨hH4, s1⟩⟩

end Parley.Tests.Elaborator.AnEquationAnObtainLaysDownInAnAnd.ClimbedAgain
