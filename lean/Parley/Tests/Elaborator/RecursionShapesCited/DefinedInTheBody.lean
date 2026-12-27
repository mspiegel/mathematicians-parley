module

public import Functions
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Parley.Tests.Elaborator.RecursionShapesCited.NamesTheIndex

/-! Written from tests/elaborator/recursion-shapes-cited.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RecursionShapesCited.DefinedInTheBody

theorem defined_in_the_body :
    (1 : ℤ) = 1 := by
  obtain ⟨T, hD1⟩ : ∃ T : ℤ → ℤ, T 0 = (0 : ℤ) ∧ (∀ k : ℤ, 0 ≤ k → T (k + 1) = T k + (k + 1)) := by
    obtain ⟨H, hH⟩ := LeanBridges.Functions.recursion_exists LeanBridges.Functions.below_wf (fun x : ℤ => x) (fun x F => if hyp : x = 0 then (0 : ℤ) else (if hyp : 1 ≤ x then (F (x - 1) (LeanBridges.Functions.below (by omega) (by omega)) + (x - 1 + 1)) else default))
    refine ⟨H, ?_, ?_⟩
    · rw [hH 0]; dsimp only; rw [dite_eq_left (show (0 : ℤ) = 0 by omega)]
    · intro k hk; rw [hH (k + 1)]; dsimp only; rw [dite_eq_right (show ¬ k + 1 = 0 by omega), dite_eq_left (show 1 ≤ k + 1 by omega)]; simp only [add_sub_cancel_right]
  -- 1. thm:names-the-index
  have s1 : T 1 = 1 := by exact (Parley.Tests.Elaborator.RecursionShapesCited.NamesTheIndex.names_the_index (T := T) hD1)
  -- 2. calculation
  calc (1 : ℤ) = T 1 := s1.symm
    _ = 1 := s1

end Parley.Tests.Elaborator.RecursionShapesCited.DefinedInTheBody
