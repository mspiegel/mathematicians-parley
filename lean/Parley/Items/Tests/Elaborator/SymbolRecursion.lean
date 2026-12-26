module

public import Functions
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity.Basic

/-! Written from tests/elaborator/symbol-recursion.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.SymbolRecursion

theorem repeatedShift_exists (f : ℝ → ℝ) (D_f : Set ℝ) :
    ∃ F : ℤ → (ℝ → ℝ) × Set ℝ, F 0 = (f, D_f) ∧ (∀ k : ℤ, 0 ≤ k → F (k + 1) = ((fun x : ℝ => (F k).1 (x + 1)), (Set.univ : Set ℝ))) := by
  obtain ⟨H, hH⟩ := LeanBridges.Functions.recursion_exists (R := (ℝ → ℝ) × Set ℝ) LeanBridges.Functions.below_wf (fun i : ℤ => i) (fun i F => if hyp : i = 0 then (f, D_f) else (if hyp : 1 ≤ i then ((fun x : ℝ => (F (i - 1) (LeanBridges.Functions.below (by omega) (by omega))).1 (x + 1)), (Set.univ : Set ℝ)) else default))
  refine ⟨H, ?_, ?_⟩
  · rw [hH 0]; dsimp only; rw [dite_eq_left (show (0 : ℤ) = 0 by omega)]
  · intro k hk; rw [hH (k + 1)]; dsimp only; rw [dite_eq_right (show ¬ k + 1 = 0 by omega), dite_eq_left (show 1 ≤ k + 1 by omega)]; simp only [add_sub_cancel_right]

noncomputable def repeatedShift (f : ℝ → ℝ) (D_f : Set ℝ) :
    ℤ → (ℝ → ℝ) × Set ℝ :=
  Classical.choose (repeatedShift_exists f D_f)

theorem repeatedShift_rule_1 (f : ℝ → ℝ) (D_f : Set ℝ) :
    (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f D_f) 0 = (f, D_f) := by
  exact (Classical.choose_spec (repeatedShift_exists f D_f)).1

theorem repeatedShift_rule_2 (f : ℝ → ℝ) (D_f : Set ℝ) :
    ∀ k : ℤ, 0 ≤ k → (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f D_f) (k + 1) = ((fun x : ℝ => ((Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f D_f) k).1 (x + 1)), (Set.univ : Set ℝ)) := by
  exact (Classical.choose_spec (repeatedShift_exists f D_f)).2

end Parley.Items.Tests.Elaborator.SymbolRecursion
