module

public import Functions
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Notation
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity.Basic

/-! Written from tests/elaborator/symbol-recursion.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.SymbolRecursion

theorem repeatedShift_exists (f : ℝ → ℝ) :
    ∃ F : ℤ → ℝ → ℝ, F 0 = f ∧ (∀ k : ℤ, 0 ≤ k → F (k + 1) = (fun x : ℝ => (F k) (x + 1))) := by
  obtain ⟨H, hH⟩ := LeanBridges.Functions.recursion_exists (R := ℝ → ℝ) LeanBridges.Functions.below_wf (fun i : ℤ => i) (fun i F => if h : i = 0 then f else (if h : 1 ≤ i then (fun x : ℝ => (F (i - 1) (LeanBridges.Functions.below (by omega) (by omega))) (x + 1)) else default))
  refine ⟨H, ?_, ?_⟩
  · rw [hH 0]; dsimp only; rw [dite_eq_left (show (0 : ℤ) = 0 by omega)]
  · intro k hk; rw [hH (k + 1)]; dsimp only; rw [dite_eq_right (show ¬ k + 1 = 0 by omega), dite_eq_left (show 1 ≤ k + 1 by omega)]; simp only [add_sub_cancel_right]

noncomputable def repeatedShift (f : ℝ → ℝ) :
    ℤ → ℝ → ℝ :=
  Classical.choose (repeatedShift_exists f)

theorem repeatedShift_rule_1 (f : ℝ → ℝ) :
    (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f) 0 = f := by
  exact (Classical.choose_spec (repeatedShift_exists f)).1

theorem repeatedShift_rule_2 (f : ℝ → ℝ) :
    ∀ k : ℤ, 0 ≤ k → (Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f) (k + 1) = (fun x : ℝ => ((Parley.Items.Tests.Elaborator.SymbolRecursion.repeatedShift f) k) (x + 1)) := by
  exact (Classical.choose_spec (repeatedShift_exists f)).2

end Parley.Items.Tests.Elaborator.SymbolRecursion
