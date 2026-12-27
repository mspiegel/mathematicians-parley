module

public import Functions
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity.Basic

/-! Written from tests/elaborator/a-symbol-recursion-over-a-set-builder.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.ASymbolRecursionOverASetBuilder

theorem repeatedLift_exists (f : ℝ → ℝ) (D_f : Set ℝ) :
    ∃ F : ℤ → (ℝ → ℝ) × Set ℝ, F 0 = (f, D_f) ∧ (∀ k : ℤ, 0 ≤ k → F (k + 1) = ((fun c : ℝ => (F k).1 c + 1), {c : ℝ | c > 0})) := by
  obtain ⟨H, hH⟩ := LeanBridges.Functions.recursion_exists (R := (ℝ → ℝ) × Set ℝ) LeanBridges.Functions.below_wf (fun i : ℤ => i) (fun i F => if hyp : i = 0 then (f, D_f) else (if hyp : 1 ≤ i then ((fun c : ℝ => (F (i - 1) (LeanBridges.Functions.below (by omega) (by omega))).1 c + 1), {c : ℝ | c > 0}) else default))
  refine ⟨H, ?_, ?_⟩
  · rw [hH 0]; dsimp only; rw [dite_eq_left (show (0 : ℤ) = 0 by omega)]
  · intro k hk; rw [hH (k + 1)]; dsimp only; rw [dite_eq_right (show ¬ k + 1 = 0 by omega), dite_eq_left (show 1 ≤ k + 1 by omega)]; simp only [add_sub_cancel_right]

noncomputable def repeatedLift (f : ℝ → ℝ) (D_f : Set ℝ) :
    ℤ → (ℝ → ℝ) × Set ℝ :=
  Classical.choose (repeatedLift_exists f D_f)

theorem repeatedLift_rule_1 (f : ℝ → ℝ) (D_f : Set ℝ) :
    (Parley.Items.Tests.Elaborator.ASymbolRecursionOverASetBuilder.repeatedLift f D_f) 0 = (f, D_f) := by
  exact (Classical.choose_spec (repeatedLift_exists f D_f)).1

theorem repeatedLift_rule_2 (f : ℝ → ℝ) (D_f : Set ℝ) :
    ∀ k : ℤ, 0 ≤ k → (Parley.Items.Tests.Elaborator.ASymbolRecursionOverASetBuilder.repeatedLift f D_f) (k + 1) = ((fun c : ℝ => ((Parley.Items.Tests.Elaborator.ASymbolRecursionOverASetBuilder.repeatedLift f D_f) k).1 c + 1), {c : ℝ | c > 0}) := by
  exact (Classical.choose_spec (repeatedLift_exists f D_f)).2

theorem def_lifted (f : ℝ → ℝ) :
    LeanBridges.Functions.SameFunction (fun c : ℝ => f c + 1) (fun c : ℝ => f c + 1) {c : ℝ | c > 0} {c : ℝ | c > 0} :=
  by rfl

end Parley.Items.Tests.Elaborator.ASymbolRecursionOverASetBuilder
