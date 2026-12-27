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
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.RingNF

/-! Written from tests/elaborator/functions-and-recursions-of-several-arguments.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.FunctionsAndRecursionsOfSeveralArguments.TwoSequencesAProofLets

theorem two_sequences_a_proof_lets :
    (1 : ℤ) = 1 := by
  obtain ⟨F, G, hD1⟩ : ∃ F : ℤ → ℤ, ∃ G : ℤ → ℤ, F 0 = (0 : ℤ) ∧ G 0 = (1 : ℤ) ∧ (∀ k : ℤ, 0 ≤ k → F (k + 1) = G k) ∧ (∀ k : ℤ, 0 ≤ k → G (k + 1) = F k + G k) := by
    obtain ⟨H, hH⟩ := LeanBridges.Functions.recursion_exists LeanBridges.Functions.below_wf (fun x : ℤ => x) (fun x F' => (if hyp : x = 0 then (0 : ℤ) else (if hyp : 1 ≤ x then (F' (x - 1) (LeanBridges.Functions.below (by omega) (by omega))).2 else default), if hyp : x = 0 then (1 : ℤ) else (if hyp : 1 ≤ x then ((F' (x - 1) (LeanBridges.Functions.below (by omega) (by omega))).1 + (F' (x - 1) (LeanBridges.Functions.below (by omega) (by omega))).2) else default)))
    refine ⟨fun k => (H k).1, fun k => (H k).2, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [hH 0]; dsimp only; rw [dite_eq_left (show (0 : ℤ) = 0 by omega)]
    · dsimp only; rw [hH 0]; dsimp only; rw [dite_eq_left (show (0 : ℤ) = 0 by omega)]
    · intro k hk; dsimp only; rw [hH (k + 1)]; dsimp only; rw [dite_eq_right (show ¬ k + 1 = 0 by omega), dite_eq_left (show 1 ≤ k + 1 by omega)]; simp only [add_sub_cancel_right]
    · intro k hk; dsimp only; rw [hH (k + 1)]; dsimp only; rw [dite_eq_right (show ¬ k + 1 = 0 by omega), dite_eq_left (show 1 ≤ k + 1 by omega)]; simp only [add_sub_cancel_right]
  -- 1. D1
  have s1 : F 1 = G 0 := by have hyp := hD1.2.2.1 (0 : ℤ) (by norm_num); ring_nf at hyp ⊢; linarith
  -- 2. D1
  have s2 : G 0 = 1 := by have hyp := hD1.2.1; ring_nf at hyp ⊢; linarith
  -- 3. calculation
  have s3 : F 1 = 1 := by
    calc F 1 = G 0 := s1
      _ = 1 := s2
  -- 4. calculation
  calc (1 : ℤ) = F 1 := s3.symm
    _ = 1 := s3

end Parley.Tests.Elaborator.FunctionsAndRecursionsOfSeveralArguments.TwoSequencesAProofLets
