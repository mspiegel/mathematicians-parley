module

public import Functions
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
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

namespace Parley.Tests.Elaborator.FunctionsAndRecursionsOfSeveralArguments.ARecursionOfTwoIndicesAProofLets

theorem a_recursion_of_two_indices_a_proof_lets :
    (1 : ℤ) = 1 := by
  obtain ⟨B, hD1⟩ : ∃ B : ℤ → ℤ → ℤ, (∀ n : ℤ, 0 ≤ n → B n 0 = (1 : ℤ)) ∧ (∀ k : ℤ, 0 ≤ k → B 0 (k + 1) = (0 : ℤ)) ∧ (∀ n : ℤ, 0 ≤ n → (∀ k : ℤ, 0 ≤ k → B (n + 1) (k + 1) = B n k + B n (k + 1))) := by
    obtain ⟨H, hH⟩ := LeanBridges.Functions.recursion_exists (LeanBridges.Functions.lex_wf LeanBridges.Functions.below_wf) (fun x : ℤ × ℤ => (x.1, x.2)) (fun x F => if hyp : x.2 = 0 then (1 : ℤ) else (if hyp : x.1 = 0 ∧ 1 ≤ x.2 then (0 : ℤ) else (if hyp : 1 ≤ x.1 ∧ 1 ≤ x.2 then (F (x.1 - 1, x.2 - 1) (LeanBridges.Functions.lex_left (by omega) (by omega)) + F (x.1 - 1, x.2 - 1 + 1) (LeanBridges.Functions.lex_left (by omega) (by omega))) else default)))
    refine ⟨fun n k => H (n, k), ?_, ?_, ?_⟩
    · intro n hn; dsimp only; rw [hH (n, 0)]; dsimp only; rw [dite_eq_left (show (0 : ℤ) = 0 by omega)]
    · intro k hk; dsimp only; rw [hH (0, k + 1)]; dsimp only; rw [dite_eq_right (show ¬ k + 1 = 0 by omega), dite_eq_left (show (0 : ℤ) = 0 ∧ 1 ≤ k + 1 by omega)]
    · intro n hn k hk; dsimp only; rw [hH (n + 1, k + 1)]; dsimp only; rw [dite_eq_right (show ¬ k + 1 = 0 by omega), dite_eq_right (show ¬ (n + 1 = 0 ∧ 1 ≤ k + 1) by omega), dite_eq_left (show 1 ≤ n + 1 ∧ 1 ≤ k + 1 by omega)]; simp only [add_sub_cancel_right]
  -- 1. D1
  have s1 : B 1 1 = B 0 0 + B 0 1 := by have hyp := hD1.2.2 (0 : ℤ) (by norm_num) (0 : ℤ) (by norm_num); ring_nf at hyp ⊢; linarith
  -- 2. D1
  have s2 : B 0 0 = 1 := by have hyp := hD1.1 (0 : ℤ) (by norm_num); ring_nf at hyp ⊢; linarith
  -- 3. D1
  have s3 : B 0 1 = 0 := by have hyp := hD1.2.1 (0 : ℤ) (by norm_num); ring_nf at hyp ⊢; linarith
  -- 4. algebra, from 1, 2, 3
  have s4 : B 1 1 = 1 := by linear_combination s1 + s2 + s3
  -- 5. calculation
  calc (1 : ℤ) = B 1 1 := s4.symm
    _ = 1 := s4

end Parley.Tests.Elaborator.FunctionsAndRecursionsOfSeveralArguments.ARecursionOfTwoIndicesAProofLets
