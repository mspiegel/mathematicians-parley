module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/an-instance-said-in-sentences-of-and.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnInstanceSaidInSentencesOfAnd.AnInstanceSaidInSentencesOfAnd

theorem an_instance_said_in_sentences_of_and (q : ℤ) (hH1 : 0 < q) (hH2 : ∀ k : ℤ, 0 < k → (k ≥ 1 ∧ k + 1 ≥ 2) ∧ k + 2 ≥ 3) :
    (q ≥ 1 ∧ q + 1 ≥ 2) ∧ q + 2 ≥ 3 := by
  -- 1. instantiate k := q in H2
  have s1a : q ≥ 1 ∧ q + 1 ≥ 2 := (show (q ≥ 1 ∧ q + 1 ≥ 2) ∧ q + 2 ≥ 3 by exact (hH2 q hH1)).1
  have s1b : q + 2 ≥ 3 := (show (q ≥ 1 ∧ q + 1 ≥ 2) ∧ q + 2 ≥ 3 by exact (hH2 q hH1)).2
  exact ⟨⟨(s1a).1, (s1a).2⟩, s1b⟩

end Parley.Tests.Elaborator.AnInstanceSaidInSentencesOfAnd.AnInstanceSaidInSentencesOfAnd
