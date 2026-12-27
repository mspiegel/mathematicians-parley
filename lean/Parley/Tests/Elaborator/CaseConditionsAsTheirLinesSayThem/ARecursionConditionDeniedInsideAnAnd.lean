module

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
public import Mathlib.Tactic.Ring.RingNF

/-! Written from tests/elaborator/case-conditions-as-their-lines-say-them.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.CaseConditionsAsTheirLinesSayThem.ARecursionConditionDeniedInsideAnAnd

theorem a_recursion_condition_denied_inside_an_and (N : ℤ) (hH1 : 0 ≤ N) (b : ℤ → ℤ) (hD1 : b 0 = (1 : ℤ) ∧ (∀ k : ℤ, 0 ≤ k → b (k + 1) = @ite _ (b k = 0 ∧ k < 5) (Classical.propDecidable (b k = 0 ∧ k < 5)) 0 (b k + 1))) (hH2 : ¬ (0 = b N ∧ N < 5)) :
    b (N + 1) = b N + 1 := by
  -- 1. D1, from H2
  have hyp := hD1.2 N hH1; rw [ite_eq_right ((not_congr (and_congr eq_comm Iff.rfl)).mp hH2)] at hyp; ring_nf at hyp ⊢; linarith

end Parley.Tests.Elaborator.CaseConditionsAsTheirLinesSayThem.ARecursionConditionDeniedInsideAnAnd
