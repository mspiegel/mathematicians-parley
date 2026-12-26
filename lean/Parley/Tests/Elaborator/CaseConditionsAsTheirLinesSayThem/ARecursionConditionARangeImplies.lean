module

public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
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

namespace Parley.Tests.Elaborator.CaseConditionsAsTheirLinesSayThem.ARecursionConditionARangeImplies

theorem a_recursion_condition_a_range_implies (N : ℤ) (hH1 : 0 ≤ N) (m : ℤ) (b : ℤ → ℤ) (hD1 : b 0 = (1 : ℤ) ∧ (∀ k : ℤ, 0 ≤ k → b (k + 1) = @ite _ (m ≥ 1) (Classical.propDecidable (m ≥ 1)) 0 (b k + 1))) (hH3 : m ∈ Finset.Icc (1 : ℤ) (9 : ℤ)) :
    b (N + 1) = 0 := by
  -- 1. D1, from H3
  have hyp := hD1.2 N hH1; rw [ite_eq_left (Finset.mem_Icc.mp hH3).1] at hyp; ring_nf at hyp ⊢; linarith

end Parley.Tests.Elaborator.CaseConditionsAsTheirLinesSayThem.ARecursionConditionARangeImplies
