module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Init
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

/-! Written from tests/elaborator/case-conditions-in-their-own-type.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.CaseConditionsInTheirOwnType.ARecursionWithAnIntegerConditionOfARationalValue

theorem a_recursion_with_an_integer_condition_of_a_rational_value (N : ℤ) (hH1 : 0 ≤ N) (b : ℤ → ℚ) (hD1 : b 0 = (1 / 2 : ℚ) ∧ (∀ k : ℤ, 0 ≤ k → b (k + 1) = @ite _ (k = 3) (Classical.propDecidable (k = 3)) (1 / 3) (b k + 1))) (hH2 : N = 3) :
    b (N + 1) = 1 / 3 := by
  -- 1. D1, from H2
  have hyp := hD1.2 N hH1; rw [ite_eq_left hH2] at hyp; ring_nf at hyp ⊢; linarith

end Parley.Tests.Elaborator.CaseConditionsInTheirOwnType.ARecursionWithAnIntegerConditionOfARationalValue
