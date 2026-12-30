module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set

/-! Written from tests/elaborator/case-conditions-in-their-own-type.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.CaseConditionsInTheirOwnType.AnIntegerConditionOfAProofsDefine

theorem an_integer_condition_of_a_proofs_define (n : ℤ) (hH2 : n = 0) :
    (1 / 2 + 1 / 2 : ℚ) = 1 := by
  set! f : ℤ → ℚ := fun k : ℤ => (@ite _ (k = 0) (Classical.propDecidable (k = 0)) (1 / 2) (1 / 3) : ℚ) with hD1
  -- 1. D1, from H2
  have s1 : f n = 1 / 2 := by simp (disch := omega) only [hD1, ↓ite_eq_left hH2]
  -- 2. algebra, from 1
  have s2 : f n + 1 / 2 = 1 := by linear_combination ((4) / (((2 : ℚ)) * ((2 : ℚ)))) * s1
  -- 3. substitute f(n) = 1/2 (line 1) into line 2
  (have hyp := Eq.subst (motive := (fun t : ℚ => t + 1 / 2 = 1)) s1 s2; revert hyp; norm_num)

end Parley.Tests.Elaborator.CaseConditionsInTheirOwnType.AnIntegerConditionOfAProofsDefine
