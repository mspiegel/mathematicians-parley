module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set

/-! Written from tests/elaborator/a-function-of-the-proof-put-by-its-rule.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AFunctionOfTheProofPutByItsRule.AFunctionOfTheProofPutByItsRule

theorem a_function_of_the_proof_put_by_its_rule (k : ℤ) (hH1 : 0 < k) (hH2 : 3 * k + 1 < 100) :
    3 * k + 2 < 101 := by
  set! g : ℤ → ℤ := fun j : ℤ => 3 * j + 1 with hD1
  -- 1. D1
  have s1 : g k = 3 * k + 1 := by simp (disch := omega) only [hD1]
  -- 2. substitute 3k + 1 = g(k) (line 1) into H2
  have s2 : g k < 100 := Eq.subst (motive := (fun t : ℤ => t < 100)) s1.symm hH2
  -- 3. inequalities, from 2
  have s3 : g k + 1 < 101 := by linarith only [s2]
  -- 4. calculation
  calc 3 * k + 2 = g k + 1 := by linear_combination (-1) * s1
    _ < 101 := s3

end Parley.Tests.Elaborator.AFunctionOfTheProofPutByItsRule.AFunctionOfTheProofPutByItsRule
