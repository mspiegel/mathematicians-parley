module

public import Mathlib.Basic.Real.Basic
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set

/-! Written from tests/elaborator/case-conditions-as-their-lines-say-them.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.CaseConditionsAsTheirLinesSayThem.AProofDefineConditionHeldTurned

theorem a_proof_define_condition_held_turned (x : ℝ) (hH2 : 0 = x) :
    (1 + 1 : ℤ) = 2 := by
  set! f : ℝ → ℝ := fun t : ℝ => @ite _ (t = 0) (Classical.propDecidable (t = 0)) 1 t with hD1
  -- 1. D1, from H2
  have s1 : f x = 1 := by simp (disch := omega) only [hD1, ↓ite_eq_left hH2.symm]
  -- 2. algebra, from 1
  have s2 : f x + 1 = 2 := by linear_combination s1
  -- 3. substitute f(x) = 1 (line 1) into line 2
  (have hyp := Eq.subst (motive := (fun t : ℝ => t + 1 = 2)) s1 s2; revert hyp; norm_num)

end Parley.Tests.Elaborator.CaseConditionsAsTheirLinesSayThem.AProofDefineConditionHeldTurned
