module

public import Functions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Derivatives

/-! Written from tests/elaborator/a-function-on-the-line-put-with-its-domain.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AFunctionOnTheLinePutWithItsDomain.AFunctionPutInASentenceTurnedRound

theorem a_function_put_in_a_sentence_turned_round (f : ℝ → ℝ) (x : ℝ) (hH3 : x ∈ (Set.univ : Set ℝ) ∧ f x = 5) :
    (x ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (0 : ℤ)).2 ∧ 5 = (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (0 : ℤ)).1 x) := by
  -- 1. def:nth-derivative
  have s1 : LeanBridges.Functions.SameFunction (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (0 : ℤ)).1 f (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (0 : ℤ)).2 (Set.univ : Set ℝ) := by exact ⟨congrArg Prod.snd (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 f (Set.univ : Set ℝ)), fun t _ => congrFun (congrArg Prod.fst (Parley.Items.Stdlib.Derivatives.nthDerivative_rule_1 f (Set.univ : Set ℝ))) t⟩
  -- 2. substitute f⁽⁰⁾ = f (line 1) into H3
  have s2a : x ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (0 : ℤ)).2 := (show x ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (0 : ℤ)).2 ∧ 5 = (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (0 : ℤ)).1 x by exact (and_congr Iff.rfl eq_comm).mp (show x ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (0 : ℤ)).2 ∧ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (0 : ℤ)).1 x = 5 by simpa only [(s1.symm).value (Set.mem_univ _), ← (s1.symm).1] using hH3)).1
  have s2b : 5 = (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (0 : ℤ)).1 x := (show x ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (0 : ℤ)).2 ∧ 5 = (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (0 : ℤ)).1 x by exact (and_congr Iff.rfl eq_comm).mp (show x ∈ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (0 : ℤ)).2 ∧ (Parley.Items.Stdlib.Derivatives.nthDerivative f (Set.univ : Set ℝ) (0 : ℤ)).1 x = 5 by simpa only [(s1.symm).value (Set.mem_univ _), ← (s1.symm).1] using hH3)).2
  exact ⟨s2a, s2b⟩

end Parley.Tests.Elaborator.AFunctionOnTheLinePutWithItsDomain.AFunctionPutInASentenceTurnedRound
