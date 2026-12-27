module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Proofs.Wiedijk.RealsUncountable.DigitStepDivides

/-! Written from proofs/wiedijk/reals-uncountable.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.RealsUncountable.DigitStep

lemma digit_step (t : ℤ) :
    (t + 1) % (10 : ℤ) ≠ t := by
  -- 1. lem:digit-step-divides
  have s1 : (10 : ℤ) ∣ t + 1 - (t + 1) % (10 : ℤ) := by exact (Parley.Proofs.Wiedijk.RealsUncountable.DigitStepDivides.digit_step_divides (t := t))
  -- 2. contradiction
  intro hS1
  -- 2.1. substitute s(t) = t (S1) into line 1
  have s2_1 : (10 : ℤ) ∣ t + 1 - t := Eq.subst (motive := (fun u : ℤ => (10 : ℤ) ∣ t + 1 - u)) hS1 s1
  -- 2.2. substitute
  have s2_2 : (10 : ℤ) ∣ (1 : ℤ) := by
    have c1 : t + 1 - t = 1 := by ring1
    have row1 : (10 : ℤ) ∣ (1 : ℤ) := by (have hyp := Eq.subst (motive := (fun u : ℤ => (10 : ℤ) ∣ u)) c1 s2_1; revert hyp; norm_num)
    exact row1
  exact absurd s2_2 (by norm_num)

end Parley.Proofs.Wiedijk.RealsUncountable.DigitStep
