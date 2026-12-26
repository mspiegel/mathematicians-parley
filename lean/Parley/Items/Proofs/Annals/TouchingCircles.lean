module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity.Basic

/-! Written from proofs/annals/touching-circles.proof by parley build lean. -/

public section

namespace Parley.Items.Proofs.Annals.TouchingCircles

theorem def_touching (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ) :
    ((((((∃ m : ℤ, (m : ℝ) = a - 5 ∧ (8 : ℤ) ∣ m) ∧ (∃ m : ℤ, (m : ℝ) = b - 5 ∧ (8 : ℤ) ∣ m)) ∧ (∃ m : ℤ, (m : ℝ) = c ∧ (4 : ℤ) ∣ m)) ∧ (∃ m : ℤ, (m : ℝ) = d ∧ (4 : ℤ) ∣ m)) ∧ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2) ∧ a + b + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ (∃ m : ℤ, (m : ℝ) = a ∧ p ∣ m)) ∧ (∃ m : ℤ, (m : ℝ) = b ∧ p ∣ m)) ∧ (∃ m : ℤ, (m : ℝ) = c ∧ p ∣ m)) ∧ (∃ m : ℤ, (m : ℝ) = d ∧ p ∣ m))) ↔ ((((((∃ m : ℤ, (m : ℝ) = a - 5 ∧ (8 : ℤ) ∣ m) ∧ (∃ m : ℤ, (m : ℝ) = b - 5 ∧ (8 : ℤ) ∣ m)) ∧ (∃ m : ℤ, (m : ℝ) = c ∧ (4 : ℤ) ∣ m)) ∧ (∃ m : ℤ, (m : ℝ) = d ∧ (4 : ℤ) ∣ m)) ∧ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2) ∧ a + b + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ (∃ m : ℤ, (m : ℝ) = a ∧ p ∣ m)) ∧ (∃ m : ℤ, (m : ℝ) = b ∧ p ∣ m)) ∧ (∃ m : ℤ, (m : ℝ) = c ∧ p ∣ m)) ∧ (∃ m : ℤ, (m : ℝ) = d ∧ p ∣ m))) :=
  Iff.rfl

end Parley.Items.Proofs.Annals.TouchingCircles
