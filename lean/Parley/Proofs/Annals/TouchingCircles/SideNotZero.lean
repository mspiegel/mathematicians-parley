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

/-! Written from proofs/annals/touching-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.TouchingCircles.SideNotZero

lemma side_not_zero (x : ℤ) (hH2 : (8 : ℤ) ∣ x - 5) :
    x ≠ 0 := by
  -- the theorem. contradiction
  intro hS
  -- 1. substitute x = 0 (S) into H2
  have s1 : (8 : ℤ) ∣ (0 - 5 : ℤ) := by (have hyp := Eq.subst (motive := (fun t : ℤ => (8 : ℤ) ∣ t - 5)) hS hH2; revert hyp; norm_num)
  exact absurd s1 (by norm_num)

end Parley.Proofs.Annals.TouchingCircles.SideNotZero
