module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic

/-! Written from proofs/annals/circle-packing.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.CirclePacking.SizeSquared

lemma size_squared (a : ℤ) (n : ℤ) (hH2 : 0 < n) (hH3 : a = n ∨ a = -n) :
    a ^ 2 = n ^ 2 := by
  -- 1. cases, from H3
  rcases hH3 with hC1 | hC2
  · skip
    -- 1.1. substitute C1
    exact congrArg (fun t : ℤ => t ^ 2) hC1
  · skip
    -- 1.2. calculation
    calc a ^ 2 = (-n) ^ 2 := congrArg (fun t : ℤ => t ^ 2) hC2
      _ = n ^ 2 := by ring1

end Parley.Proofs.Annals.CirclePacking.SizeSquared
