module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.MarkedCircles.SameSign

lemma same_sign (u : ℤ) (v : ℤ) (hH3 : u * v = 1) (hH4 : v * v = 1) :
    u = v := by
  -- 1. calculation
  calc u = u * 1 := by
        refine (show u = u * 1 ↔ u = u by simp only [mul_one]).mpr ?_
        ring1
    _ = u * (v * v) := congrArg (fun t : ℤ => u * t) hH4.symm
    _ = u * v * v := by ring1
    _ = 1 * v := congrArg (fun t : ℤ => t * v) hH3
    _ = v := by
        refine (show 1 * v = v ↔ v = v by simp only [one_mul]).mpr ?_
        ring1

end Parley.Proofs.Annals.MarkedCircles.SameSign
