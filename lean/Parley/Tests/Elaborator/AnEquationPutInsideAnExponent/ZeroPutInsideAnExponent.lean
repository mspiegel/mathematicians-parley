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

/-! Written from tests/elaborator/an-equation-put-inside-an-exponent.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnEquationPutInsideAnExponent.ZeroPutInsideAnExponent

theorem zero_put_inside_an_exponent (j : ℤ) (hH1 : 0 ≤ j) (k : ℤ) (hH2 : 0 ≤ k) (hH3 : j = 0) (hH4 : ((-1) ^ (0 * k).toNat : ℤ) = 1) :
    ((-1) ^ (j * k).toNat : ℤ) = 1 := by
  -- 1. calculation
  calc ((-1) ^ (j * k).toNat : ℤ) = (-1) ^ (0 * k).toNat := by (have hyp := congrArg (fun t : ℤ => (((-1) ^ (t * k).toNat) : ℤ)) hH3; push_cast at hyp ⊢; exact_mod_cast hyp)
    _ = 1 := hH4

end Parley.Tests.Elaborator.AnEquationPutInsideAnExponent.ZeroPutInsideAnExponent
