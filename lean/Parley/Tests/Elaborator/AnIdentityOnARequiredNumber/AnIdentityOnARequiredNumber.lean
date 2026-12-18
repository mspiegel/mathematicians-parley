module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.Monoid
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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/elaborator/an-identity-on-a-required-number.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnIdentityOnARequiredNumber.AnIdentityOnARequiredNumber

theorem an_identity_on_a_required_number (b : ℤ → ℤ) (hH1 : Set.MapsTo b (Set.univ : Set ℤ) {n : ℤ | 0 < n}) (A : ℤ) :
    b A * b A = 1 * (b A * b A) := by
  -- 1. membership, from H1
  have s1 : 0 < b A := hH1 (Set.mem_univ _)
  -- 2. algebra
  refine (show b A * b A = 1 * (b A * b A) ↔ b A * b A = b A * b A by simp only [one_mul]).mpr ?_
  ring1

end Parley.Tests.Elaborator.AnIdentityOnARequiredNumber.AnIdentityOnARequiredNumber
