module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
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
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Counting

/-! Written from tests/elaborator/header-defines-cited.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.HeaderDefinesCited.APowerOfACount

theorem a_power_of_a_count (X : Set ℤ) (hH1 : X ⊆ (Set.univ : Set ℤ)) (hH2 : X.Finite) :
    ((-1) ^ X.ncard + (-1) ^ X.ncard : ℤ) = 2 * (-1) ^ X.ncard := by
  set! N : ℤ := (X.ncard : ℤ) with hD1
  -- 1. mun:card-nat0, from D1, H2
  have s1 : 0 ≤ N := by exact (Parley.Items.Stdlib.Counting.mun_card_nat0 (X := X) hH2)
  -- 2. algebra, from 1
  have s2 : ((-1) ^ N.toNat + (-1) ^ N.toNat : ℤ) = 2 * (-1) ^ N.toNat := by ring1
  rw [hD1] at s2; exact_mod_cast s2

end Parley.Tests.Elaborator.HeaderDefinesCited.APowerOfACount
