module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Init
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Tests.Elaborator.HeaderDefinesCited.APowerOfACount

/-! Written from tests/elaborator/header-defines-cited.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.HeaderDefinesCited.APowerOfACountCited

theorem a_power_of_a_count_cited (Y : Set ℤ) (hH1 : Y ⊆ (Set.univ : Set ℤ)) (hH2 : Y.Finite) :
    ((-1) ^ Y.ncard + (-1) ^ Y.ncard : ℤ) = 2 * (-1) ^ Y.ncard := by
  set! M : ℤ := (Y.ncard : ℤ) with hD1
  -- 1. thm:a-power-of-a-count, from D1, H1, H2
  have s1 : ((-1) ^ M + (-1) ^ M : ℚ) = 2 * (-1) ^ M := by
    simp only [hD1] at ⊢
    push_cast at ⊢
    exact_mod_cast (Parley.Tests.Elaborator.HeaderDefinesCited.APowerOfACount.a_power_of_a_count (X := Y) hH1 hH2)
  rw [hD1] at s1; exact_mod_cast s1

end Parley.Tests.Elaborator.HeaderDefinesCited.APowerOfACountCited
