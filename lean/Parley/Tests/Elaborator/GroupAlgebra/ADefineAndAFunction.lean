module

public import Groups
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/group-algebra.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.GroupAlgebra.ADefineAndAFunction

theorem a_define_and_a_function {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (m : ℤ) (p : ℤ → G) (hD2 : ∀ n : ℤ, p n = a ^ n) :
    p m * (a * a) = p (m + 2) := by
  set! h : G := a * a with hD1
  change p m * h = p (m + 2)
  -- 1. group algebra, from D1, D2
  simp only [hD1] at ⊢
  push_cast at ⊢
  rw [hD2 _, hD2 _]
  group_words

end Parley.Tests.Elaborator.GroupAlgebra.ADefineAndAFunction
