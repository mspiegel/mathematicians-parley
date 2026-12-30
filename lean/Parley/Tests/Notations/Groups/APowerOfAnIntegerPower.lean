module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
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
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups

/-! Written from tests/notations/groups.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Groups.APowerOfAnIntegerPower

theorem a_power_of_an_integer_power {G : Type*} [Group G] (g : G) (hH2 : g ∈ (Set.univ : Set G)) (n : ℤ) :
    (g ^ n) ^ (-1 : ℤ) = (g ^ n)⁻¹ := by
  -- 1. mun:power-closed, from H2
  have s1 : g ^ n ∈ (Set.univ : Set G) := by exact (Parley.Items.Stdlib.Groups.mun_power_closed (G := G) (g := g) (Set.mem_univ _) (n := n))
  -- 2. mun:power-minus-one g := gⁿ, from 1
  exact (Parley.Items.Stdlib.Groups.mun_power_minus_one (G := G) (g := g ^ n) (Set.mem_univ _))

end Parley.Tests.Notations.Groups.APowerOfAnIntegerPower
