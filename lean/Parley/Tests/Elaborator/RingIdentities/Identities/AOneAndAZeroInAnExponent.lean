module

public import GroupRings
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.ZMod.Defs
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
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/ring-identities/identities.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RingIdentities.Identities.AOneAndAZeroInAnExponent

theorem a_one_and_a_zero_in_an_exponent {G : Type*} [Group G] (a : G) (hH2 : a ∈ (Set.univ : Set G)) (n : ℤ) (u : MonoidAlgebra (ZMod 2) G) (hH4 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) :
    LeanBridges.GroupRings.element (a ^ (n + 0)) * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element (a ^ (0 + 1 : ℤ))) = LeanBridges.GroupRings.element (a ^ n) + LeanBridges.GroupRings.element (a ^ (n + 1)) := by
  -- 1. ring algebra
  refine (show LeanBridges.GroupRings.element (a ^ (n + 0)) * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element (a ^ (0 + 1 : ℤ))) = LeanBridges.GroupRings.element (a ^ n) + LeanBridges.GroupRings.element (a ^ (n + 1)) ↔ LeanBridges.GroupRings.element (a ^ n) * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element (a ^ (1 : ℤ))) = LeanBridges.GroupRings.element (a ^ n) + LeanBridges.GroupRings.element (a ^ (n + 1)) by simp only [add_zero, zero_add]).mpr ?_
  ring_words []

end Parley.Tests.Elaborator.RingIdentities.Identities.AOneAndAZeroInAnExponent
