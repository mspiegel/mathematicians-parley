module

public import GroupRings
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Defs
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/a-define-named-in-one-above-it.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ADefineNamedInOneAboveIt.ADefineNamedInOneAboveIt

theorem a_define_named_in_one_above_it {G : Type*} [Group G] (x : G) (hH2 : x ∈ (Set.univ : Set G)) (v : MonoidAlgebra (ZMod 2) G) (hH3 : v ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) (hH4 : v = LeanBridges.GroupRings.element x * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x)) :
    v * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x) = LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (x ^ (3 : ℤ)) := by
  set! m : MonoidAlgebra (ZMod 2) G := LeanBridges.GroupRings.element x * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x) with hD1
  set! r : MonoidAlgebra (ZMod 2) G := (1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x with hD2
  -- 1. ring algebra, from D1
  have s1 : m = LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (x ^ (2 : ℤ)) := by
    simp only [hD1] at ⊢
    push_cast at ⊢
    ring_words []
  -- 2. ring algebra, from H4
  have s2 : v = LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (x ^ (2 : ℤ)) := LeanBridges.GroupRings.used_once 1 1 hH4 (by ring_words [])
  -- 3. calculation
  calc v * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x) = (LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (x ^ (2 : ℤ))) * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x) := congrArg (fun t : MonoidAlgebra (ZMod 2) G => t * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x)) s2
    _ = m * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x) := congrArg (fun t : MonoidAlgebra (ZMod 2) G => t * ((1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x)) s1.symm
    _ = r * r * LeanBridges.GroupRings.element x := by
        simp only [hD1, hD2] at ⊢
        push_cast at ⊢
        ring_words []
    _ = LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (x ^ (3 : ℤ)) := by
        simp only [hD2] at ⊢
        push_cast at ⊢
        ring_words []

end Parley.Tests.Elaborator.ADefineNamedInOneAboveIt.ADefineNamedInOneAboveIt
