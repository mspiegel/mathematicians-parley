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
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/ring-algebra.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RingAlgebra.AnotherEquationOnce

theorem another_equation_once {G : Type*} [Group G] (x : G) (hH2 : x ∈ (Set.univ : Set G)) (u : MonoidAlgebra (ZMod 2) G) (hH3 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) (v : MonoidAlgebra (ZMod 2) G) (hH4 : v ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) (hA1 : u * v = (1 : MonoidAlgebra (ZMod 2) G) + LeanBridges.GroupRings.element x) :
    LeanBridges.GroupRings.element x * u * v * u + LeanBridges.GroupRings.element x * u = LeanBridges.GroupRings.element (x * x) * u ∧ u * v * LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (x ^ (2 : ℤ)) = LeanBridges.GroupRings.element x := by
  -- 1. ring algebra, from A1
  have s1 : LeanBridges.GroupRings.element x * u * v * u + LeanBridges.GroupRings.element x * u = LeanBridges.GroupRings.element (x * x) * u := LeanBridges.GroupRings.used_once (LeanBridges.GroupRings.element x) u hA1 (by ring_words [])
  -- 2. ring algebra, from A1
  have s2 : u * v * LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (x ^ (2 : ℤ)) = LeanBridges.GroupRings.element x := LeanBridges.GroupRings.used_once 1 (LeanBridges.GroupRings.element x) hA1 (by ring_words [])
  -- 3. join 1, 2
  have s3a : LeanBridges.GroupRings.element x * u * v * u + LeanBridges.GroupRings.element x * u = LeanBridges.GroupRings.element (x * x) * u := s1
  have s3b : u * v * LeanBridges.GroupRings.element x + LeanBridges.GroupRings.element (x ^ (2 : ℤ)) = LeanBridges.GroupRings.element x := s2
  exact ⟨s3a, s3b⟩

end Parley.Tests.Elaborator.RingAlgebra.AnotherEquationOnce
