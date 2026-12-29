module

public import GroupRings
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Int.ModEq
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.GroupRings

/-! Written from tests/stdlib/group-rings.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.GroupRings.TheOneIsTheIdentity

theorem the_one_is_the_identity {G : Type*} [Group G] (u : MonoidAlgebra (ZMod 2) G) (hH2 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) (hH3 : u = (1 : MonoidAlgebra (ZMod 2) G)) :
    u = LeanBridges.GroupRings.element (1 : G) := by
  -- 1. thm:ring-one
  have s1a : (1 : MonoidAlgebra (ZMod 2) G) ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G)) := by exact (Parley.Items.Stdlib.GroupRings.thm_ring_one_1 (G := G))
  have s1b : (1 : MonoidAlgebra (ZMod 2) G) = LeanBridges.GroupRings.element (1 : G) := by exact (Parley.Items.Stdlib.GroupRings.thm_ring_one_2 (G := G))
  -- 2. substitute 1 = e (line 1) into H3
  exact Eq.subst (motive := (fun t : MonoidAlgebra (ZMod 2) G => u = t)) s1b hH3

end Parley.Tests.Stdlib.GroupRings.TheOneIsTheIdentity
