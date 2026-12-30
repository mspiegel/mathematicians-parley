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
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/a-lemma-with-an-element-in-a-ring.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALemmaWithAnElementInARing.AnElementMovedOver

lemma an_element_moved_over {G : Type*} [Group G] (u : MonoidAlgebra (ZMod 2) G) (hH2 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) (v : MonoidAlgebra (ZMod 2) G) (hH3 : v ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) (w : G) (hH4 : w ∈ (Set.univ : Set G)) (hH5 : u + LeanBridges.GroupRings.element w = v) :
    u = v + LeanBridges.GroupRings.element w := by
  -- 1. ring algebra, from H5
  exact LeanBridges.GroupRings.used_once 1 1 hH5 (by ring_words [])

end Parley.Tests.Elaborator.ALemmaWithAnElementInARing.AnElementMovedOver
