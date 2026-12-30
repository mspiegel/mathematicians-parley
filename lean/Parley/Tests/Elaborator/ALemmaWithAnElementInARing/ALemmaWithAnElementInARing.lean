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
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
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
public import Parley.Tests.Elaborator.ALemmaWithAnElementInARing.AnElementMovedOver

/-! Written from tests/elaborator/a-lemma-with-an-element-in-a-ring.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ALemmaWithAnElementInARing.ALemmaWithAnElementInARing

theorem a_lemma_with_an_element_in_a_ring {G : Type*} [Group G] (g : G) (hH2 : g ∈ (Set.univ : Set G)) (p : MonoidAlgebra (ZMod 2) G) (hH3 : p ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) (q : MonoidAlgebra (ZMod 2) G) (hH4 : q ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) (hH5 : p + LeanBridges.GroupRings.element g = q) :
    p = q + LeanBridges.GroupRings.element g := by
  -- 1. lem:an-element-moved-over u := p, v := q, w := g, from H2, H3, H4, H5
  exact (Parley.Tests.Elaborator.ALemmaWithAnElementInARing.AnElementMovedOver.an_element_moved_over (G := G) (u := p) (Set.mem_univ _) (v := q) (Set.mem_univ _) (w := g) (Set.mem_univ _) hH5)

end Parley.Tests.Elaborator.ALemmaWithAnElementInARing.ALemmaWithAnElementInARing
