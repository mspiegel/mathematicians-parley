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
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/ring-identities/identities.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.RingIdentities.Identities.ACalculationThatEndsInOne

theorem a_calculation_that_ends_in_one {G : Type*} [Group G] (u : MonoidAlgebra (ZMod 2) G) (hH2 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) (v : MonoidAlgebra (ZMod 2) G) (hH3 : v ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) (hH4 : u * v = (1 : MonoidAlgebra (ZMod 2) G)) :
    u * v + (0 : MonoidAlgebra (ZMod 2) G) = (1 : MonoidAlgebra (ZMod 2) G) := by
  -- 1. calculation
  calc u * v + (0 : MonoidAlgebra (ZMod 2) G) = u * v := by ring_words []
    _ = (1 : MonoidAlgebra (ZMod 2) G) := hH4

end Parley.Tests.Elaborator.RingIdentities.Identities.ACalculationThatEndsInOne
