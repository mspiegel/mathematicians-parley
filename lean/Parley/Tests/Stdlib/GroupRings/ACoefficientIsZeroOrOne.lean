module

public import GroupRings
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.GroupRings

/-! Written from tests/stdlib/group-rings.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.GroupRings.ACoefficientIsZeroOrOne

theorem a_coefficient_is_zero_or_one {G : Type*} [Group G] (g : G) (hH2 : g ∈ (Set.univ : Set G)) (u : MonoidAlgebra (ZMod 2) G) (hH3 : u ∈ (Set.univ : Set (MonoidAlgebra (ZMod 2) G))) :
    LeanBridges.GroupRings.coefficient g u ∈ ({(0 : ℤ), (1 : ℤ)} : Set ℤ) := by
  -- 1. mun:coefficient-zero-or-one, from H2, H3
  exact (Parley.Items.Stdlib.GroupRings.mun_coefficient_zero_or_one (G := G) (g := g) (u := u) (Set.mem_univ _) (Set.mem_univ _))

end Parley.Tests.Stdlib.GroupRings.ACoefficientIsZeroOrOne
