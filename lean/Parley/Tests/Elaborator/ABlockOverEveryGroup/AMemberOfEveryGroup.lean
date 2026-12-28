module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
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
public import Parley.Items.Stdlib.Groups

/-! Written from tests/elaborator/a-block-over-every-group.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ABlockOverEveryGroup.AMemberOfEveryGroup

theorem a_member_of_every_group.{u} :
    (∀ K : Type u, ∀ _ : Group K, ∀ k ∈ (Set.univ : Set K), k * (1 : K) = k) := by
  -- the theorem. proof
  intro K _
  intro k hK2
  -- 1. axi:group-identity a := k, from K2
  exact (Parley.Items.Stdlib.Groups.axi_group_identity (G := K) (a := k) (Set.mem_univ _))

end Parley.Tests.Elaborator.ABlockOverEveryGroup.AMemberOfEveryGroup
