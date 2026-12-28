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
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Stdlib.Groups

/-! Written from tests/elaborator/a-block-over-every-group.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ABlockOverEveryGroup.BesideAnotherGroup

theorem beside_another_group.{u} {G : Type u} [Group G] (g : G) (hH2 : g ∈ (Set.univ : Set G)) :
    (∀ K : Type u, ∀ _ : Group K, ∀ f : G → K, Set.MapsTo f (Set.univ : Set G) (Set.univ : Set K) → f (g * (1 : G)) * (1 : K) = f g) := by
  -- 1. proof
  intro K _
  intro f hK2
  -- 1.1. axi:group-identity a := g, from H2
  have s1_1 : g * (1 : G) = g := by exact (Parley.Items.Stdlib.Groups.axi_group_identity (G := G) (a := g) (Set.mem_univ _))
  -- 1.2. axi:group-identity G := K, a := f(g), from H2, K2
  have s1_2 : f g * (1 : K) = f g := by exact (Parley.Items.Stdlib.Groups.axi_group_identity (G := K) (a := f g) (Set.mem_univ _))
  -- 1.3. substitute g = g·e (line 1.1) into line 1.2
  exact Eq.subst (motive := (fun t : G => f t * (1 : K) = f g)) s1_1.symm s1_2

end Parley.Tests.Elaborator.ABlockOverEveryGroup.BesideAnotherGroup
