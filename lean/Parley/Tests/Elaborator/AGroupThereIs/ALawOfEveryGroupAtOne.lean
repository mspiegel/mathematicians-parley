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

/-! Written from tests/elaborator/a-group-there-is.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AGroupThereIs.ALawOfEveryGroupAtOne

theorem a_law_of_every_group_at_one.{u} {G : Type u} [Group G] (hH2 : ∀ K : Type u, ∀ _ : Group K, ∀ k ∈ (Set.univ : Set K), k * (1 : K) = k) (g : G) (hH3 : g ∈ (Set.univ : Set G)) :
    g * (1 : G) = g := by
  -- 1. instantiate K := G, i := e in H2, from H1
  have s1 : ∀ k ∈ (Set.univ : Set G), k * (1 : G) = k := by intro k h_k; exact (hH2 G inferInstance k h_k)
  -- 2. instantiate k := g in line 1, from H3
  exact (s1 g (Set.mem_univ _))

end Parley.Tests.Elaborator.AGroupThereIs.ALawOfEveryGroupAtOne
