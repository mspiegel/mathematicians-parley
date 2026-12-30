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
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Tests.Elaborator.APhraseAboutAGroup

/-! Written from tests/elaborator/a-phrase-about-a-group.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.APhraseAboutAGroup.AnElementOfATrivialGroup

theorem an_element_of_a_trivial_group {G : Type*} [Group G] (g : G) (hH2 : g ∈ (Set.univ : Set G)) (hH3 : ∀ g ∈ (Set.univ : Set G), g = (1 : G)) :
    g = (1 : G) := by
  -- 1. T2, from H3
  have s1 : ∀ h ∈ (Set.univ : Set G), h = (1 : G) := hH3
  -- 2. instantiate h := g in line 1, from H2
  exact (s1 g (Set.mem_univ _))

end Parley.Tests.Elaborator.APhraseAboutAGroup.AnElementOfATrivialGroup
