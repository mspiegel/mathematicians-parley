module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.TypeStar
public import Parley.Items.Proofs.Annals.UnitConjecture

/-! Written from tests/elaborator/a-phrase-about-a-group.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.APhraseAboutAGroup.PowersInATorsionFreeGroup

theorem powers_in_a_torsion_free_group {G : Type*} [Group G] (hH2 : ∀ g ∈ (Set.univ : Set G), ∀ n : ℤ, 0 < n → g ^ n = (1 : G) → g = (1 : G)) :
    (∀ g ∈ (Set.univ : Set G), ∀ n : ℤ, 0 < n → g ^ n = (1 : G) → g = (1 : G)) := by
  -- 1. def:torsion-free, from H2
  exact hH2

end Parley.Tests.Elaborator.APhraseAboutAGroup.PowersInATorsionFreeGroup
