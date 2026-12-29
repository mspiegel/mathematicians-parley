module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Data.Set.Defs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/a-phrase-about-a-group.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.APhraseAboutAGroup

theorem def_trivial {P : Type*} [Group P] :
    (∀ g ∈ (Set.univ : Set P), g = (1 : P)) ↔ (∀ g ∈ (Set.univ : Set P), g = (1 : P)) :=
  Iff.rfl

end Parley.Items.Tests.Elaborator.APhraseAboutAGroup
