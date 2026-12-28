module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/a-phrase-about-a-group.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.APhraseAboutAGroup

theorem def_torsion_free {P : Type*} [Group P] :
    (∀ g ∈ (Set.univ : Set P), ∀ n : ℤ, 0 < n → g ^ n = (1 : P) → g = (1 : P)) ↔ (∀ g ∈ (Set.univ : Set P), ∀ n : ℤ, 0 < n → g ^ n = (1 : P) → g = (1 : P)) :=
  Iff.rfl

theorem def_trivial {P : Type*} [Group P] :
    (∀ g ∈ (Set.univ : Set P), g = (1 : P)) ↔ (∀ g ∈ (Set.univ : Set P), g = (1 : P)) :=
  Iff.rfl

end Parley.Items.Tests.Elaborator.APhraseAboutAGroup
