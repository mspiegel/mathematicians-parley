module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Order.Defs.Lattice
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/a-phrase-within-a-phrase.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.APhraseWithinAPhrase

theorem def_between {K : Type*} [CommRing K] [IsDomain K] [LinearOrder K] [IsStrictOrderedRing K] (a : K) (b : K) (c : K) :
    b < a ∧ a < c ↔ b < a ∧ a < c :=
  Iff.rfl

theorem def_gap (a : ℝ) (b : ℝ) (c : ℝ) :
    (b < a ∧ a < c) ∧ (∃ k : ℤ, a = 2 * (k : ℝ)) ↔ (b < a ∧ a < c) ∧ (∃ k : ℤ, a = 2 * (k : ℝ)) :=
  Iff.rfl

end Parley.Items.Tests.Elaborator.APhraseWithinAPhrase
