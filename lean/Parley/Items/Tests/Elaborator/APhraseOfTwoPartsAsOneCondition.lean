module

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Defs.Lattice
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.TypeStar

/-! Written from tests/elaborator/a-phrase-of-two-parts-as-one-condition.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.APhraseOfTwoPartsAsOneCondition

theorem def_boxed {K : Type*} [CommRing K] [IsDomain K] [LinearOrder K] [IsStrictOrderedRing K] (s : K) (u : K) :
    0 ≤ s ∧ s ≤ u ↔ 0 ≤ s ∧ s ≤ u :=
  Iff.rfl

theorem def_spans (h : ℝ → ℝ) (u : ℂ) (v : ℝ) :
    ((h 0 : ℂ) = u ∧ h 1 = v) ∧ (∀ s : ℝ, h s ≤ v) ↔ ((h 0 : ℂ) = u ∧ h 1 = v) ∧ (∀ s : ℝ, h s ≤ v) :=
  Iff.rfl

end Parley.Items.Tests.Elaborator.APhraseOfTwoPartsAsOneCondition
