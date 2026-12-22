module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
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
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Parley.Items.Tests.Elaborator.APhraseWhoseSlotsCommute

/-! Written from tests/elaborator/a-phrase-whose-slots-commute.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.APhraseWhoseSlotsCommute.AsFarUnfoldedTheOtherWayRound

theorem as_far_unfolded_the_other_way_round (A : ℂ) (B : ℂ) (M : ℂ) (hH4 : dist A M = dist B M) :
    dist B M = dist A M := by
  -- 1. D2, from H4
  exact hH4.symm

end Parley.Tests.Elaborator.APhraseWhoseSlotsCommute.AsFarUnfoldedTheOtherWayRound
