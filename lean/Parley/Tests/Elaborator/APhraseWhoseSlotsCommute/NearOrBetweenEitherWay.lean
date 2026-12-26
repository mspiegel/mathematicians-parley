module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.RCLike.Basic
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

/-! Written from tests/elaborator/a-phrase-whose-slots-commute.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.APhraseWhoseSlotsCommute.NearOrBetweenEitherWay

theorem near_or_between_either_way (A : ℂ) (B : ℂ) (M : ℂ) (hH4 : Sbtw ℝ A M B ∨ dist A M = dist M B) :
    (Sbtw ℝ B M A ∨ dist B M = dist M A) := by
  -- 1. restate H4
  exact (by (have hyp := hH4; rw [or_congr ((by (rw [sbtw_comm (x := A) (y := M) (z := B)]) : Sbtw ℝ A M B ↔ Sbtw ℝ B M A)) ((by (rw [dist_comm A M, dist_comm M B]; exact eq_comm) : dist A M = dist M B ↔ dist B M = dist M A))] at hyp; exact hyp) : Sbtw ℝ B M A ∨ dist B M = dist M A)

end Parley.Tests.Elaborator.APhraseWhoseSlotsCommute.NearOrBetweenEitherWay
