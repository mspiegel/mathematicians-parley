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
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! Written from tests/elaborator/a-phrase-whose-slots-commute.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.APhraseWhoseSlotsCommute

theorem def_near_or_between (A : ℂ) (B : ℂ) (M : ℂ) :
    Sbtw ℝ A M B ∨ dist A M = dist M B ↔ Sbtw ℝ A M B ∨ dist A M = dist M B :=
  Iff.rfl

theorem def_as_far (A : ℂ) (B : ℂ) (M : ℂ) :
    dist A M = dist B M ↔ dist A M = dist B M :=
  Iff.rfl

end Parley.Items.Tests.Elaborator.APhraseWhoseSlotsCommute
