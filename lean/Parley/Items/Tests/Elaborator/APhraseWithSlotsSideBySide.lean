module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! Written from tests/elaborator/a-phrase-with-slots-side-by-side.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.APhraseWithSlotsSideBySide

theorem def_equidistant (A : ℂ) (B : ℂ) (M : ℂ) :
    dist A M = dist M B ↔ dist A M = dist M B :=
  Iff.rfl

theorem def_equal_legged (P : ℂ) (Q : ℂ) (R : ℂ) :
    dist P Q = dist P R ↔ dist P Q = dist P R :=
  Iff.rfl

end Parley.Items.Tests.Elaborator.APhraseWithSlotsSideBySide
