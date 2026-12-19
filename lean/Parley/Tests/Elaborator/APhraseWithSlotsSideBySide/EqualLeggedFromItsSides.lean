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
public import Parley.Items.Tests.Elaborator.APhraseWithSlotsSideBySide

/-! Written from tests/elaborator/a-phrase-with-slots-side-by-side.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.APhraseWithSlotsSideBySide.EqualLeggedFromItsSides

theorem equal_legged_from_its_sides (P : ℂ) (Q : ℂ) (R : ℂ) (hH4 : dist P Q = dist P R) :
    dist P Q = dist P R := by
  -- 1. D2, from H4
  exact hH4

end Parley.Tests.Elaborator.APhraseWithSlotsSideBySide.EqualLeggedFromItsSides
