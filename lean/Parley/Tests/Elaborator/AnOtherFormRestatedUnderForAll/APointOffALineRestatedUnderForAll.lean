module

public import Geometry
public import Mathlib.Analysis.CStarAlgebra.Classes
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
public import Mathlib.Data.Set.Defs
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/an-other-form-restated-under-for-all.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AnOtherFormRestatedUnderForAll.APointOffALineRestatedUnderForAll

theorem a_point_off_a_line_restated_under_for_all (A : ℂ) (B : ℂ) (C : ℂ) (D : ℂ) (hH5 : A ≠ B) (hH6 : C ≠ D) (hH7 : ∀ P ∈ LeanBridges.Geometry.line C D, ¬ P ∈ LeanBridges.Geometry.line A B) :
    (∀ P ∈ LeanBridges.Geometry.line C D, ¬ Collinear ℝ {A, B, P}) := by
  -- 1. restate H7
  exact hH7

end Parley.Tests.Elaborator.AnOtherFormRestatedUnderForAll.APointOffALineRestatedUnderForAll
