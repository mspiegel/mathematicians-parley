module

public import Geometry
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring

/-! Written from tests/elaborator/a-fact-restated-in-its-other-form.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.AFactRestatedInItsOtherForm.APointRestatedOffItsLine

theorem a_point_restated_off_its_line (A : ℂ) (B : ℂ) (P : ℂ) (hH4 : A ≠ B) (hH5 : ¬ P ∈ LeanBridges.Geometry.line A B) :
    ¬ P ∈ LeanBridges.Geometry.line A B := by
  -- 1. restate H5
  exact hH5

end Parley.Tests.Elaborator.AFactRestatedInItsOtherForm.APointRestatedOffItsLine
