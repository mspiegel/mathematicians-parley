module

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
public import Parley.Items.Stdlib.Geometry

/-! Written from tests/stdlib/geometry.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Geometry.OffLineThrough

theorem off_line_through (R : ℂ) (P : ℂ) (S : ℂ) (X : ℂ) (hH5 : R ≠ P) (hH6 : R ≠ S) (hH7 : ¬ Collinear ℝ {R, P, S}) (hH8 : Collinear ℝ {R, S, X}) (hH9 : X ≠ R) :
    ¬ Collinear ℝ {R, P, X} := by
  -- 1. mun:geometry-off-line-through, from H5, H6, H7, H8, H9
  exact (Parley.Items.Stdlib.Geometry.mun_off_line_through (P := P) (R := R) (S := S) (X := X) hH5 hH6 hH7 hH8 hH9)

end Parley.Tests.Stdlib.Geometry.OffLineThrough
