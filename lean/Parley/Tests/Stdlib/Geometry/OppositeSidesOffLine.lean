module

public import Mathlib.Algebra.Order.Field.Basic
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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Geometry

/-! Written from tests/stdlib/geometry.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Geometry.OppositeSidesOffLine

theorem opposite_sides_off_line (A : ℂ) (B : ℂ) (P : ℂ) (Q : ℂ) (hH5 : Complex.im ((P - A) / (B - A)) * Complex.im ((Q - A) / (B - A)) < 0) :
    A ≠ B ∧ ¬ Collinear ℝ {A, B, P} ∧ ¬ Collinear ℝ {A, B, Q} := by
  -- 1. mun:geometry-opposite-sides-off-line, from H5
  have s1a : A ≠ B := by exact (Parley.Items.Stdlib.Geometry.mun_opposite_sides_off_line_1 (A := A) (B := B) (P := P) (Q := Q) hH5)
  have s1b : ¬ Collinear ℝ {A, B, P} := by exact (Parley.Items.Stdlib.Geometry.mun_opposite_sides_off_line_2 (A := A) (B := B) (P := P) (Q := Q) hH5)
  have s1c : ¬ Collinear ℝ {A, B, Q} := by exact (Parley.Items.Stdlib.Geometry.mun_opposite_sides_off_line_3 (A := A) (B := B) (P := P) (Q := Q) hH5)
  exact ⟨s1a, s1b, s1c⟩

end Parley.Tests.Stdlib.Geometry.OppositeSidesOffLine
