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

namespace Parley.Tests.Stdlib.Geometry.OppositeSidesOfLine

theorem opposite_sides_of_line (A : ℂ) (B : ℂ) (C : ℂ) (D : ℂ) (P : ℂ) (Q : ℂ) (hH7 : A ≠ B) (hH8 : C ≠ D) (hH9 : Collinear ℝ {A, B, C}) (hH10 : Collinear ℝ {A, B, D}) (hH11 : Complex.im ((P - A) / (B - A)) * Complex.im ((Q - A) / (B - A)) < 0) :
    Complex.im ((P - C) / (D - C)) * Complex.im ((Q - C) / (D - C)) < 0 := by
  -- 1. mun:geometry-opposite-sides-of-line, from H7, H8, H9, H10, H11
  exact (Parley.Items.Stdlib.Geometry.mun_opposite_sides_of_line (A := A) (B := B) (C := C) (D := D) (P := P) (Q := Q) hH7 hH8 hH9 hH10 hH11)

end Parley.Tests.Stdlib.Geometry.OppositeSidesOfLine
