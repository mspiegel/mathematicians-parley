module

public import Geometry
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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Geometry

/-! Written from tests/stdlib/geometry.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Geometry.Parallel

theorem parallel (A : ℂ) (B : ℂ) (C : ℂ) (D : ℂ) (hH5 : A ≠ B) (hH6 : C ≠ D) (hH7 : Complex.im ((B - A) / (D - C)) = 0) :
    (LeanBridges.Geometry.line A B = LeanBridges.Geometry.line C D ∨ ¬ (∃ X ∈ (Set.univ : Set ℂ), Collinear ℝ {A, B, X} ∧ Collinear ℝ {C, D, X})) := by
  -- 1. def:geometry-parallel, from H5, H6, H7
  exact ((Parley.Items.Stdlib.Geometry.def_parallel (A := A) (B := B) (C := C) (D := D) hH5 hH6)).mp hH7

end Parley.Tests.Stdlib.Geometry.Parallel
