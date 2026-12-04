module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Parley.Items.Stdlib.Geometry
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/stdlib/geometry.proof by parley build lean. -/

public section

namespace Parley.Tests.Stdlib.Geometry.DistanceByCoordinates

theorem distance_by_coordinates (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ) :
    dist (Complex.mk a b) (Complex.mk c d) = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  -- 1. mun:square-nonneg
  have s1 : (a - c) ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := a - c))
  -- 2. mun:square-nonneg
  have s2 : (b - d) ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := b - d))
  -- 3. mun:geometry-distance-by-coordinates
  have r564_1 : (a - c) ^ 2 + (b - d) ^ 2 ≥ 0 := by linarith only [s1, s2]
  exact (Parley.Items.Stdlib.Geometry.mun_distance_by_coordinates (a := a) (b := b) (c := c) (d := d))

end Parley.Tests.Stdlib.Geometry.DistanceByCoordinates
