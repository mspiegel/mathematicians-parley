module

public import Geometry
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.ModEq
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

namespace Parley.Tests.Stdlib.Geometry.OffLineSwap

theorem off_line_swap (R : ℂ) (P : ℂ) (Q : ℂ) (hH4 : R ≠ P) (hH5 : R ≠ Q) (hH6 : ¬ Q ∈ LeanBridges.Geometry.line R P) :
    ¬ P ∈ LeanBridges.Geometry.line R Q := by
  -- 1. mun:geometry-off-line-swap, from H4, H5, H6
  exact (Parley.Items.Stdlib.Geometry.mun_off_line_swap (P := P) (Q := Q) (R := R) hH4 hH5 hH6)

end Parley.Tests.Stdlib.Geometry.OffLineSwap
