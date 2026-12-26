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
public import Parley.Stdlib.Geometry.OnLineOther

/-! Written from corpus/stdlib/geometry.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Geometry.OffLineOther

theorem off_line_other (A : ℂ) (B : ℂ) (X : ℂ) (Y : ℂ) (O : ℂ) (hH6 : A ≠ B) (hH7 : X ≠ Y) (hH8 : Collinear ℝ {A, B, X}) (hH9 : Collinear ℝ {A, B, Y}) (hH10 : ¬ Collinear ℝ {A, B, O}) :
    ¬ Collinear ℝ {X, Y, O} := by
  -- 1. mun:on-line-ends, from H6
  have s1a : Collinear ℝ {A, B, A} := by exact (Parley.Items.Stdlib.Geometry.mun_on_line_ends_1 (A := A) (B := B) hH6)
  have s1b : Collinear ℝ {A, B, B} := by exact (Parley.Items.Stdlib.Geometry.mun_on_line_ends_2 (A := A) (B := B) hH6)
  -- 2. contradiction
  intro hS
  -- 2.1. mun:on-line-other Z := A, from H6, H7, H8, H9, 1
  have s2_1 : Collinear ℝ {X, Y, A} := by exact (Parley.Stdlib.Geometry.OnLineOther.on_line_other (A := A) (B := B) (X := X) (Y := Y) (Z := A) hH6 hH7 hH8 hH9 s1a)
  -- 2.2. mun:on-line-other Z := B, from H6, H7, H8, H9, 1
  have s2_2 : Collinear ℝ {X, Y, B} := by exact (Parley.Stdlib.Geometry.OnLineOther.on_line_other (A := A) (B := B) (X := X) (Y := Y) (Z := B) hH6 hH7 hH8 hH9 s1b)
  -- 2.3. mun:on-line-other A := X, B := Y, X := A, Y := B, Z := O, from H6, H7, S, 2.1, 2.2
  have s2_3 : Collinear ℝ {A, B, O} := by exact (Parley.Stdlib.Geometry.OnLineOther.on_line_other (A := X) (B := Y) (X := A) (Y := B) (Z := O) hH7 hH6 s2_1 s2_2 hS)
  -- 2.4. restate H10
  have s2_4 : ¬ Collinear ℝ {A, B, O} := by exact hH10
  exact s2_4 s2_3

end Parley.Stdlib.Geometry.OffLineOther
