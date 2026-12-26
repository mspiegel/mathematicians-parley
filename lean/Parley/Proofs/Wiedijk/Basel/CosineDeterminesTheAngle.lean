module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Trigonometry

/-! Written from proofs/wiedijk/basel.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Basel.CosineDeterminesTheAngle

lemma cosine_determines_the_angle (x : ℝ) (hH1 : x ∈ (Set.Icc (0 : ℝ) Real.pi : Set ℝ)) (y : ℝ) (hH2 : y ∈ (Set.Icc (0 : ℝ) Real.pi : Set ℝ)) (hH3 : x < y) :
    Real.cos x ≠ Real.cos y := by
  -- 1. mun:cos-decreasing a := x, b := y, from H1, H2, H3
  have s1 : Real.cos y < Real.cos x := by exact ((Parley.Items.Stdlib.Trigonometry.mun_cos_decreasing (a := x) (b := y) hH1 hH2)).mp hH3
  -- 2. inequalities
  linarith only [s1]

end Parley.Proofs.Wiedijk.Basel.CosineDeterminesTheAngle
