module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.Complex.Trigonometric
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
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Trigonometry

/-! Written from proofs/wiedijk/circle-area.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.CircleArea.ChordWithin

lemma chord_within (r : ℝ) (hH2 : r > 0) (θ : ℝ) :
    -(r * Real.cos θ) ∈ (Set.Icc (-r) r : Set ℝ) := by
  -- 1. mun:cos-bounded a := θ
  have s1a : -1 ≤ Real.cos θ := by exact (Parley.Items.Stdlib.Trigonometry.mun_cos_bounded_1 (a := θ))
  have s1b : Real.cos θ ≤ 1 := by exact (Parley.Items.Stdlib.Trigonometry.mun_cos_bounded_2 (a := θ))
  -- 2. mun:multiply-le x := cos(θ), y := 1, c := r, from H2, 1
  have s2 : r * Real.cos θ ≤ r * 1 := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le (x := Real.cos θ) (y := (1 : ℝ)) (c := r) s1b hH2)
  -- 3. mun:multiply-le x := −1, y := cos(θ), c := r, from H2, 1
  have s3 : r * -1 ≤ r * Real.cos θ := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le (x := (-1 : ℝ)) (y := Real.cos θ) (c := r) s1a hH2)
  -- 4. inequalities
  have s4 : -r ≤ -(r * Real.cos θ) := by linarith only [(show r * Real.cos θ ≤ r by simpa only [mul_one] using s2)]
  -- 5. inequalities
  have s5 : -(r * Real.cos θ) ≤ r := by linarith only [s3]
  -- 6. def:interval a := −r, b := r, x := −r·cos(θ), from 4, 5
  exact ((Parley.Items.Stdlib.Calculus.def_interval (x := -(r * Real.cos θ)) (a := -r) (b := r))).mpr ⟨⟨by trivial, s4⟩, s5⟩

end Parley.Proofs.Wiedijk.CircleArea.ChordWithin
