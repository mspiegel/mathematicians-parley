module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Trigonometry

/-! Written from proofs/wiedijk/circle-area.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.CircleArea.RootAtAnAngle

lemma root_at_an_angle (r : ℝ) (hH2 : r > 0) (θ : ℝ) (hH3 : θ ∈ (Set.Ioo (0 : ℝ) Real.pi : Set ℝ)) (hH4 : r ^ 2 - (-(r * Real.cos θ)) ^ 2 ≥ 0) :
    Real.sqrt (r ^ 2 - (-(r * Real.cos θ)) ^ 2) = r * Real.sin θ := by
  -- 1. mun:sin-positive, from H3
  have s1 : 0 < Real.sin θ := by exact (Parley.Items.Stdlib.Trigonometry.mun_sin_positive (a := θ) hH3)
  -- 2. mun:product-positive x := r, y := sin(θ), from H2, 1
  have s2 : r * Real.sin θ > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_positive (x := r) (y := Real.sin θ) hH2 s1)
  -- 3. inequalities
  have s3 : r * Real.sin θ ≥ 0 := by linarith only [s2]
  set! v : ℝ := Real.sqrt (r ^ 2 - (-(r * Real.cos θ)) ^ 2) with hD1
  -- 4. def:sqrt x := r² − (−r·cos(θ))², from D1, H4
  have s4a : v ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_2 (x := r ^ 2 - (-(r * Real.cos θ)) ^ 2) hH4)
  have s4b : v ^ 2 = r ^ 2 - (-(r * Real.cos θ)) ^ 2 := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_3 (x := r ^ 2 - (-(r * Real.cos θ)) ^ 2) hH4)
  -- 5. mun:sin-cos-squares
  have s5 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := by
    have hI : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := by exact_mod_cast ((Parley.Items.Stdlib.Trigonometry.mun_sin_cos_squares (a := (θ : ℂ))))
    exact hI
  -- 6. algebra, from 5
  have s6 : r ^ 2 - (-(r * Real.cos θ)) ^ 2 = (r * Real.sin θ) ^ 2 := by linear_combination (-(r ^ 2)) * s5
  -- 7. transitivity, from 4, 6
  have s7 : v ^ 2 = (r * Real.sin θ) ^ 2 := by exact Eq.trans s4b s6
  -- 8. mun:square-equal x := v, y := r·sin(θ), from 3, 4, 7
  have s8 : v = r * Real.sin θ := by exact ((Parley.Items.Stdlib.Numbers.mun_square_equal (x := v) (y := r * Real.sin θ) s4a s3)).mp s7
  -- 9. transitivity, from D1, 8
  have r287_1 : r ^ 2 - (-(r * Real.cos θ)) ^ 2 ≥ 0 := by exact hH4
  exact Eq.trans hD1.symm s8

end Parley.Proofs.Wiedijk.CircleArea.RootAtAnAngle
