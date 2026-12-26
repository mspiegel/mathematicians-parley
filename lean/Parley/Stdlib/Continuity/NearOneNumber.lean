module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from corpus/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Continuity.NearOneNumber

theorem near_one_number (p : ℝ) (q : ℝ) (r : ℝ) (ε : ℝ) (hH5 : abs (p - r) < ε / 2) (hH6 : abs (q - r) < ε / 2) :
    abs (p - q) < ε := by
  -- 1. mun:abs-difference-lt x := p, c := r, δ := ε/2, from H5
  have s1 : r - ε / 2 < p ∧ p < r + ε / 2 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := p) (c := r) (δ := ε / 2))).mp hH5).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := p) (c := r) (δ := ε / 2))).mp hH5).2⟩
  -- 2. mun:abs-difference-lt x := q, c := r, δ := ε/2, from H6
  have s2 : r - ε / 2 < q ∧ q < r + ε / 2 := ⟨by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := q) (c := r) (δ := ε / 2))).mp hH6).1, by exact (((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := q) (c := r) (δ := ε / 2))).mp hH6).2⟩
  -- 3. inequalities
  have s3 : r + ε / 2 < q + ε := by linarith only [s2.1]
  -- 4. transitivity, from 1, 3
  have s4 : p < q + ε := by exact lt_trans s1.2 s3
  -- 5. inequalities
  have s5 : q - ε < r - ε / 2 := by linarith only [s2.2]
  -- 6. transitivity, from 1, 5
  have s6 : q - ε < p := by exact lt_trans s5 s1.1
  -- 7. mun:abs-difference-lt x := p, c := q, δ := ε, from 4, 6
  exact ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := p) (c := q) (δ := ε))).mpr ⟨s6, s4⟩

end Parley.Stdlib.Continuity.NearOneNumber
