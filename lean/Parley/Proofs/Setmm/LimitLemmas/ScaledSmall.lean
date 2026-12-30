module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Setmm.LimitLemmas.AbsNonneg
public import Parley.Proofs.Setmm.LimitLemmas.AbsPlusOnePositive

/-! Written from proofs/setmm/limit-lemmas.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.LimitLemmas.ScaledSmall

lemma scaled_small (C : ℝ) (u : ℝ) (ε : ℝ) (hH4 : ε > 0) (hH5 : abs u < ε / (2 * (abs C + 1))) :
    abs (C * u) < ε := by
  have r74_1 : abs C + 1 > 0 := by exact (Parley.Proofs.Setmm.LimitLemmas.AbsPlusOnePositive.abs_plus_one_positive (x := C))
  -- 1. thm:abs-nonneg x := C
  have s1 : abs C ≥ 0 := by exact (Parley.Proofs.Setmm.LimitLemmas.AbsNonneg.abs_nonneg (x := C))
  set! d : ℝ := abs C + 1 with hD1
  -- 2. inequalities, from D1, 1
  have s2 : d > 0 := by linarith only [s1, hD1]
  -- 3. inequalities
  have s3 : 2 * d ≠ 0 := ne_of_gt (by linarith only [s2])
  -- 4. inequalities, from D1, H5, 3
  have s4 : abs u < ε / (2 * d) := by linarith only [hH5, hD1]
  -- 5. inequalities
  have r97_1 : d ≠ 0 := ne_of_gt (by linarith only [s2])
  have s5 : abs u ≤ ε / (2 * d) := by linarith only [s4]
  -- 6. mun:multiply-le x := |u|, y := ε/(2·d), c := d, from 2, 5
  have s6 : d * abs u ≤ d * (ε / (2 * d)) := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le (x := abs u) (y := ε / (2 * d)) (c := d) s5 s2)
  -- 7. algebra
  have r106_1 : 2 * d ≠ 0 := by exact s3
  have s7 : d * (ε / (2 * d)) = ε / 2 := by have hz1 : d ≠ 0 := right_ne_zero_of_mul r106_1; field
  -- 8. algebra, from D1
  have s8 : d * abs u = abs C * abs u + abs u := by
    simp only [hD1] at ⊢
    ring1
  -- 9. thm:abs-nonneg x := u
  have s9 : abs u ≥ 0 := by exact (Parley.Proofs.Setmm.LimitLemmas.AbsNonneg.abs_nonneg (x := u))
  -- 10. inequalities
  have s10 : abs C * abs u ≤ abs C * abs u + abs u := by linarith only [s9]
  -- 11. transitivity, from 10, 8, 6, 7
  have r122_1 : d ≠ 0 := ne_of_gt (by linarith only [s2])
  have s11 : abs C * abs u ≤ ε / 2 := by exact LE.le.trans_eq (le_trans (LE.le.trans_eq s10 s8.symm) s6) s7
  -- 12. mun:abs-product x := C, y := u
  have s12 : abs (C * u) = abs C * abs u := by exact (Parley.Items.Stdlib.Numbers.mun_abs_product (x := C) (y := u))
  -- 13. inequalities
  have s13 : ε / 2 < ε := by linarith only [hH4]
  -- 14. transitivity, from 12, 11, 13
  exact lt_of_le_of_lt (Eq.trans_le s12 s11) s13

end Parley.Proofs.Setmm.LimitLemmas.ScaledSmall
