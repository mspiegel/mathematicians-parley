module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Numbers
public import Parley.Stdlib.Continuity.AbsProductLt

/-! Written from corpus/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Continuity.ProductClose

theorem product_close (a : ℝ) (b : ℝ) (ε : ℝ) (hH4 : ε > 0) :
    (∃ η : ℝ, η > 0 ∧ (∀ u : ℝ, ∀ v : ℝ, abs (u - a) < η ∧ abs (v - b) < η → abs (u * v - a * b) < ε)) := by
  -- 1. mun:abs-nonneg x := a
  have s1 : abs a ≥ 0 := by
    have hI : abs a ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (a : ℂ))))
    exact hI
  set! s : ℝ := abs a + 1 with hD3
  -- 2. inequalities, from D3, 1
  have s2 : s > 0 := by linarith only [s1, hD3]
  -- 3. mun:abs-nonneg x := b
  have s3 : abs b ≥ 0 := by
    have hI : abs b ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (b : ℂ))))
    exact hI
  set! t : ℝ := abs b + 1 with hD4
  -- 4. inequalities, from D4, 3
  have s4 : t > 0 := by linarith only [s3, hD4]
  -- 5. inequalities, from D4
  have s5 : abs b < t := by linarith only [hD4]
  -- 6. inequalities
  have s6 : 2 * s > 0 := by linarith only [s2]
  -- 7. inequalities
  have s7 : 2 * s ≠ 0 := ne_of_gt (by linarith only [s6])
  -- 8. mun:quotient-positive x := ε, y := 2·s, from H4, 6
  have s8 : ε / (2 * s) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := ε) (y := 2 * s) hH4 s6)
  -- 9. mun:quotient-real x := ε, y := 2·s, from 7
  -- 10. inequalities
  have s10 : 2 * t > 0 := by linarith only [s4]
  -- 11. inequalities
  have s11 : 2 * t ≠ 0 := ne_of_gt (by linarith only [s10])
  -- 12. mun:quotient-positive x := ε, y := 2·t, from H4, 10
  have s12 : ε / (2 * t) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := ε) (y := 2 * t) hH4 s10)
  -- 13. mun:quotient-real x := ε, y := 2·t, from 11
  have r666_1 : 2 * s ≠ 0 := by exact s7
  have r666_2 : 2 * t ≠ 0 := by exact s11
  set! n : ℝ := min (ε / (2 * s)) (ε / (2 * t)) with hD5
  -- 14. mun:lt-min z := 0, x := ε/(2·s), y := ε/(2·t), from D5, 8, 9, 12, 13
  have s14 : 0 < n := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := ε / (2 * s)) (y := ε / (2 * t)))).mpr ⟨s8, s12⟩
  set! m : ℝ := min 1 n with hD6
  -- 15. mun:lt-min z := 0, x := 1, y := n, from D6, 14
  have s15 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := (1 : ℝ)) (y := n))).mpr ⟨by norm_num, s14⟩
  -- 16. proof
  have s16 : ∀ u : ℝ, ∀ v : ℝ, abs (u - a) < m ∧ abs (v - b) < m → abs (u * v - a * b) < ε := by
    intro u
    intro v
    intro hC1
    -- 16.1. mun:lt-min z := |u − a|, x := 1, y := n, from C1, D6
    have s16_1a : abs (u - a) < 1 := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (u - a)) (x := (1 : ℝ)) (y := n))).mp hC1.1).1
    have s16_1b : abs (u - a) < n := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (u - a)) (x := (1 : ℝ)) (y := n))).mp hC1.1).2
    -- 16.2. mun:lt-min z := |u − a|, x := ε/(2·s), y := ε/(2·t), from D5, 7, 11, 16.1
    have s16_2a : abs (u - a) < ε / (2 * s) := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (u - a)) (x := ε / (2 * s)) (y := ε / (2 * t)))).mp s16_1b).1
    have s16_2b : abs (u - a) < ε / (2 * t) := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (u - a)) (x := ε / (2 * s)) (y := ε / (2 * t)))).mp s16_1b).2
    -- 16.3. mun:lt-min z := |v − b|, x := 1, y := n, from C1, D6
    have s16_3a : abs (v - b) < 1 := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (v - b)) (x := (1 : ℝ)) (y := n))).mp hC1.2).1
    have s16_3b : abs (v - b) < n := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (v - b)) (x := (1 : ℝ)) (y := n))).mp hC1.2).2
    -- 16.4. mun:lt-min z := |v − b|, x := ε/(2·s), y := ε/(2·t), from D5, 7, 11, 16.3
    have s16_4a : abs (v - b) < ε / (2 * s) := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (v - b)) (x := ε / (2 * s)) (y := ε / (2 * t)))).mp s16_3b).1
    have s16_4b : abs (v - b) < ε / (2 * t) := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (v - b)) (x := ε / (2 * s)) (y := ε / (2 * t)))).mp s16_3b).2
    -- 16.5. algebra
    have s16_5 : u - a + a = u := by ring1
    -- 16.6. inequalities
    have s16_6 : abs (u - a) + abs a < abs a + 1 := by linarith only [s16_1a]
    -- 16.7. calculation
    have s16_7 : abs u < s := by
      calc abs u = abs (u - a + a) := congrArg (fun w : ℝ => abs w) s16_5.symm
        _ ≤ abs (u - a) + abs a := by exact (Parley.Items.Stdlib.Numbers.thm_triangle_inequality (a := u - a) (b := a))
        _ < abs a + 1 := s16_6
        _ = s := by simp (disch := omega) only [hD3]
    -- 16.8. calculation
    have r715_1 : 2 * s ≠ 0 := by exact s7
    have s16_8 : abs (u * (v - b)) < ε / 2 := by
      calc abs (u * (v - b)) < s * (ε / (2 * s)) := by exact (Parley.Stdlib.Continuity.AbsProductLt.abs_product_lt (C := u) (u := v - b) (K := s) (d := ε / (2 * s)) s2 s16_7 s16_4a)
        _ = ε / 2 := by have hz1 : s ≠ 0 := right_ne_zero_of_mul r715_1; field
    -- 16.9. calculation
    have r721_1 : 2 * t ≠ 0 := by exact s11
    have s16_9 : abs (b * (u - a)) < ε / 2 := by
      calc abs (b * (u - a)) < t * (ε / (2 * t)) := by exact (Parley.Stdlib.Continuity.AbsProductLt.abs_product_lt (C := b) (u := u - a) (K := t) (d := ε / (2 * t)) s4 s5 s16_2b)
        _ = ε / 2 := by have hz1 : t ≠ 0 := right_ne_zero_of_mul r721_1; field
    -- 16.10. algebra
    have s16_10 : u * v - a * b = u * (v - b) + b * (u - a) := by ring1
    -- 16.11. inequalities, from 16.8, 16.9
    have s16_11 : abs (u * (v - b)) + abs (b * (u - a)) < ε / 2 + ε / 2 := by linarith only [s16_8, s16_9]
    -- 16.12. calculation
    calc abs (u * v - a * b) = abs (u * (v - b) + b * (u - a)) := congrArg (fun w : ℝ => abs w) s16_10
      _ ≤ abs (u * (v - b)) + abs (b * (u - a)) := by exact (Parley.Items.Stdlib.Numbers.thm_triangle_inequality (a := u * (v - b)) (b := b * (u - a)))
      _ < ε / 2 + ε / 2 := s16_11
      _ = ε := by ring1
  -- 17. exhibit, from 15, 16
  exact ⟨m, ⟨s15, s16⟩⟩

end Parley.Stdlib.Continuity.ProductClose
