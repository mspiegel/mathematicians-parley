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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Numbers

/-! Written from corpus/stdlib/continuity.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Continuity.ReciprocalClose

theorem reciprocal_close (b : ℝ) (ε : ℝ) (hH3 : b ≠ 0) (hH4 : ε > 0) :
    (∃ η : ℝ, η > 0 ∧ (∀ v : ℝ, v ≠ 0 ∧ abs (v - b) < η → abs (1 / v - 1 / b) < ε)) := by
  -- 1. mun:abs-positive x := b, from H3
  have s1 : abs b > 0 := by
    have hI : abs b > 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (b : ℂ)))).mp (by exact_mod_cast hH3))
    exact hI
  -- 2. inequalities
  have s2 : abs b / 2 > 0 := by linarith only [s1]
  -- 3. mun:product-positive x := ε, y := |b|, from H4, 1
  have s3 : ε * abs b > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_positive (x := ε) (y := abs b) hH4 s1)
  -- 4. mun:product-positive x := ε·|b|, y := |b|/2, from 2, 3
  have s4 : ε * abs b * (abs b / 2) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_positive (x := ε * abs b) (y := abs b / 2) s3 s2)
  set! m : ℝ := min (abs b / 2) (ε * abs b * (abs b / 2)) with hD3
  -- 5. mun:lt-min z := 0, x := |b|/2, y := ε·|b|·(|b|/2), from D3, 2, 4
  have s5 : 0 < m := ((Parley.Items.Stdlib.Numbers.mun_lt_min (z := (0 : ℝ)) (x := abs b / 2) (y := ε * abs b * (abs b / 2)))).mpr ⟨s2, s4⟩
  -- 6. proof
  have r1393_1 : b ≠ 0 := by exact hH3
  have s6 : ∀ v : ℝ, v ≠ 0 ∧ abs (v - b) < m → abs (1 / v - 1 / b) < ε := by
    intro v
    intro hC1
    -- 6.1. mun:lt-min z := |v − b|, x := |b|/2, y := ε·|b|·(|b|/2), from C1, D3
    have s6_1a : abs (v - b) < abs b / 2 := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (v - b)) (x := abs b / 2) (y := ε * abs b * (abs b / 2)))).mp hC1.2).1
    have s6_1b : abs (v - b) < ε * abs b * (abs b / 2) := by exact (((Parley.Items.Stdlib.Numbers.mun_lt_min (z := abs (v - b)) (x := abs b / 2) (y := ε * abs b * (abs b / 2)))).mp hC1.2).2
    -- 6.2. algebra
    have s6_2 : b = v + -(v - b) := by ring1
    -- 6.3. mun:abs-negative x := v − b
    have s6_3 : abs (-(v - b)) = abs (v - b) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_negative (x := v - b))
    -- 6.4. calculation
    have s6_4 : abs b ≤ abs v + abs (v - b) := by
      calc abs b = abs (v + -(v - b)) := congrArg (fun t : ℝ => abs t) s6_2
        _ ≤ abs v + abs (-(v - b)) := by exact (Parley.Items.Stdlib.Numbers.thm_triangle_inequality (a := v) (b := -(v - b)))
        _ = abs v + abs (v - b) := congrArg (fun t : ℝ => abs v + t) s6_3
    -- 6.5. inequalities
    have s6_5 : abs v + abs (v - b) < abs v + abs b / 2 := by linarith only [s6_1a]
    -- 6.6. transitivity, from 6.4, 6.5
    have s6_6 : abs b < abs v + abs b / 2 := by exact lt_of_le_of_lt s6_4 s6_5
    -- 6.7. inequalities
    have s6_7 : abs b / 2 < abs v := by linarith only [s6_6]
    -- 6.8. transitivity, from 2, 6.7
    have s6_8 : 0 < abs v := by exact lt_trans s2 s6_7
    -- 6.9. mun:less-scaled x := |b|/2, y := |v|, c := |b|, from 1, 6.7
    have s6_9 : abs b * (abs b / 2) < abs b * abs v := by exact ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := abs b / 2) (y := abs v) (c := abs b) s1)).mp s6_7
    -- 6.10. mun:less-scaled x := |b|·(|b|/2), y := |b|·|v|, c := ε, from H4, 6.9
    have s6_10 : ε * (abs b * (abs b / 2)) < ε * (abs b * abs v) := by exact ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := abs b * (abs b / 2)) (y := abs b * abs v) (c := ε) hH4)).mp s6_9
    -- 6.11. algebra
    have s6_11 : b - v = -(v - b) := by ring1
    -- 6.12. calculation
    have s6_12 : abs (b - v) < ε * (abs v * abs b) := by
      calc abs (b - v) = abs (-(v - b)) := congrArg (fun t : ℝ => abs t) s6_11
        _ = abs (v - b) := s6_3
        _ < ε * abs b * (abs b / 2) := s6_1b
        _ = ε * (abs b * (abs b / 2)) := by ring1
        _ < ε * (abs b * abs v) := s6_10
        _ = ε * (abs v * abs b) := by ring1
    -- 6.13. mun:product-positive x := |v|, y := |b|, from 1, 6.8
    have s6_13 : abs v * abs b > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_positive (x := abs v) (y := abs b) s6_8 s1)
    -- 6.14. inequalities
    have s6_14 : abs v * abs b ≠ 0 := ne_of_gt (by linarith only [s6_13])
    -- 6.15. mun:abs-product x := v, y := b
    have s6_15 : abs (v * b) = abs v * abs b := by exact (Parley.Items.Stdlib.Numbers.mun_abs_product (x := v) (y := b))
    -- 6.16. substitute
    have s6_16 : abs (v * b) > 0 := by
      have c1 : abs v * abs b = abs (v * b) := congrArg (fun t : ℝ => t) s6_15.symm
      have row1 : abs (v * b) > 0 := Eq.subst (motive := (fun t : ℝ => t > 0)) c1 s6_13
      exact row1
    -- 6.17. mun:abs-positive x := v·b, from 6.16
    have s6_17 : v * b ≠ 0 := by
      have hI : v * b ≠ 0 := by exact_mod_cast (((Parley.Items.Stdlib.Numbers.mun_abs_positive (x := (v : ℂ) * (b : ℂ)))).mpr (by exact_mod_cast s6_16))
      exact hI
    -- 6.18. inequalities
    have s6_18 : abs (v * b) ≠ 0 := ne_of_gt (by linarith only [s6_16])
    -- 6.19. algebra, from C1, H3
    have s6_19 : 1 / v - 1 / b = (b - v) / (v * b) := by have hz1 : v ≠ 0 := hC1.1; have hz2 : b ≠ 0 := hH3; field
    -- 6.20. calculation
    have r1475_1 : v ≠ 0 := by exact hC1.1
    have r1475_2 : b ≠ 0 := by exact hH3
    have r1475_3 : abs (v * b) ≠ 0 := by exact s6_18
    have s6_20 : abs (1 / v - 1 / b) = abs (b - v) / (abs v * abs b) := by
      calc abs (1 / v - 1 / b) = abs ((b - v) / (v * b)) := congrArg (fun t : ℝ => abs t) s6_19
        _ = abs (b - v) / abs (v * b) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_quotient (x := b - v) (y := v * b) s6_17)
        _ = abs (b - v) / (abs v * abs b) := congrArg (fun t : ℝ => abs (b - v) / t) s6_15
    -- 6.21. algebra, from 6.14
    have s6_21 : abs v * abs b * (abs (b - v) / (abs v * abs b)) = abs (b - v) := by have hz1 : abs v ≠ 0 := left_ne_zero_of_mul s6_14; have hz2 : abs b ≠ 0 := right_ne_zero_of_mul s6_14; field
    -- 6.22. substitute
    have r1487_1 : abs v * abs b ≠ 0 := by exact s6_14
    have s6_22 : abs v * abs b * (abs (b - v) / (abs v * abs b)) < abs v * abs b * ε := by
      have c1 : abs (b - v) = abs v * abs b * (abs (b - v) / (abs v * abs b)) := congrArg (fun t : ℝ => t) s6_21.symm
      have row1 : abs v * abs b * (abs (b - v) / (abs v * abs b)) < ε * (abs v * abs b) := Eq.subst (motive := (fun t : ℝ => t < ε * (abs v * abs b))) c1 s6_12
      have c2 : ε * (abs v * abs b) = abs v * abs b * ε := by ring1
      have row2 : abs v * abs b * (abs (b - v) / (abs v * abs b)) < abs v * abs b * ε := Eq.subst (motive := (fun t : ℝ => abs v * abs b * (abs (b - v) / (abs v * abs b)) < t)) c2 row1
      exact row2
    -- 6.23. mun:less-scaled x := |b − v|/(|v|·|b|), y := ε, c := |v|·|b|, from 6.13, 6.22
    have s6_23 : abs (b - v) / (abs v * abs b) < ε := ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := abs (b - v) / (abs v * abs b)) (y := ε) (c := abs v * abs b) s6_13)).mpr s6_22
    -- 6.24. calculation
    have r1497_1 : v ≠ 0 := by exact hC1.1
    have r1497_2 : b ≠ 0 := by exact hH3
    calc abs (1 / v - 1 / b) = abs (b - v) / (abs v * abs b) := s6_20
      _ < ε := s6_23
  -- 7. exhibit, from 5, 6
  have r1504_1 : b ≠ 0 := by exact hH3
  exact ⟨m, ⟨s5, s6⟩⟩

end Parley.Stdlib.Continuity.ReciprocalClose
