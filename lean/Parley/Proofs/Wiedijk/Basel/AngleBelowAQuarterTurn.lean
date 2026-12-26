module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums
public import Parley.Items.Stdlib.Trigonometry

/-! Written from proofs/wiedijk/basel.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Basel.AngleBelowAQuarterTurn

lemma angle_below_a_quarter_turn (m : ℤ) (hH1 : 0 < m) (k : ℤ) (hH2 : k ∈ Finset.Icc (1 : ℤ) m) :
    (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1) ∈ (Set.Ioo (0 : ℝ) (Real.pi / 2) : Set ℝ) := by
  -- 1. mun:range-bounds, from H2
  have s1 : k ≤ m := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (1 : ℤ)) (b := m) (k := k) hH2)
  -- 2. inequalities
  have s2 : 2 * k ≤ 2 * m := by linarith only [s1]
  -- 3. inequalities, from 2
  have s3 : 2 * k < 2 * m + 1 := by linarith only [s2]
  -- 4. mun:pi-positive
  have s4 : Real.pi > 0 := by exact Parley.Items.Stdlib.Trigonometry.mun_pi_positive
  -- 5. inequalities, from H1
  have s5 : 2 * m + 1 > 0 := by linarith only [hH1, hH1]
  -- 6. calculation
  have s6 : k * 2 < 1 * (2 * m + 1) := by
    calc k * 2 = 2 * k := by ring1
      _ < 2 * m + 1 := s3
      _ = 1 * (2 * m + 1) := by
          refine (show 2 * m + 1 = 1 * (2 * m + 1) ↔ 2 * m + 1 = 2 * m + 1 by simp only [one_mul]).mpr ?_
          ring1
  -- 7. mun:cross-multiplied-order a := k, b := 2, c := 1, d := 2m + 1, from 5, 6
  have s7 : (k : ℚ) / (2 * (m : ℚ) + 1) < 1 / 2 := by exact ((Parley.Items.Stdlib.Numbers.mun_cross_multiplied_order (a := (k : ℚ)) (b := (2 : ℚ)) (by norm_num) (c := (1 : ℚ)) (d := 2 * (m : ℚ) + 1) (by exact_mod_cast s5))).mp (by exact_mod_cast s6)
  -- 8. mun:less-scaled x := k/(2m + 1), y := 1/2, c := π, from 4, 7
  have s8 : Real.pi * ((k : ℝ) / (2 * (m : ℝ) + 1)) < Real.pi * (1 / 2) := by exact ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := (k : ℝ) / (2 * (m : ℝ) + 1)) (y := (1 / 2 : ℝ)) (c := Real.pi) s4)).mp (show (k : ℝ) / (2 * (m : ℝ) + 1) < (1 / 2 : ℝ) by have hyp := (Rat.cast_lt (K := ℝ)).mpr s7; simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at hyp; exact hyp)
  -- 9. calculation
  have s9 : (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1) < Real.pi / 2 := by
    calc (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1) = Real.pi * ((k : ℝ) / (2 * (m : ℝ) + 1)) := by have hz1 : 2 * (m : ℝ) + 1 ≠ 0 := (by positivity); field
      _ < Real.pi * (1 / 2) := s8
      _ = Real.pi / 2 := by
          ring1
  -- 10. inequalities, from H2
  have s10 : k > 0 := by linarith only [(Finset.mem_Icc.mp hH2).1]
  -- 11. mun:product-positive x := k, y := π, from 4, 10
  have s11 : (k : ℝ) * Real.pi > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_positive (x := (k : ℝ)) (y := Real.pi) (by exact_mod_cast s10) s4)
  -- 12. mun:quotient-positive x := k·π, y := 2m + 1, from 5, 11
  have s12 : (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := (k : ℝ) * Real.pi) (y := 2 * (m : ℝ) + 1) s11 (by exact_mod_cast s5))
  -- 13. def:open-interval a := 0, b := π/2, x := k·π/(2m + 1), from 9, 12
  exact ((Parley.Items.Stdlib.Calculus.def_open_interval (x := (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) (a := (0 : ℝ)) (b := Real.pi / 2))).mpr ⟨⟨by trivial, s12⟩, s9⟩

end Parley.Proofs.Wiedijk.Basel.AngleBelowAQuarterTurn
