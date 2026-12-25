module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Trigonometry
public import Parley.Stdlib.Derivatives.DerivativeFromSquareBound
public import Parley.Stdlib.Numbers.AbsDifferenceSwap
public import Parley.Stdlib.Trigonometry.CosAboveParabola

/-! Written from corpus/stdlib/trigonometry.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Trigonometry.DerivativeCosAtZero

theorem derivative_cos_at_zero (f : ℝ → ℝ) (hH2 : ∀ x : ℝ, f x = Real.cos x) :
    (∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (0 - δ) (0 + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ x : ℝ, 0 < abs (x - 0) ∧ abs (x - 0) < δ → abs ((f x - f 0) / (x - 0) - 0) < ε))) := by
  -- 1. real arithmetic
  have s1 : 0 < Real.pi := by
    have hf1 : 3 < Real.pi := Real.pi_gt_three
    have hf2 : Real.pi < 4 := Real.pi_lt_four
    linarith only [hf1, hf2]
  -- 2. mun:open-interval-real a := 0 − π, b := 0 + π
  have s2 : (Set.Ioo (0 - Real.pi) (0 + Real.pi) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_real (a := 0 - Real.pi) (b := 0 + Real.pi))
  -- 3. mun:subset-self
  have s3 : (Set.univ : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_subset_self (X := (Set.univ : Set ℝ)))
  -- 4. calculation
  have s4 : f 0 = 1 := by
    calc f 0 = Real.cos (0 : ℝ) := by exact (hH2 (0 : ℝ))
      _ = 1 := by exact Parley.Items.Stdlib.Trigonometry.mun_cos_zero
  -- 5. proof
  have s5 : ∀ x : ℝ, 0 < abs (x - 0) ∧ abs (x - 0) < Real.pi → abs (f x - f 0 - 0 * (x - 0)) ≤ (x - 0) ^ 2 := by
    intro x
    intro hA1
    -- 5.1. thm:cos-above-parabola, from A1
    have s5_1 : 1 - x ^ 2 / 2 < Real.cos x := by exact (Parley.Stdlib.Trigonometry.CosAboveParabola.cos_above_parabola (x := x) (by simpa only [sub_zero] using hA1))
    -- 5.2. mun:cos-bounded a := x
    have s5_2 : Real.cos x ≤ 1 := by exact (Parley.Items.Stdlib.Trigonometry.mun_cos_bounded_2 (a := x))
    -- 5.3. inequalities
    have s5_3 : 0 ≤ 1 - Real.cos x := by linarith only [s5_2]
    -- 5.4. inequalities
    have s5_4 : 1 - Real.cos x ≤ x ^ 2 / 2 := by linarith only [s5_1]
    -- 5.5. mun:square-nonneg
    have s5_5 : x ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := x))
    -- 5.6. inequalities
    have s5_6 : x ^ 2 / 2 ≤ x ^ 2 := by linarith only [s5_5]
    -- 5.7. instantiate x := x in H2
    have s5_7 : f x = Real.cos x := by exact (hH2 x)
    -- 5.8. algebra
    have s5_8 : Real.cos x - 1 - 0 * (x - 0) = Real.cos x - 1 := by
      refine (show Real.cos x - 1 - 0 * (x - 0) = Real.cos x - 1 ↔ Real.cos x - 1 - 0 * x = Real.cos x - 1 by simp only [sub_zero]).mpr ?_
      ring1
    -- 5.9. calculation
    calc abs (f x - f 0 - 0 * (x - 0)) = abs (Real.cos x - f 0 - 0 * (x - 0)) := congrArg (fun t : ℝ => abs (t - f 0 - 0 * (x - 0))) s5_7
      _ = abs (Real.cos x - 1 - 0 * (x - 0)) := congrArg (fun t : ℝ => abs (Real.cos x - t - 0 * (x - 0))) s4
      _ = abs (Real.cos x - 1) := congrArg (fun t : ℝ => abs t) s5_8
      _ = abs (1 - Real.cos x) := by exact (Parley.Stdlib.Numbers.AbsDifferenceSwap.abs_difference_swap (x := Real.cos x) (y := (1 : ℝ)))
      _ = 1 - Real.cos x := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := 1 - Real.cos x)) s5_3
      _ ≤ x ^ 2 / 2 := s5_4
      _ ≤ (x - 0) ^ 2 := by simpa only [sub_zero] using s5_6
  -- 6. thm:derivative-from-square-bound D := ℝ, c := 0, L := 0, r := π, from 1, 2, 3, 5
  exact (Parley.Stdlib.Derivatives.DerivativeFromSquareBound.derivative_from_square_bound (D := (Set.univ : Set ℝ)) s3 (f := f) (Set.mapsTo_univ _ _) (c := (0 : ℝ)) (Set.mem_univ _) (L := (0 : ℝ)) (r := Real.pi) s1 s2 (by simpa only [Set.mem_univ, forall_const] using s5))

end Parley.Stdlib.Trigonometry.DerivativeCosAtZero
