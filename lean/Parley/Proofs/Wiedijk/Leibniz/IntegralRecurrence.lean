module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Wiedijk.Leibniz.IntegrandContinuous
public import Parley.Proofs.Wiedijk.Leibniz.PowerIntegral

/-! Written from proofs/wiedijk/leibniz.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Leibniz.IntegralRecurrence

theorem integral_recurrence (n : ℤ) (hH1 : 0 ≤ n) :
    (∫ t in 0..1, (t ^ (2 * (n + 1)).toNat / (1 + t ^ 2) : ℝ)) = 1 / (2 * (n : ℝ) + 1) - (∫ t in 0..1, (t ^ (2 * n).toNat / (1 + t ^ 2) : ℝ)) := by
  set f : ℝ → ℝ := fun x : ℝ => x ^ (2 * n).toNat with hD1
  set g : ℝ → ℝ := fun x : ℝ => x ^ (2 * n).toNat / (1 + x ^ 2) with hD2
  set h : ℝ → ℝ := fun x : ℝ => x ^ (2 * (n + 1)).toNat / (1 + x ^ 2) with hD3
  -- 1. proof
  have s1 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), h x = f x - g x := by
    intro x hK1
    -- 1.1. algebra
    have s1_1 : 2 * (n + 1) = 2 * n + 2 := by ring1
    -- 1.2. calculation
    have s1_2 : x ^ (2 * (n + 1)).toNat = x ^ (2 * n).toNat * x ^ 2 := by
      calc x ^ (2 * (n + 1)).toNat = x ^ (2 * n + 2).toNat := congrArg (fun t : ℤ => x ^ t.toNat) s1_1
        _ = x ^ (2 * n).toNat * x ^ 2 := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_sum (a := x) (m := 2 * n) (mul_nonneg (by norm_num) (hH1)) (n := (2 : ℤ)) (by norm_num))
    -- 1.3. mun:square-nonneg
    have s1_3 : x ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := x))
    -- 1.4. inequalities, from 1.3
    have s1_4 : 1 + x ^ 2 > 0 := by linarith only [s1_3]
    -- 1.5. D3, from K1
    have r479_1 : 1 + x ^ 2 > 0 := by exact s1_4
    have s1_5 : h x = x ^ (2 * (n + 1)).toNat / (1 + x ^ 2) := by simp (disch := omega) only [hD3]
    -- 1.6. calculation
    have r483_1 : 1 + x ^ 2 ≠ 0 := ne_of_gt (by linarith only [s1_4])
    calc h x = x ^ (2 * (n + 1)).toNat / (1 + x ^ 2) := s1_5
      _ = x ^ (2 * n).toNat - x ^ (2 * n).toNat / (1 + x ^ 2) := by have hz1 : 1 + x ^ 2 ≠ 0 := r483_1; linear_combination (norm := (field)) ((1) / ((1 + x ^ 2))) * s1_2
      _ = f x - g x := by simp only [hD1, hD2] at ⊢
  -- 2. proof
  have s2 : ∀ x : ℝ, 1 + x ^ 2 > 0 := by
    intro x
    -- 2.1. mun:square-nonneg
    have s2_1 : x ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := x))
    -- 2.2. inequalities, from 2.1
    linarith only [s2_1]
  -- 3. D1
  have s3 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), f x = x ^ (2 * n).toNat := by simp (disch := omega) only [hD1, implies_true]
  -- 4. D2
  have r503_1 : ∀ x : ℝ, 1 + x ^ 2 > 0 := by exact s2
  have s4 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), g x = x ^ (2 * n).toNat / (1 + x ^ 2) := by simp (disch := omega) only [hD2, implies_true]
  -- 5. mun:interval-real
  have s5 : (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := (0 : ℝ)) (b := (1 : ℝ)))
  -- 6. membership, from D1
  have s6 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), True := by intro x h_x; exact by trivial
  -- 7. proof
  have s7 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), True := by
    intro x hK7
    -- 7.1. membership, from D2, K7
    have r517_1 : 1 + x ^ 2 > 0 := s2 x
    exact trivial
  -- 8. proof
  have s8 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), True := by
    intro x hK8
    -- 8.1. membership, from D3, K8
    have r525_1 : 1 + x ^ 2 > 0 := s2 x
    exact trivial
  -- 9. mun:function-into, from 6
  have s9 : Set.MapsTo f (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := f) (X := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 10. mun:function-into, from 7
  have s10 : Set.MapsTo g (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := g) (X := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 11. mun:function-into, from 8
  have s11 : Set.MapsTo h (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := h) (X := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 12. thm:continuous-power D := [0, 1], n := 2n, from 3, 5, 9
  have s12 : ContinuousOn f (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.thm_continuous_power (g := f) (D := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) s5 (n := 2 * n) (mul_nonneg (by norm_num) (hH1)) s3)
  -- 13. thm:integrand-continuous, from 4, 10
  have s13 : ContinuousOn g (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := by exact (Parley.Proofs.Wiedijk.Leibniz.IntegrandContinuous.integrand_continuous (n := n) hH1 (g := g) (Set.mapsTo_univ _ _) s4)
  -- 14. arithmetic
  have s14 : (0 : ℤ) < 1 := by norm_num
  -- 15. D1
  have s15 : (∫ t in 0..1, (f t : ℝ)) = (∫ t in 0..1, (t ^ (2 * n).toNat : ℝ)) := by simp (disch := omega) only [hD1]
  -- 16. calculation
  have r553_1 : 0 < 2 * n + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := 2 * n) (mul_nonneg (by norm_num) (hH1)))
  have s16 : (∫ t in 0..1, (f t : ℝ)) = 1 / (2 * (n : ℝ) + 1) := by
    calc (∫ t in 0..1, (f t : ℝ)) = (∫ t in 0..1, (t ^ (2 * n).toNat : ℝ)) := s15
      _ = 1 / (2 * (n : ℝ) + 1) := by
          have hI : (∫ t in 0..1, (t ^ (2 * n).toNat : ℝ)) = 1 / (2 * (n : ℝ) + 1) := by (have h := ((Parley.Proofs.Wiedijk.Leibniz.PowerIntegral.power_integral (m := 2 * n) (mul_nonneg (by norm_num) (hH1)))); push_cast at h ⊢; exact h)
          exact hI
  -- 17. D0, from D3
  have s17 : (∫ t in 0..1, (t ^ (2 * (n + 1)).toNat / (1 + t ^ 2) : ℝ)) = (∫ t in 0..1, (h t : ℝ)) := by simp (disch := omega) only [hD3]
  -- 18. D0, from D2
  have s18 : (∫ t in 0..1, (t ^ (2 * n).toNat / (1 + t ^ 2) : ℝ)) = (∫ t in 0..1, (g t : ℝ)) := by simp (disch := omega) only [hD2]
  -- 19. calculation
  have r565_1 : 0 < 2 * n + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := 2 * n) (mul_nonneg (by norm_num) (hH1)))
  calc (∫ t in 0..1, (t ^ (2 * (n + 1)).toNat / (1 + t ^ 2) : ℝ)) = (∫ t in 0..1, (h t : ℝ)) := s17
    _ = (∫ t in 0..1, (f t : ℝ)) - (∫ t in 0..1, (g t : ℝ)) := by exact (Parley.Items.Stdlib.Calculus.thm_integral_difference (f := f) (g := g) (h := h) (a := (0 : ℝ)) (b := (1 : ℝ)) (by norm_num) s1 s12 s13)
    _ = 1 / (2 * (n : ℝ) + 1) - (∫ t in 0..1, (g t : ℝ)) := congrArg (fun u : ℝ => u - (∫ t in 0..1, (g t : ℝ))) s16
    _ = 1 / (2 * (n : ℝ) + 1) - (∫ t in 0..1, (t ^ (2 * n).toNat / (1 + t ^ 2) : ℝ)) := congrArg (fun u : ℝ => 1 / (2 * (n : ℝ) + 1) - u) s18.symm

end Parley.Proofs.Wiedijk.Leibniz.IntegralRecurrence
