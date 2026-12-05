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
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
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
public import Mathlib.Tactic.Ring.RingNF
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

namespace Parley.Proofs.Wiedijk.Leibniz.IntegralBounds

theorem integral_bounds (n : ℤ) (hH1 : 0 ≤ n) :
    True ∧ (∫ t in 0..1, (t ^ (2 * n).toNat / (1 + t ^ 2) : ℝ)) ≥ 0 ∧ (∫ t in 0..1, (t ^ (2 * n).toNat / (1 + t ^ 2) : ℝ)) ≤ 1 / (2 * (n : ℝ) + 1) := by
  -- 1. mun:interval-real
  have s1 : (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := (0 : ℝ)) (b := (1 : ℝ)))
  -- 2. proof
  have s2 : ∀ x : ℝ, 1 + x ^ 2 > 0 := by
    intro x
    -- 2.1. mun:square-nonneg
    have s2_1 : x ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := x))
    -- 2.2. inequalities, from 2.1
    linarith only [s2_1]
  set f : ℝ → ℝ := fun x : ℝ => x ^ (2 * n).toNat with hD1
  have r611_1 : ∀ x : ℝ, 1 + x ^ 2 > 0 := by exact s2
  set g : ℝ → ℝ := fun x : ℝ => x ^ (2 * n).toNat / (1 + x ^ 2) with hD2
  -- 3. D1
  have s3 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), f x = x ^ (2 * n).toNat := by simp (disch := omega) only [hD1, implies_true]
  -- 4. D2
  have r618_1 : ∀ x : ℝ, 1 + x ^ 2 > 0 := by exact s2
  have s4 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), g x = x ^ (2 * n).toNat / (1 + x ^ 2) := by simp (disch := omega) only [hD2, implies_true]
  -- 5. membership, from D1
  have s5 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), True := by intro x h_x; exact by trivial
  -- 6. proof
  have s6 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), True := by
    intro x hK2
    -- 6.1. membership, from D2, K2
    have r629_1 : 1 + x ^ 2 > 0 := s2 x
    exact trivial
  -- 7. mun:function-into, from 5
  have s7 : Set.MapsTo f (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := f) (X := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 8. mun:function-into, from 6
  have s8 : Set.MapsTo g (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := g) (X := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 9. thm:continuous-power D := [0, 1], n := 2n, from 1, 3, 7
  have s9 : ContinuousOn f (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.thm_continuous_power (g := f) (D := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) s1 (n := 2 * n) (mul_nonneg (by norm_num) (hH1)) s3)
  -- 10. thm:integrand-continuous, from 4, 8
  have s10 : ContinuousOn g (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := by exact (Parley.Proofs.Wiedijk.Leibniz.IntegrandContinuous.integrand_continuous (n := n) hH1 (g := g) (Set.mapsTo_univ _ _) s4)
  -- 11. proof
  have s11 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), g x ≥ 0 := by
    intro x hK3
    -- 11.1. def:interval a := 0, b := 1, from K3
    have s11_1 : x ≥ 0 := by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := x) (a := (0 : ℝ)) (b := (1 : ℝ)))).mp hK3).1.2
    -- 11.2. mun:power-nonneg a := x, m := 2n, from 11.1
    have s11_2 : x ^ (2 * n).toNat ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_power_nonneg (a := x) (m := 2 * n) (mul_nonneg (by norm_num) (hH1)) s11_1)
    -- 11.3. mun:square-nonneg
    have s11_3 : x ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := x))
    -- 11.4. inequalities, from 11.3
    have s11_4 : 1 + x ^ 2 > 0 := by linarith only [s11_3]
    -- 11.5. mun:quotient-nonneg x := x^(2n), y := 1 + x², from 11.2, 11.4
    have s11_5 : x ^ (2 * n).toNat / (1 + x ^ 2) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_nonneg (x := x ^ (2 * n).toNat) (y := 1 + x ^ 2) s11_2 s11_4)
    -- 11.6. D2, from K3
    have r666_1 : 1 + x ^ 2 > 0 := by exact s11_4
    have s11_6 : g x = x ^ (2 * n).toNat / (1 + x ^ 2) := by simp (disch := omega) only [hD2]
    -- 11.7. transitivity, from 11.6, 11.5
    have r670_1 : 1 + x ^ 2 ≠ 0 := ne_of_gt (by linarith only [s11_4])
    exact LE.le.trans_eq s11_5 s11_6.symm
  -- 12. proof
  have s12 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), g x ≤ f x := by
    intro x hK4
    -- 12.1. def:interval a := 0, b := 1, from K4
    have s12_1 : x ≥ 0 := by exact (((Parley.Items.Stdlib.Calculus.def_interval (x := x) (a := (0 : ℝ)) (b := (1 : ℝ)))).mp hK4).1.2
    -- 12.2. mun:power-nonneg a := x, m := 2n, from 12.1
    have s12_2 : x ^ (2 * n).toNat ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_power_nonneg (a := x) (m := 2 * n) (mul_nonneg (by norm_num) (hH1)) s12_1)
    -- 12.3. mun:square-nonneg
    have s12_3 : x ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := x))
    -- 12.4. inequalities, from 12.3
    have s12_4 : 1 ≤ 1 + x ^ 2 := by linarith only [s12_3]
    -- 12.5. inequalities, from 12.3
    have s12_5 : 1 + x ^ 2 > 0 := by linarith only [s12_3]
    -- 12.6. mun:quotients-compared x := x^(2n), y := 1 + x², z := x^(2n), w := 1, from 12.2, 12.4
    have r693_1 : 1 + x ^ 2 > 0 := by exact s12_5
    have r693_2 : x ^ (2 * n).toNat ≤ x ^ (2 * n).toNat := by linarith
    have r693_3 : (0 : ℤ) < 1 := by norm_num
    have s12_6 : x ^ (2 * n).toNat / (1 + x ^ 2) ≤ x ^ (2 * n).toNat / 1 := by exact (Parley.Items.Stdlib.Numbers.mun_quotients_compared (x := x ^ (2 * n).toNat) (y := 1 + x ^ 2) (z := x ^ (2 * n).toNat) (w := (1 : ℝ)) s12_2 r693_2 (by norm_num) s12_4)
    -- 12.7. D2, from K4
    have r699_1 : 1 + x ^ 2 > 0 := by exact s12_5
    have s12_7 : g x = x ^ (2 * n).toNat / (1 + x ^ 2) := by simp (disch := omega) only [hD2]
    -- 12.8. algebra, from D1, K4
    have s12_8 : x ^ (2 * n).toNat / 1 = f x := by
      simp only [hD1] at ⊢
      ring_nf
    -- 12.9. transitivity, from 12.7, 12.6, 12.8
    have r706_1 : 1 + x ^ 2 ≠ 0 := ne_of_gt (by linarith only [s12_5])
    exact LE.le.trans_eq (Eq.trans_le s12_7 s12_6) s12_8
  -- 13. arithmetic
  have s13 : (0 : ℤ) < 1 := by norm_num
  -- 14. thm:integral-nonneg a := 0, b := 1, f := g, from 8, 10, 11, 13
  have s14 : (∫ t in 0..1, (g t : ℝ)) ≥ 0 := by exact (Parley.Items.Stdlib.Calculus.thm_integral_nonneg (f := g) (a := (0 : ℝ)) (b := (1 : ℝ)) (by norm_num) s11 s10)
  -- 15. thm:integral-order a := 0, b := 1, f := g, g := f, from 7, 8, 9, 10, 12, 13
  have s15 : (∫ t in 0..1, (g t : ℝ)) ≤ (∫ t in 0..1, (f t : ℝ)) := by exact (Parley.Items.Stdlib.Calculus.thm_integral_order (f := g) (g := f) (a := (0 : ℝ)) (b := (1 : ℝ)) (by norm_num) s12 s10 s9)
  -- 16. thm:power-integral m := 2n
  have r719_1 : 0 < 2 * n + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := 2 * n) (mul_nonneg (by norm_num) (hH1)))
  have s16 : (∫ t in 0..1, (t ^ (2 * n).toNat : ℝ)) = 1 / (2 * (n : ℝ) + 1) := by
    have hI : (∫ t in 0..1, (t ^ (2 * n).toNat : ℝ)) = 1 / (2 * (n : ℝ) + 1) := by (have h := ((Parley.Proofs.Wiedijk.Leibniz.PowerIntegral.power_integral (m := 2 * n) (mul_nonneg (by norm_num) (hH1)))); push_cast at h ⊢; exact h)
    exact hI
  -- 17. D1
  have s17 : (∫ t in 0..1, (f t : ℝ)) = (∫ t in 0..1, (t ^ (2 * n).toNat : ℝ)) := by simp (disch := omega) only [hD1]
  -- 18. D0, from D2
  have s18 : (∫ t in 0..1, (t ^ (2 * n).toNat / (1 + t ^ 2) : ℝ)) = (∫ t in 0..1, (g t : ℝ)) := by simp (disch := omega) only [hD2]
  -- 19. def:interval a := 0, b := 1, x := 1
  have r729_1 : (0 : ℤ) ≤ 1 := by norm_num
  have r729_2 : (1 : ℤ) ≤ 1 := by norm_num
  have s19 : (1 : ℝ) ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := (1 : ℝ)) (a := (0 : ℝ)) (b := (1 : ℝ)))).mpr ⟨⟨by trivial, by norm_num⟩, by norm_num⟩
  -- 20. mun:integral-real a := 0, b := 1, f := g, x := 1, from 8, 10, 13, 19
  -- 21. substitute J(n) = ∫(0 to 1) g(t) dt (line 18) into line 20
  -- 22. transitivity, from 18, 14
  have s22 : (∫ t in 0..1, (t ^ (2 * n).toNat / (1 + t ^ 2) : ℝ)) ≥ 0 := by exact LE.le.trans_eq s14 s18.symm
  -- 23. transitivity, from 18, 15, 17, 16
  have r744_2 : 0 < 2 * n + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := 2 * n) (mul_nonneg (by norm_num) (hH1)))
  have s23 : (∫ t in 0..1, (t ^ (2 * n).toNat / (1 + t ^ 2) : ℝ)) ≤ 1 / (2 * (n : ℝ) + 1) := by exact LE.le.trans_eq (LE.le.trans_eq (Eq.trans_le s18 s15) s17) s16
  -- 24. join 21, 22, 23
  have s24a : (∫ t in 0..1, (t ^ (2 * n).toNat / (1 + t ^ 2) : ℝ)) ≥ 0 := s22
  have s24b : (∫ t in 0..1, (t ^ (2 * n).toNat / (1 + t ^ 2) : ℝ)) ≤ 1 / (2 * (n : ℝ) + 1) := s23
  exact ⟨trivial, s24a, s24b⟩

end Parley.Proofs.Wiedijk.Leibniz.IntegralBounds
