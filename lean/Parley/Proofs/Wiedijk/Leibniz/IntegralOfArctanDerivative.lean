module

public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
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
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sets
public import Parley.Items.Stdlib.Trigonometry
public import Parley.Proofs.Wiedijk.FundamentalCalculus.FundamentalCalculus
public import Parley.Proofs.Wiedijk.Leibniz.IntegrandContinuous

/-! Written from proofs/wiedijk/leibniz.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Leibniz.IntegralOfArctanDerivative

theorem integral_of_arctan_derivative :
    (∫ t in 0..1, (t ^ (2 * 0) / (1 + t ^ 2) : ℝ)) = Real.pi / 4 := by
  -- 1. mun:interval-real
  have s1 : (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := (0 : ℝ)) (b := (1 : ℝ)))
  -- 2. proof
  have s2 : ∀ x : ℝ, 1 + x ^ 2 > 0 := by
    intro x
    -- 2.1. mun:square-nonneg
    have s2_1 : x ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := x))
    -- 2.2. inequalities, from 2.1
    linarith only [s2_1]
  have r333_1 : ∀ x : ℝ, 1 + x ^ 2 > 0 := by exact s2
  set g : ℝ → ℝ := fun x : ℝ => x ^ (2 * 0) / (1 + x ^ 2) with hD1
  set F : ℝ → ℝ := fun x : ℝ => Real.arctan x with hD2
  -- 3. D1
  have r339_1 : ∀ x : ℝ, 1 + x ^ 2 > 0 := by exact s2
  have s3 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), g x = x ^ (2 * 0) / (1 + x ^ 2) := by simp (disch := omega) only [hD1, implies_true]
  -- 4. D2
  have s4 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), F x = Real.arctan x := by simp (disch := omega) only [hD2, implies_true]
  -- 5. mun:arctan-real, from D2
  have s5 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), True := by intro x h_x; (trivial)
  -- 6. mun:function-into, from 5
  have s6 : Set.MapsTo F (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := F) (X := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 7. proof
  have s7 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), True := by
    intro x hK2
    -- 7.1. mun:square-nonneg
    have s7_1 : x ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := x))
    -- 7.2. membership, from D1, K2
    have r360_1 : 1 + x ^ 2 > 0 := by linarith only [s7_1]
    exact trivial
  -- 8. mun:function-into, from 7
  have s8 : Set.MapsTo g (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := g) (X := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 9. thm:integrand-continuous n := 0, from 3, 8
  have s9 : ContinuousOn g (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := by exact (Parley.Proofs.Wiedijk.Leibniz.IntegrandContinuous.integrand_continuous (n := (0 : ℤ)) (by norm_num) (g := g) (Set.mapsTo_univ _ _) (by simpa only [Int.cast_zero, Int.reduceMul, Int.reduceToNat, Nat.reduceMul] using s3))
  -- 10. thm:continuous-arctan D := [0, 1], from 1, 4, 6
  have s10 : ContinuousOn F (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := by exact (Parley.Items.Stdlib.Trigonometry.thm_continuous_arctan (g := F) (D := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) s1 s4)
  -- 11. thm:derivative-arctan D := [0, 1], U := (0, 1), from 1, 4, 6
  have r374_1 : (Set.Ioo (0 : ℝ) (1 : ℝ) : Set ℝ) ⊆ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_within_closed (a := (0 : ℝ)) (b := (1 : ℝ)))
  have r374_2 : IsOpen (Set.Ioo (0 : ℝ) (1 : ℝ) : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_open (a := (0 : ℝ)) (b := (1 : ℝ)))
  have s11 : ∀ x ∈ (Set.Ioo (0 : ℝ) (1 : ℝ) : Set ℝ), (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) ∈ nhds x ∧ DifferentiableAt ℝ F x := by exact (Parley.Items.Stdlib.Trigonometry.thm_derivative_arctan_1 (g := F) (D := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) (U := (Set.Ioo (0 : ℝ) (1 : ℝ) : Set ℝ)) s1 r374_1 r374_2 s4)
  -- 12. thm:derivative-arctan D := [0, 1], U := (0, 1), from 1, 4, 6
  have r379_1 : (Set.Ioo (0 : ℝ) (1 : ℝ) : Set ℝ) ⊆ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_within_closed (a := (0 : ℝ)) (b := (1 : ℝ)))
  have r379_2 : IsOpen (Set.Ioo (0 : ℝ) (1 : ℝ) : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_interval_open (a := (0 : ℝ)) (b := (1 : ℝ)))
  have r379_3 : ∀ x : ℝ, 1 + x ^ 2 > 0 := by exact s2
  have s12 : ∀ x ∈ (Set.Ioo (0 : ℝ) (1 : ℝ) : Set ℝ), (deriv F) x = 1 / (1 + x ^ 2) := by exact (Parley.Items.Stdlib.Trigonometry.thm_derivative_arctan_2 (g := F) (D := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) (U := (Set.Ioo (0 : ℝ) (1 : ℝ) : Set ℝ)) s1 r379_1 r379_2 s4)
  -- 13. proof
  have s13 : ∀ x ∈ (Set.Ioo (0 : ℝ) (1 : ℝ) : Set ℝ), (deriv F) x = g x := by
    intro x hK3
    -- 13.1. mun:in-subset, from K3
    have r389_1 : (Set.Ioo (0 : ℝ) (1 : ℝ) : Set ℝ) ⊆ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_open_within_closed (a := (0 : ℝ)) (b := (1 : ℝ)))
    have s13_1 : x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := by exact (Parley.Items.Stdlib.Sets.mun_in_subset (X := (Set.Ioo (0 : ℝ) (1 : ℝ) : Set ℝ)) (Y := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) (u := x) r389_1 hK3)
    -- 13.2. calculation
    have s13_2 : x ^ (2 * 0) = 1 := by
      calc x ^ (2 * 0) = x ^ 0 := by norm_num
        _ = 1 := by ring1
    -- 13.3. D1, from 13.1
    have r398_1 : 1 + x ^ 2 > 0 := s2 x
    have s13_3 : g x = x ^ (2 * 0) / (1 + x ^ 2) := by simp (disch := omega) only [hD1]
    -- 13.4. calculation
    have r402_1 : 1 + x ^ 2 > 0 := s2 x
    have r402_2 : x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := by exact s13_1
    calc (deriv F) x = 1 / (1 + x ^ 2) := (s12 x hK3)
      _ = x ^ (2 * 0) / (1 + x ^ 2) := congrArg (fun t : ℝ => t / (1 + x ^ 2)) s13_2.symm
      _ = g x := s13_3.symm
  -- 14. arithmetic
  have s14 : (0 : ℤ) < 1 := by norm_num
  -- 15. def:interval a := 0, b := 1, x := 0
  have r413_1 : (0 : ℤ) ≤ 0 := by norm_num
  have r413_2 : (0 : ℤ) ≤ 1 := by norm_num
  have s15 : (0 : ℝ) ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := (0 : ℝ)) (a := (0 : ℝ)) (b := (1 : ℝ)))).mpr ⟨⟨by trivial, by norm_num⟩, by norm_num⟩
  -- 16. def:interval a := 0, b := 1, x := 1
  have r418_1 : (0 : ℤ) ≤ 1 := by norm_num
  have r418_2 : (1 : ℤ) ≤ 1 := by norm_num
  have s16 : (1 : ℝ) ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := ((Parley.Items.Stdlib.Calculus.def_interval (x := (1 : ℝ)) (a := (0 : ℝ)) (b := (1 : ℝ)))).mpr ⟨⟨by trivial, by norm_num⟩, by norm_num⟩
  -- 17. mun:arctan-values
  have s17a : Real.arctan (0 : ℝ) = 0 := by exact Parley.Items.Stdlib.Trigonometry.mun_arctan_values_1
  have s17b : Real.arctan (1 : ℝ) = Real.pi / 4 := by exact Parley.Items.Stdlib.Trigonometry.mun_arctan_values_2
  -- 18. D2, from 16
  have s18 : F 1 = Real.arctan (1 : ℝ) := by simp (disch := omega) only [hD2]
  -- 19. D2, from 15
  have s19 : F 0 = Real.arctan (0 : ℝ) := by simp (disch := omega) only [hD2]
  -- 20. calculation
  have s20 : F 1 = Real.pi / 4 := by
    calc F 1 = Real.arctan (1 : ℝ) := s18
      _ = Real.pi / 4 := s17b
  -- 21. calculation
  have s21 : F 0 = 0 := by
    calc F 0 = Real.arctan (0 : ℝ) := s19
      _ = 0 := s17a
  -- 22. D0, from D1
  have s22 : (∫ t in 0..1, (t ^ (2 * 0) / (1 + t ^ 2) : ℝ)) = (∫ t in 0..1, (g t : ℝ)) := by simp (disch := omega) only [hD1]
  -- 23. calculation
  calc (∫ t in 0..1, (t ^ (2 * 0) / (1 + t ^ 2) : ℝ)) = (∫ t in 0..1, (g t : ℝ)) := s22
    _ = F 1 - F 0 := by exact (Parley.Proofs.Wiedijk.FundamentalCalculus.FundamentalCalculus.fundamental_calculus (a := (0 : ℝ)) (b := (1 : ℝ)) (by norm_num) (f := g) (Set.mapsTo_univ _ _) s9 (F := F) (Set.mapsTo_univ _ _) s10 s11 s13)
    _ = Real.pi / 4 - F 0 := congrArg (fun t : ℝ => t - F 0) s20
    _ = Real.pi / 4 := by (have h := congrArg (fun t : ℝ => Real.pi / 4 - t) s21; push_cast [sub_zero] at h ⊢; exact_mod_cast h)

end Parley.Proofs.Wiedijk.Leibniz.IntegralOfArctanDerivative
