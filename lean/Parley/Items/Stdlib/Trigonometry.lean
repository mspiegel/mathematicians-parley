module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Group.Semigroup
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Cast.Defs
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.Order.Basic
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Notation
public import Mathlib.Tactic.CancelDenoms.Core
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Result
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs

/-! Written from corpus/stdlib/trigonometry.records by parley build lean. -/

public section

namespace Parley.Items.Stdlib.Trigonometry

theorem thm_cos_add (a : ℂ) (b : ℂ) :
    Complex.cos (a + b) = Complex.cos a * Complex.cos b - Complex.sin a * Complex.sin b :=
  Complex.cos_add a b

theorem thm_sin_add (a : ℂ) (b : ℂ) :
    Complex.sin (a + b) = Complex.sin a * Complex.cos b + Complex.cos a * Complex.sin b :=
  Complex.sin_add a b

theorem mun_cos_zero :
    Real.cos (0 : ℝ) = 1 :=
  by (simp_all; done)

theorem mun_sin_zero :
    Real.sin (0 : ℝ) = 0 :=
  by (simp_all; done)

theorem mun_cos_real (a : ℝ) :
    True :=
  by (simp_all; done)

theorem mun_cos_complex (a : ℂ) :
    True :=
  trivial

theorem mun_sin_complex (a : ℂ) :
    True :=
  trivial

theorem mun_cos_negative (a : ℂ) :
    Complex.cos (-a) = Complex.cos a :=
  Complex.cos_neg a

theorem mun_sin_negative (a : ℂ) :
    Complex.sin (-a) = -Complex.sin a :=
  Complex.sin_neg a

theorem mun_sin_cos_squares (a : ℂ) :
    Complex.sin a ^ 2 + Complex.cos a ^ 2 = 1 :=
  Complex.sin_sq_add_cos_sq a

theorem mun_sin_nonneg (a : ℝ) (h1 : a ∈ (Set.Icc (0 : ℝ) Real.pi : Set ℝ)) :
    0 ≤ Real.sin a :=
  Real.sin_nonneg_of_nonneg_of_le_pi h1.1 h1.2

theorem mun_sin_positive (a : ℝ) (h1 : a ∈ (Set.Ioo (0 : ℝ) Real.pi : Set ℝ)) :
    0 < Real.sin a :=
  Real.sin_pos_of_pos_of_lt_pi h1.1 h1.2

theorem mun_cos_nonneg (a : ℝ) (h1 : a ∈ (Set.Icc (-(Real.pi / 2)) (Real.pi / 2) : Set ℝ)) :
    0 ≤ Real.cos a :=
  Real.cos_nonneg_of_mem_Icc h1

theorem mun_cos_positive (a : ℝ) (h1 : a ∈ (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) : Set ℝ)) :
    0 < Real.cos a :=
  Real.cos_pos_of_mem_Ioo h1

theorem mun_sin_bounded_1 (a : ℝ) :
    -1 ≤ Real.sin a :=
  Real.neg_one_le_sin a

theorem mun_sin_bounded_2 (a : ℝ) :
    Real.sin a ≤ 1 :=
  Real.sin_le_one a

theorem mun_cos_bounded_1 (a : ℝ) :
    -1 ≤ Real.cos a :=
  Real.neg_one_le_cos a

theorem mun_cos_bounded_2 (a : ℝ) :
    Real.cos a ≤ 1 :=
  Real.cos_le_one a

theorem mun_cos_decreasing (a : ℝ) (b : ℝ) (h1 : a ∈ (Set.Icc (0 : ℝ) Real.pi : Set ℝ)) (h2 : b ∈ (Set.Icc (0 : ℝ) Real.pi : Set ℝ)) :
    a < b ↔ Real.cos b < Real.cos a :=
  ⟨fun h => Real.cos_lt_cos_of_nonneg_of_le_pi h1.1 h2.2 h, fun h => by by_contra hle; push_neg at hle; have h' := Real.cos_le_cos_of_nonneg_of_le_pi h2.1 h1.2 hle; linarith⟩

theorem mun_special_angles_1 :
    Real.cos ((90 : ℝ) * Real.pi / 180) = 0 :=
  by rw [show (90 : ℝ) * Real.pi / 180 = Real.pi / 2 by ring]; exact Real.cos_pi_div_two

theorem mun_special_angles_2 :
    Real.sin ((90 : ℝ) * Real.pi / 180) = 1 :=
  by rw [show (90 : ℝ) * Real.pi / 180 = Real.pi / 2 by ring]; exact Real.sin_pi_div_two

theorem mun_special_angles_3 :
    Real.cos ((60 : ℝ) * Real.pi / 180) = 1 / 2 :=
  by rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring]; exact Real.cos_pi_div_three

theorem mun_special_angles_4 :
    Real.sin ((30 : ℝ) * Real.pi / 180) = 1 / 2 :=
  by rw [show (30 : ℝ) * Real.pi / 180 = Real.pi / 6 by ring]; exact Real.sin_pi_div_six

theorem mun_cos_supplement (x : ℝ) :
    Real.cos ((180 : ℝ) * Real.pi / 180 - x) = -Real.cos x :=
  by rw [show (180 : ℝ) * Real.pi / 180 = Real.pi by ring]; exact Real.cos_pi_sub x

theorem mun_sin_supplement (x : ℝ) :
    Real.sin ((180 : ℝ) * Real.pi / 180 - x) = Real.sin x :=
  by rw [show (180 : ℝ) * Real.pi / 180 = Real.pi by ring]; exact Real.sin_pi_sub x

theorem mun_pi_positive :
    Real.pi > 0 :=
  by positivity

theorem mun_arctan_values_1 :
    Real.arctan (0 : ℝ) = 0 :=
  by (simp_all; done)

theorem mun_arctan_values_2 :
    Real.arctan (1 : ℝ) = Real.pi / 4 :=
  by (simp_all; done)

theorem mun_arctan_real (x : ℝ) :
    True :=
  by (simp_all; done)

theorem thm_sin_below_angle_1 (a : ℝ) (h1 : a ∈ (Set.Ioo (0 : ℝ) (Real.pi / 2) : Set ℝ)) :
    Real.sin a < a :=
  Real.sin_lt h1.1

theorem thm_sin_below_angle_2 (a : ℝ) (h1 : a ∈ (Set.Ioo (0 : ℝ) (Real.pi / 2) : Set ℝ)) :
    a * Real.cos a < Real.sin a :=
  (lt_div_iff₀ (Real.cos_pos_of_mem_Ioo ⟨by linarith [h1.1, Real.pi_pos], h1.2⟩)).mp ((Real.lt_tan h1.1 h1.2).trans_eq (Real.tan_eq_sin_div_cos a))

theorem thm_derivative_arctan (c : ℝ) :
    ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (c - δ) (c + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - c) ∧ abs (a - c) < δ → abs ((Real.arctan a - Real.arctan c) / (a - c) - 1 / (1 + c ^ 2)) < ε)) :=
  by intro ε hε; obtain ⟨δ, hδ, hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_arctan c)) ε hε; refine ⟨δ, ⟨hδ, Set.subset_univ _⟩, fun x hx => ?_⟩; have hne : x ≠ c := fun he => (by simp [he] at hx); have h := hd (Set.mem_compl_singleton_iff.mpr hne) (by rw [Real.dist_eq]; exact hx.2); rwa [Real.dist_eq, slope_def_field] at h

end Parley.Items.Stdlib.Trigonometry
