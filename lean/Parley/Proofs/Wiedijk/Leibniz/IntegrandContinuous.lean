module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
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
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Wiedijk.Leibniz.OnePlusSquarePositive

/-! Written from proofs/wiedijk/leibniz.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Leibniz.IntegrandContinuous

lemma integrand_continuous (n : ℤ) (hH1 : 0 ≤ n) (g : ℝ → ℝ) (hH2 : Set.MapsTo g (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) (Set.univ : Set ℝ)) (hH3 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), g x = x ^ (2 * n).toNat / (1 + x ^ 2)) :
    ContinuousOn g (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := by
  have r217_1 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), 1 + x ^ 2 > 0 := by intro x h_x; (exact (Parley.Proofs.Wiedijk.Leibniz.OnePlusSquarePositive.one_plus_square_positive (x := x)))
  set u : ℝ → ℝ := fun x : ℝ => x ^ (2 * n).toNat with hD1
  set o : ℝ → ℝ := fun x : ℝ => (1 : ℝ) with hD2
  set s : ℝ → ℝ := fun x : ℝ => x ^ 2 with hD3
  set v : ℝ → ℝ := fun x : ℝ => 1 + x ^ 2 with hD4
  -- 1. mun:interval-real
  have s1 : (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) ⊆ (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.mun_interval_real (a := (0 : ℝ)) (b := (1 : ℝ)))
  -- 2. D1
  have s2 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), u x = x ^ (2 * n).toNat := by simp (disch := omega) only [hD1, implies_true]
  -- 3. D2
  have s3 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), o x = 1 := by simp (disch := omega) only [hD2, implies_true]
  -- 4. D3
  have s4 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), s x = x ^ 2 := by simp (disch := omega) only [hD3, implies_true]
  -- 5. algebra, from D2, D3, D4
  have s5 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), v x = o x + s x := by intro x h_x; simp only [hD2, hD3, hD4] at ⊢
  -- 6. membership, from D1
  have s6 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), True := by intro x h_x; exact by trivial
  -- 7. mun:function-into, from 6
  have s7 : Set.MapsTo u (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := u) (X := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 8. membership, from D2
  have s8 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), True := by intro x h_x; exact by trivial
  -- 9. membership, from D3
  have s9 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), True := by intro x h_x; exact by trivial
  -- 10. membership, from D4
  have s10 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), True := by intro x h_x; exact by trivial
  -- 11. mun:function-into, from 8
  have s11 : Set.MapsTo o (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := o) (X := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 12. mun:function-into, from 9
  have s12 : Set.MapsTo s (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := s) (X := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 13. mun:function-into, from 10
  have s13 : Set.MapsTo v (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) (Set.univ : Set ℝ) := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := v) (X := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) (Y := (Set.univ : Set ℝ)) (by intro x _; exact Set.mem_univ _))
  -- 14. thm:continuous-power D := [0, 1], n := 2n, from 1, 2, 7
  have s14 : ContinuousOn u (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.thm_continuous_power (g := u) (D := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) s1 (n := 2 * n) (mul_nonneg (by norm_num) (hH1)) s2)
  -- 15. thm:continuous-constant D := [0, 1], c := 1, from 1, 3, 11
  have s15 : ContinuousOn o (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.thm_continuous_constant (g := o) (D := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) s1 (c := (1 : ℝ)) s3)
  -- 16. thm:continuous-square D := [0, 1], from 1, 4, 12
  have s16 : ContinuousOn s (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.thm_continuous_square (g := s) (D := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) s1 s4)
  -- 17. thm:continuous-sum D := [0, 1], f := o, g := s, from 1, 5, 11, 12, 13, 15, 16
  have s17 : ContinuousOn v (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ) := by exact (Parley.Items.Stdlib.Calculus.thm_continuous_sum (F := v) (f := o) (g := s) (D := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) s1 s5 s15 s16)
  -- 18. proof
  have s18 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), v x ≠ 0 := by
    intro x hK1
    -- 18.1. mun:square-nonneg
    have s18_1 : x ^ 2 ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := x))
    -- 18.2. inequalities, from 18.1
    have s18_2 : 1 + x ^ 2 > 0 := by linarith only [s18_1]
    -- 18.3. inequalities
    have s18_3 : 1 + x ^ 2 ≠ 0 := ne_of_gt (by linarith only [s18_2])
    -- 18.4. D4, from K1
    have s18_4 : v x = 1 + x ^ 2 := by simp (disch := omega) only [hD4]
    -- 18.5. substitute v(x) = 1 + x² (line 18.4) into line 18.3
    exact Eq.subst (motive := (fun t : ℝ => t ≠ 0)) s18_4.symm s18_3
  -- 19. proof
  have r306_1 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), v x ≠ 0 := by exact s18
  have s19 : ∀ x ∈ (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ), g x = u x / v x := by
    intro x hK2
    -- 19.1. instantiate x := x in H3, from D1, D4, K2
    have r311_1 : v x ≠ 0 := by exact (s18 x hK2)
    exact (hH3 x hK2)
  -- 20. thm:continuous-quotient D := [0, 1], F := g, f := u, g := v, from 1, 7, 13, 14, 17, 18, 19
  exact (Parley.Items.Stdlib.Calculus.thm_continuous_quotient (F := g) (f := u) (g := v) (D := (Set.Icc (0 : ℝ) (1 : ℝ) : Set ℝ)) s1 s18 s19 s14 s17)

end Parley.Proofs.Wiedijk.Leibniz.IntegrandContinuous
