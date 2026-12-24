module

public import Functions
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sums
public import Parley.Stdlib.Polynomials.DescendingPowersStep
public import Parley.Stdlib.Polynomials.DifferenceOfPolynomialValues

/-! Written from corpus/stdlib/polynomials.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Polynomials.SumOfRoots

theorem sum_of_roots (m : ℤ) (hH1 : 0 < m) (a : ℤ → ℝ) (r : ℤ → ℝ) (hH3 : Set.MapsTo r (Set.Icc (1 : ℤ) m : Set ℤ) (Set.univ : Set ℝ) ∧ Set.InjOn r (Set.Icc (1 : ℤ) m : Set ℤ)) (hH4 : ∀ k : ℤ, k ∈ Finset.Icc 1 m → (∑ j ∈ Finset.Icc (0 : ℤ) m, (a j * r k ^ (m - j) : ℝ)) = 0) :
    a 0 * (∑ k ∈ Finset.Icc (1 : ℤ) m, (r k : ℝ)) = -a 1 := by
  -- 1. proof
  have s1 : ∀ b : ℤ → ℝ, Set.MapsTo b {n : ℤ | 0 ≤ n} (Set.univ : Set ℝ) → (∀ x : ℝ, (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (b j * x ^ (0 - j) : ℝ)) = b 0) := by
    intro b hK1
    intro x
    -- 1.1. calculation
    calc (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (b j * x ^ (0 - j) : ℝ)) = b 0 * x ^ ((0 - 0) : ℤ).toNat := by (have h := (Parley.Items.Stdlib.Sums.mun_sum_single (t := (fun j : ℤ => b j * x ^ (0 - j))) (a := (0 : ℤ))); simp only [Int.reduceAdd, Int.reduceSub, Int.reduceMul, zpow_zero, zpow_one, zpow_ofNat] at h; simp (disch := omega) only [Int.reduceSub, Int.reduceToNat, Int.toNat_add, Int.toNat_mul, Nat.reduceSub] at ⊢; push_cast at h ⊢; linear_combination h)
      _ = b 0 * x ^ 0 := by norm_num
      _ = b 0 := by ring1
  -- 2. proof
  have s2 : ∀ b : ℤ → ℝ, Set.MapsTo b {n : ℤ | 0 ≤ n} (Set.univ : Set ℝ) → (∀ x : ℝ, (∑ j ∈ Finset.Icc (0 : ℤ) (1 : ℤ), (b j * x ^ (1 - j) : ℝ)) = b 0 * x + b 1) := by
    intro b hK3
    intro x
    -- 2.1. mun:descending-powers-step m := 0, a := b, t := x, from K3
    have s2_1 : (∑ j ∈ Finset.Icc (0 : ℤ) (1 : ℤ), (b j * x ^ (1 - j) : ℝ)) = x * (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (b j * x ^ (0 - j) : ℝ)) + b 1 := by simpa only [zero_add, Int.cast_zero, Int.cast_one] using (Parley.Stdlib.Polynomials.DescendingPowersStep.descending_powers_step (m := (0 : ℤ)) (by norm_num) (a := b) (t := x))
    -- 2.2. instantiate b := b, x := x in line 1, from K3
    have s2_2 : (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (b j * x ^ (0 - j) : ℝ)) = b 0 := by exact (s1 b (Set.mapsTo_univ _ _) x)
    -- 2.3. calculation
    calc (∑ j ∈ Finset.Icc (0 : ℤ) (1 : ℤ), (b j * x ^ (1 - j) : ℝ)) = x * (∑ j ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (b j * x ^ (0 - j) : ℝ)) + b 1 := s2_1
      _ = x * b 0 + b 1 := congrArg (fun t : ℝ => x * t + b 1) s2_2
      _ = b 0 * x + b 1 := by ring1
  -- 3. induction on M starting at 1
  have s3 : ∀ M : ℤ, 0 < M → (∀ b : ℤ → ℝ, Set.MapsTo b {n : ℤ | 0 ≤ n} (Set.univ : Set ℝ) → (∀ s : ℤ → ℝ, Set.MapsTo s {n : ℤ | 0 < n} (Set.univ : Set ℝ) → (∀ k : ℤ, k ∈ Finset.Icc 1 M → (∀ l : ℤ, l ∈ Finset.Icc 1 M → s k = s l → k = l)) ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 M → (∑ j ∈ Finset.Icc (0 : ℤ) M, (b j * s k ^ (M - j) : ℝ)) = 0) → b 0 * (∑ k ∈ Finset.Icc (1 : ℤ) M, (s k : ℝ)) = -b 1)) := by
    intro M h_M
    replace h_M : 1 ≤ M := by omega
    induction M, h_M using LeanBridges.Functions.le_induction with
    | base =>
      intro b hK5
      intro s hK6
      intro hC1
      -- 3.1. restate C1
      have s3_1 : ∀ k : ℤ, k ∈ Finset.Icc 1 1 → (∑ j ∈ Finset.Icc (0 : ℤ) (1 : ℤ), (b j * s k ^ (1 - j) : ℝ)) = 0 := by exact hC1.2
      -- 3.2. instantiate k := 1 in line 3.1
      have r1688_1 : (1 : ℤ) ∈ Finset.Icc (1 : ℤ) (1 : ℤ) := by exact (Parley.Items.Stdlib.Sums.mun_range_end (n := (1 : ℤ)) (by norm_num))
      have s3_2 : (∑ j ∈ Finset.Icc (0 : ℤ) (1 : ℤ), (b j * s 1 ^ (1 - j) : ℝ)) = 0 := by exact (s3_1 (1 : ℤ) r1688_1)
      -- 3.3. instantiate b := b, x := s(1) in line 2, from K5
      have s3_3 : (∑ j ∈ Finset.Icc (0 : ℤ) (1 : ℤ), (b j * s 1 ^ (1 - j) : ℝ)) = b 0 * s 1 + b 1 := by exact (s2 b (Set.mapsTo_univ _ _) (s 1))
      -- 3.4. transitivity, from 3.3, 3.2
      have s3_4 : b 0 * s 1 + b 1 = 0 := by exact Eq.trans s3_3.symm s3_2
      -- 3.5. mun:sum-single a := 1, from K6
      have s3_5 : (∑ k ∈ Finset.Icc (1 : ℤ) (1 : ℤ), (s k : ℝ)) = s 1 := by exact (Parley.Items.Stdlib.Sums.mun_sum_single (t := s) (a := (1 : ℤ)))
      -- 3.6. calculation
      calc b 0 * (∑ k ∈ Finset.Icc (1 : ℤ) (1 : ℤ), (s k : ℝ)) = b 0 * s 1 := congrArg (fun t : ℝ => b 0 * t) s3_5
        _ = -b 1 := by linear_combination s3_4
    | succ M hK7 hIH =>
      intro b hK8
      intro s hK9
      intro hC2
      -- 3.7. restate C2
      have s3_7 : ∀ k : ℤ, k ∈ Finset.Icc 1 (M + 1) → (∀ l : ℤ, l ∈ Finset.Icc 1 (M + 1) → s k = s l → k = l) := by exact hC2.1
      -- 3.8. restate C2
      have s3_8 : ∀ k : ℤ, k ∈ Finset.Icc 1 (M + 1) → (∑ j ∈ Finset.Icc (0 : ℤ) (M + 1), (b j * s k ^ (M + 1 - j) : ℝ)) = 0 := by exact hC2.2
      set u : ℝ := s (M + 1) with hD1
      set c : ℤ → ℝ := fun j : ℤ => ∑ l ∈ Finset.Icc (0 : ℤ) j, (b l * u ^ (j - l) : ℝ) with hD2
      -- 3.9. mun:range-end
      have s3_9 : M + 1 ∈ Finset.Icc (1 : ℤ) (M + 1) := by exact (Parley.Items.Stdlib.Sums.mun_range_end (n := M + 1) (add_pos (lt_of_lt_of_le zero_lt_one hK7) (by norm_num)))
      -- 3.10. instantiate k := M + 1 in line 3.8, from 3.9
      have s3_10 : (∑ j ∈ Finset.Icc (0 : ℤ) (M + 1), (b j * s (M + 1) ^ (M + 1 - j) : ℝ)) = 0 := by exact (s3_8 (M + 1) s3_9)
      -- 3.11. substitute s(M + 1) = u (D1) into line 3.10
      have s3_11 : (∑ j ∈ Finset.Icc (0 : ℤ) (M + 1), (b j * u ^ (M + 1 - j) : ℝ)) = 0 := Eq.subst (motive := (fun t : ℝ => (∑ j ∈ Finset.Icc (0 : ℤ) (M + 1), (b j * t ^ (M + 1 - j) : ℝ)) = 0)) hD1.symm s3_10
      -- 3.12. proof
      -- what this block shows, Lean's types give
      -- 3.13. mun:function-into, from 3.12
      -- 3.14. proof
      have s3_14 : ∀ k : ℤ, k ∈ Finset.Icc 1 M → (∑ j ∈ Finset.Icc (0 : ℤ) M, (c j * s k ^ (M - j) : ℝ)) = 0 := by
        intro k hK11
        have hK11_bounds := Finset.mem_Icc.mp hK11
        -- 3.14.1. mun:range-extended, from K11
        have s3_14_1 : k ∈ Finset.Icc (1 : ℤ) (M + 1) := by exact (Parley.Items.Stdlib.Sums.mun_range_extended (a := (1 : ℤ)) (b := M) (k := k) hK11)
        -- 3.14.2. instantiate k := k in line 3.8, from 3.14.1
        have s3_14_2 : (∑ j ∈ Finset.Icc (0 : ℤ) (M + 1), (b j * s k ^ (M + 1 - j) : ℝ)) = 0 := by exact (s3_8 k s3_14_1)
        -- 3.14.3. thm:difference-of-polynomial-values m := M, a := b, t := s(k), from D2, K8
        have s3_14_3 : (∑ j ∈ Finset.Icc (0 : ℤ) (M + 1), (b j * s k ^ (M + 1 - j) : ℝ)) - (∑ j ∈ Finset.Icc (0 : ℤ) (M + 1), (b j * u ^ (M + 1 - j) : ℝ)) = (s k - u) * (∑ j ∈ Finset.Icc (0 : ℤ) M, (c j * s k ^ (M - j) : ℝ)) := by exact (Parley.Stdlib.Polynomials.DifferenceOfPolynomialValues.difference_of_polynomial_values (a := b) (t := s k) (u := u) (m := M) (le_of_lt (lt_of_lt_of_le zero_lt_one hK7)))
        -- 3.14.4. calculation
        have s3_14_4 : (s k - u) * (∑ j ∈ Finset.Icc (0 : ℤ) M, (c j * s k ^ (M - j) : ℝ)) = 0 := by
          calc (s k - u) * (∑ j ∈ Finset.Icc (0 : ℤ) M, (c j * s k ^ (M - j) : ℝ)) = (∑ j ∈ Finset.Icc (0 : ℤ) (M + 1), (b j * s k ^ (M + 1 - j) : ℝ)) - (∑ j ∈ Finset.Icc (0 : ℤ) (M + 1), (b j * u ^ (M + 1 - j) : ℝ)) := s3_14_3.symm
            _ = 0 - (∑ j ∈ Finset.Icc (0 : ℤ) (M + 1), (b j * u ^ (M + 1 - j) : ℝ)) := congrArg (fun t : ℝ => t - (∑ j ∈ Finset.Icc (0 : ℤ) (M + 1), (b j * u ^ (M + 1 - j) : ℝ))) s3_14_2
            _ = 0 - 0 := congrArg (fun t : ℝ => 0 - t) s3_11
            _ = 0 := by norm_num
        -- 3.14.5. contradiction
        have s3_14_5 : s k - u ≠ 0 := by
          intro hS1
          -- 3.14.5.1. algebra, from D1, S1
          have s3_14_5_1 : s k = s (M + 1) := by
            simp only [hD1] at hS1
            linear_combination hS1
          -- 3.14.5.2. instantiate k := k, l := M + 1 in line 3.7, from 3.9, 3.14.1, 3.14.5.1
          have s3_14_5_2 : k = M + 1 := by exact (s3_7 k s3_14_1 (M + 1) s3_9 s3_14_5_1)
          -- 3.14.5.3. mun:range-bounds, from K11
          have s3_14_5_3 : k ≤ M := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (1 : ℤ)) (b := M) (k := k) hK11)
          -- 3.14.5.4. substitute k = M + 1 (line 3.14.5.2) into line 3.14.5.3
          have s3_14_5_4 : M + 1 ≤ M := Eq.subst (motive := (fun t : ℤ => t ≤ M)) s3_14_5_2 s3_14_5_3
          -- 3.14.5.5. inequalities
          have s3_14_5_5 : ¬ M + 1 ≤ M := by linarith
          exact s3_14_5_5 s3_14_5_4
        -- 3.14.6. mun:zero-product, from 3.14.4
        have s3_14_6 : s k - u = 0 ∨ (∑ j ∈ Finset.Icc (0 : ℤ) M, (c j * s k ^ (M - j) : ℝ)) = 0 := by exact ((Parley.Items.Stdlib.Numbers.mun_zero_product (x := s k - u) (y := ∑ j ∈ Finset.Icc (0 : ℤ) M, (c j * s k ^ (M - j) : ℝ)))).mp s3_14_4
        -- 3.14.7. mun:disjunctive-syllogism-left, from 3.14.5, 3.14.6
        exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism_left (P := s k - u = 0) (Q := (∑ j ∈ Finset.Icc (0 : ℤ) M, (c j * s k ^ (M - j) : ℝ)) = 0) s3_14_6 s3_14_5)
      -- 3.15. proof
      have s3_15 : ∀ k : ℤ, k ∈ Finset.Icc 1 M → (∀ l : ℤ, l ∈ Finset.Icc 1 M → s k = s l → k = l) := by
        intro k hK12
        have hK12_bounds := Finset.mem_Icc.mp hK12
        intro l hK13
        have hK13_bounds := Finset.mem_Icc.mp hK13
        intro hK14
        -- 3.15.1. mun:range-extended, from K12
        have s3_15_1 : k ∈ Finset.Icc (1 : ℤ) (M + 1) := by exact (Parley.Items.Stdlib.Sums.mun_range_extended (a := (1 : ℤ)) (b := M) (k := k) hK12)
        -- 3.15.2. mun:range-extended, from K13
        have s3_15_2 : l ∈ Finset.Icc (1 : ℤ) (M + 1) := by exact (Parley.Items.Stdlib.Sums.mun_range_extended (a := (1 : ℤ)) (b := M) (k := l) hK13)
        -- 3.15.3. instantiate k := k, l := l in line 3.7, from K14, 3.15.1, 3.15.2
        exact (s3_7 k s3_15_1 l s3_15_2 hK14)
      -- 3.16. instantiate b := c, s := s in IH, from K9, 3.13, 3.14, 3.15
      have s3_16 : c 0 * (∑ k ∈ Finset.Icc (1 : ℤ) M, (s k : ℝ)) = -c 1 := by exact (hIH c (Set.mapsTo_univ _ _) s (Set.mapsTo_univ _ _) ⟨s3_15, s3_14⟩)
      -- 3.17. instantiate b := b, x := u in line 1, from K8
      have s3_17 : (∑ l ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (b l * u ^ (0 - l) : ℝ)) = b 0 := by exact (s1 b (Set.mapsTo_univ _ _) u)
      -- 3.18. instantiate b := b, x := u in line 2, from K8
      have s3_18 : (∑ l ∈ Finset.Icc (0 : ℤ) (1 : ℤ), (b l * u ^ (1 - l) : ℝ)) = b 0 * u + b 1 := by exact (s2 b (Set.mapsTo_univ _ _) u)
      -- 3.19. calculation
      have s3_19 : c 0 = b 0 := by
        calc c 0 = (∑ l ∈ Finset.Icc (0 : ℤ) (0 : ℤ), (b l * u ^ (0 - l) : ℝ)) := by simp (disch := omega) only [hD2]
          _ = b 0 := s3_17
      -- 3.20. calculation
      have s3_20 : c 1 = b 0 * u + b 1 := by
        calc c 1 = (∑ l ∈ Finset.Icc (0 : ℤ) (1 : ℤ), (b l * u ^ (1 - l) : ℝ)) := by simp (disch := omega) only [hD2]
          _ = b 0 * u + b 1 := s3_18
      -- 3.21. calculation
      have r1835_1 : M ≥ 1 := by exact lt_of_lt_of_le zero_lt_one hK7
      have s3_21 : (∑ k ∈ Finset.Icc (1 : ℤ) (M + 1), (s k : ℝ)) = (∑ k ∈ Finset.Icc (1 : ℤ) M, (s k : ℝ)) + u := by
        calc (∑ k ∈ Finset.Icc (1 : ℤ) (M + 1), (s k : ℝ)) = (∑ k ∈ Finset.Icc (1 : ℤ) M, (s k : ℝ)) + s (M + 1) := by exact (Parley.Items.Stdlib.Sums.mun_sum_extended (t := s) (a := (1 : ℤ)) (n := M) r1835_1)
          _ = (∑ k ∈ Finset.Icc (1 : ℤ) M, (s k : ℝ)) + u := by simp (disch := omega) only [hD1]
      -- 3.22. calculation
      calc b 0 * (∑ k ∈ Finset.Icc (1 : ℤ) (M + 1), (s k : ℝ)) = b 0 * ((∑ k ∈ Finset.Icc (1 : ℤ) M, (s k : ℝ)) + u) := congrArg (fun t : ℝ => b 0 * t) s3_21
        _ = b 0 * (∑ k ∈ Finset.Icc (1 : ℤ) M, (s k : ℝ)) + b 0 * u := by ring1
        _ = c 0 * (∑ k ∈ Finset.Icc (1 : ℤ) M, (s k : ℝ)) + b 0 * u := congrArg (fun t : ℝ => t * (∑ k ∈ Finset.Icc (1 : ℤ) M, (s k : ℝ)) + b 0 * u) s3_19.symm
        _ = -c 1 + b 0 * u := congrArg (fun t : ℝ => t + b 0 * u) s3_16
        _ = -(b 0 * u + b 1) + b 0 * u := congrArg (fun t : ℝ => -t + b 0 * u) s3_20
        _ = -b 1 := by ring1
  set f : ℤ → ℝ := fun k : ℤ => @ite _ (k ∈ Finset.Icc (1 : ℤ) m) (Classical.propDecidable (k ∈ Finset.Icc (1 : ℤ) m)) (r k) 0 with hD3
  -- 4. proof
  have s4 : ∀ k : ℤ, k ∈ Finset.Icc 1 m → f k = r k := by
    intro k hK15
    have hK15_bounds := Finset.mem_Icc.mp hK15
    -- 4.1. D3, from K15
    simp (disch := omega) only [hD3, ↓ite_eq_left hK15]
  -- 5. proof
  -- what this block shows, Lean's types give
  -- 6. proof
  -- what this block shows, Lean's types give
  -- 7. mun:function-into, from 6
  -- 8. def:one-to-one, from H3
  have s8 : True ∧ (∀ k : ℤ, k ∈ Finset.Icc 1 m → (∀ l : ℤ, l ∈ Finset.Icc 1 m → r k = r l → k = l)) := ⟨by trivial, by
    have hI : ∀ s : ℤ, s ∈ Finset.Icc 1 m → (∀ t : ℤ, t ∈ Finset.Icc 1 m → r s = r t → s = t) := by (have h := ((((Parley.Items.Stdlib.Functions.def_one_to_one (X := (Set.Icc (1 : ℤ) m : Set ℤ)) (Y := (Set.univ : Set ℝ)) (f := r) (Set.mapsTo_univ _ _))).mp hH3).2); simp only [Finset.mem_Icc]; exact_mod_cast h)
    exact hI⟩
  -- 9. proof
  have s9 : ∀ k : ℤ, k ∈ Finset.Icc 1 m → (∀ l : ℤ, l ∈ Finset.Icc 1 m → f k = f l → k = l) := by
    intro k hK18
    have hK18_bounds := Finset.mem_Icc.mp hK18
    intro l hK19
    have hK19_bounds := Finset.mem_Icc.mp hK19
    intro hK20
    -- 9.1. instantiate k := k in line 4, from K18
    have s9_1 : f k = r k := by exact (s4 k hK18)
    -- 9.2. instantiate k := l in line 4, from K19
    have s9_2 : f l = r l := by exact (s4 l hK19)
    -- 9.3. transitivity, from 9.1, K20, 9.2
    have s9_3 : r k = r l := by exact Eq.trans (Eq.trans s9_1.symm hK20) s9_2
    -- 9.4. instantiate k := k, l := l in line 8, from K18, K19, 9.3
    exact (s8.2 k hK18 l hK19 s9_3)
  -- 10. proof
  have s10 : ∀ k : ℤ, k ∈ Finset.Icc 1 m → (∑ j ∈ Finset.Icc (0 : ℤ) m, (a j * f k ^ (m - j) : ℝ)) = 0 := by
    intro k hK21
    have hK21_bounds := Finset.mem_Icc.mp hK21
    -- 10.1. instantiate k := k in H4, from K21
    have s10_1 : (∑ j ∈ Finset.Icc (0 : ℤ) m, (a j * r k ^ (m - j) : ℝ)) = 0 := by exact (hH4 k hK21)
    -- 10.2. instantiate k := k in line 4, from K21
    have s10_2 : f k = r k := by exact (s4 k hK21)
    -- 10.3. substitute f(k) = r(k) (line 10.2) into line 10.1
    exact Eq.subst (motive := (fun t : ℝ => (∑ j ∈ Finset.Icc (0 : ℤ) m, (a j * t ^ (m - j) : ℝ)) = 0)) s10_2.symm s10_1
  -- 11. instantiate M := m, b := a, s := f in line 3, from H2, 7, 9, 10
  have s11 : a 0 * (∑ k ∈ Finset.Icc (1 : ℤ) m, (f k : ℝ)) = -a 1 := by exact (s3 m hH1 a (Set.mapsTo_univ _ _) f (Set.mapsTo_univ _ _) ⟨s9, s10⟩)
  -- 12. mun:sum-termwise a := 1, b := m, from 4
  have s12 : (∑ k ∈ Finset.Icc (1 : ℤ) m, (f k : ℝ)) = (∑ k ∈ Finset.Icc (1 : ℤ) m, (r k : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise (t := f) (u := r) (a := (1 : ℤ)) (b := m) s4)
  -- 13. substitute Σ(k = 1 to m) f(k) = Σ(k = 1 to m) r(k) (line 12) into line 11
  exact Eq.subst (motive := (fun t : ℝ => a 0 * t = -a 1)) s12 s11

end Parley.Stdlib.Polynomials.SumOfRoots
