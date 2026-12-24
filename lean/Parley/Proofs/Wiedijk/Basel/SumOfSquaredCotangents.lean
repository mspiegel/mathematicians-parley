module

public import Counting
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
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
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Qify
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Sums
public import Parley.Items.Stdlib.Trigonometry
public import Parley.Proofs.Wiedijk.Basel.AngleBelowAQuarterTurn
public import Parley.Proofs.Wiedijk.Basel.CotangentSquaredDeterminesTheAngle
public import Parley.Proofs.Wiedijk.Basel.CotangentSquaredIsARoot
public import Parley.Proofs.Wiedijk.Basel.SineOfAMultipleOfPi
public import Parley.Stdlib.Polynomials.SumOfRoots

/-! Written from proofs/wiedijk/basel.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Basel.SumOfSquaredCotangents

lemma sum_of_squared_cotangents (m : ℤ) (hH1 : 0 < m) (hH2 : ∀ k : ℤ, k ∈ Finset.Icc 1 m → Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ≠ 0) :
    (∑ k ∈ Finset.Icc (1 : ℤ) m, ((Real.cos ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) / Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1))) ^ 2 : ℝ)) = (m : ℝ) * (2 * (m : ℝ) - 1) / 3 := by
  have r1458_1 : 2 * m + 1 > 0 := by linarith only [hH1, hH1]
  set x : ℤ → ℝ := fun k : ℤ => (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1) with hD1
  -- 1. proof
  have s1 : ∀ k : ℤ, k ∈ Finset.Icc 1 m → x k ∈ (Set.Ioo (0 : ℝ) (Real.pi / 2) : Set ℝ) := by
    intro k hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 1.1. lem:angle-below-a-quarter-turn, from K1
    have s1_1 : (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1) ∈ (Set.Ioo (0 : ℝ) (Real.pi / 2) : Set ℝ) := by exact (Parley.Proofs.Wiedijk.Basel.AngleBelowAQuarterTurn.angle_below_a_quarter_turn (m := m) hH1 (k := k) hK1)
    -- 1.2. D1, from K1
    have s1_2 : x k = (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1) := by simp (disch := omega) only [hD1]
    -- 1.3. substitute x(k) = k·π/(2m + 1) (line 1.2) into line 1.1
    exact Eq.subst (motive := (fun t : ℝ => t ∈ (Set.Ioo (0 : ℝ) (Real.pi / 2) : Set ℝ))) s1_2.symm s1_1
  -- 2. proof
  -- what this block shows, Lean's types give
  -- 3. proof
  have s3 : ∀ k : ℤ, k ∈ Finset.Icc 1 m → Real.sin (x k) ≠ 0 := by
    intro k hK3
    have hK3_bounds := Finset.mem_Icc.mp hK3
    -- 3.1. instantiate k := k in H2, from K3
    have s3_1 : Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ≠ 0 := by exact (hH2 k hK3)
    -- 3.2. D1, from K3
    have s3_2 : x k = (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1) := by simp (disch := omega) only [hD1]
    -- 3.3. substitute x(k) = k·π/(2m + 1) (line 3.2) into line 3.1
    exact Eq.subst (motive := (fun t : ℝ => Real.sin t ≠ 0)) s3_2.symm s3_1
  have r1495_1 : ∀ k : ℤ, k ∈ Finset.Icc 1 m → Real.sin (x k) ≠ 0 := by exact s3
  set r : ℤ → ℝ := fun k : ℤ => (Real.cos (x k) / Real.sin (x k)) ^ 2 with hD2
  set a : ℤ → ℝ := fun j : ℤ => (LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (-1) ^ j.toNat with hD3
  -- 4. proof
  -- what this block shows, Lean's types give
  -- 5. mun:function-into, from 4
  -- 6. proof
  -- what this block shows, Lean's types give
  -- 7. mun:function-into, from 6
  -- 8. proof
  have s8 : ∀ k : ℤ, k ∈ Finset.Icc 1 m → (∀ l : ℤ, l ∈ Finset.Icc 1 m → r k = r l → k = l) := by
    intro k hK6
    have hK6_bounds := Finset.mem_Icc.mp hK6
    intro l hK7
    have hK7_bounds := Finset.mem_Icc.mp hK7
    intro hK8
    -- 8.1. instantiate k := k in line 3, from K6
    have s8_1 : Real.sin (x k) ≠ 0 := by exact (s3 k hK6)
    -- 8.2. instantiate k := l in line 3, from K7
    have s8_2 : Real.sin (x l) ≠ 0 := by exact (s3 l hK7)
    -- 8.3. instantiate k := k in line 1, from K6
    have s8_3 : x k ∈ (Set.Ioo (0 : ℝ) (Real.pi / 2) : Set ℝ) := by exact (s1 k hK6)
    -- 8.4. instantiate k := l in line 1, from K7
    have s8_4 : x l ∈ (Set.Ioo (0 : ℝ) (Real.pi / 2) : Set ℝ) := by exact (s1 l hK7)
    -- 8.5. D2, from K6
    have r1546_1 : Real.sin (x k) ≠ 0 := by exact s8_1
    have s8_5 : r k = (Real.cos (x k) / Real.sin (x k)) ^ 2 := by simp (disch := omega) only [hD2]
    -- 8.6. D2, from K7
    have r1550_1 : Real.sin (x l) ≠ 0 := by exact s8_2
    have s8_6 : r l = (Real.cos (x l) / Real.sin (x l)) ^ 2 := by simp (disch := omega) only [hD2]
    -- 8.7. calculation
    have r1554_1 : Real.sin (x k) ≠ 0 := by exact s8_1
    have r1554_2 : Real.sin (x l) ≠ 0 := by exact s8_2
    have s8_7 : (Real.cos (x k) / Real.sin (x k)) ^ 2 = (Real.cos (x l) / Real.sin (x l)) ^ 2 := by
      calc (Real.cos (x k) / Real.sin (x k)) ^ 2 = r k := s8_5.symm
        _ = r l := hK8
        _ = (Real.cos (x l) / Real.sin (x l)) ^ 2 := s8_6
    -- 8.8. lem:cotangent-squared-determines-the-angle x := x(k), y := x(l), from 8.1, 8.2, 8.3, 8.4, 8.7
    have s8_8 : x k = x l := by exact (Parley.Proofs.Wiedijk.Basel.CotangentSquaredDeterminesTheAngle.cotangent_squared_determines_the_angle (x := x k) s8_3 (y := x l) s8_4 s8_1 s8_2 s8_7)
    -- 8.9. D1, from K6
    have s8_9 : x k = (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1) := by simp (disch := omega) only [hD1]
    -- 8.10. D1, from K7
    have s8_10 : x l = (l : ℝ) * Real.pi / (2 * (m : ℝ) + 1) := by simp (disch := omega) only [hD1]
    -- 8.11. calculation
    have r1571_1 : Real.pi > 0 := by exact Parley.Items.Stdlib.Trigonometry.mun_pi_positive
    rify
    calc (k : ℝ) = (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1) * ((2 * (m : ℝ) + 1) / Real.pi) := by have hz1 : 2 * (m : ℝ) + 1 ≠ 0 := (by positivity); have hz2 : Real.pi ≠ 0 := r1571_1.ne'; field
      _ = x k * ((2 * (m : ℝ) + 1) / Real.pi) := congrArg (fun t : ℝ => t * ((2 * (m : ℝ) + 1) / Real.pi)) s8_9.symm
      _ = x l * ((2 * (m : ℝ) + 1) / Real.pi) := congrArg (fun t : ℝ => t * ((2 * (m : ℝ) + 1) / Real.pi)) s8_8
      _ = (l : ℝ) * Real.pi / (2 * (m : ℝ) + 1) * ((2 * (m : ℝ) + 1) / Real.pi) := congrArg (fun t : ℝ => t * ((2 * (m : ℝ) + 1) / Real.pi)) s8_10
      _ = (l : ℝ) := by have hz1 : 2 * (m : ℝ) + 1 ≠ 0 := (by positivity); have hz2 : Real.pi ≠ 0 := r1571_1.ne'; field
  -- 9. def:one-to-one, from 7, 8
  have s9 : Set.MapsTo r (Set.Icc (1 : ℤ) m : Set ℤ) (Set.univ : Set ℝ) ∧ Set.InjOn r (Set.Icc (1 : ℤ) m : Set ℤ) := ((Parley.Items.Stdlib.Functions.def_one_to_one (X := (Set.Icc (1 : ℤ) m : Set ℤ)) (Y := (Set.univ : Set ℝ)) (f := r) (Set.mapsTo_univ _ _))).mpr ⟨Set.mapsTo_univ _ _, by simpa only [Finset.mem_Icc, Set.mem_Icc] using s8⟩
  -- 10. proof
  have s10 : ∀ k : ℤ, k ∈ Finset.Icc 1 m → (∑ j ∈ Finset.Icc (0 : ℤ) m, (a j * r k ^ (m - j) : ℝ)) = 0 := by
    intro k hK9
    have hK9_bounds := Finset.mem_Icc.mp hK9
    -- 10.1. instantiate k := k in line 3, from K9
    have s10_1 : Real.sin (x k) ≠ 0 := by exact (s3 k hK9)
    -- 10.2. D1, from K9
    have s10_2 : x k = (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1) := by simp (disch := omega) only [hD1]
    -- 10.3. D2, from K9
    have r1593_1 : Real.sin (x k) ≠ 0 := by exact s10_1
    have s10_3 : r k = (Real.cos (x k) / Real.sin (x k)) ^ 2 := by simp (disch := omega) only [hD2]
    -- 10.4. calculation
    have s10_4 : (2 * (m : ℝ) + 1) * x k = (k : ℝ) * Real.pi := by
      calc (2 * (m : ℝ) + 1) * x k = (2 * (m : ℝ) + 1) * ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) := congrArg (fun t : ℝ => (2 * (m : ℝ) + 1) * t) s10_2
        _ = (k : ℝ) * Real.pi := by have hz1 : 2 * (m : ℝ) + 1 ≠ 0 := (by positivity); field
    -- 10.5. calculation
    have s10_5 : Real.sin ((2 * (m : ℝ) + 1) * x k) = 0 := by
      calc Real.sin ((2 * (m : ℝ) + 1) * x k) = Real.sin ((k : ℝ) * Real.pi) := congrArg (fun t : ℝ => Real.sin t) s10_4
        _ = 0 := by exact (Parley.Proofs.Wiedijk.Basel.SineOfAMultipleOfPi.sine_of_a_multiple_of_pi (k := k) (le_trans (by norm_num) (Finset.mem_Icc.mp hK9).1))
    -- 10.6. lem:cotangent-squared-is-a-root x := x(k), from 10.1, 10.5
    have s10_6 : (∑ j ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (-1) ^ j.toNat * ((Real.cos (x k) / Real.sin (x k)) ^ 2) ^ (m - j) : ℝ)) = 0 := by exact (Parley.Proofs.Wiedijk.Basel.CotangentSquaredIsARoot.cotangent_squared_is_a_root (x := x k) (m := m) (le_of_lt hH1) s10_1 s10_5)
    -- 10.7. substitute r(k) = (cos(x(k))/sin(x(k)))² (line 10.3) into line 10.6
    have s10_7 : (∑ j ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (-1) ^ j.toNat * r k ^ (m - j) : ℝ)) = 0 := Eq.subst (motive := (fun t : ℝ => (∑ j ∈ Finset.Icc (0 : ℤ) m, ((LeanBridges.Counting.choose (2 * m + 1) (2 * j + 1) : ℝ) * (-1) ^ j.toNat * t ^ (m - j) : ℝ)) = 0)) s10_3.symm s10_6
    -- 10.8. restate D3, 10.7
    exact s10_7
  -- 11. thm:sum-of-roots, from 5, 9, 10
  have s11 : a 0 * (∑ k ∈ Finset.Icc (1 : ℤ) m, (r k : ℝ)) = -a 1 := by exact (Parley.Stdlib.Polynomials.SumOfRoots.sum_of_roots (m := m) hH1 (a := a) (r := r) s9 s10)
  -- 12. mun:binomial-one n := 2m + 1
  have s12 : (LeanBridges.Counting.choose (2 * m + 1) (1 : ℤ) : ℤ) = 2 * m + 1 := by exact (Parley.Items.Stdlib.Counting.mun_binomial_one (n := 2 * m + 1) (add_nonneg (mul_nonneg (by norm_num) (le_of_lt hH1)) (by norm_num)))
  -- 13. calculation
  have s13 : a 0 = 2 * (m : ℝ) + 1 := by
    calc a 0 = (LeanBridges.Counting.choose (2 * m + 1) (2 * 0 + 1 : ℤ) : ℝ) * (-1) ^ 0 := by simp (disch := omega) only [hD3, Int.reduceToNat]
      _ = (LeanBridges.Counting.choose (2 * m + 1) (1 : ℤ) : ℝ) * (-1) ^ 0 := by norm_num
      _ = (2 * (m : ℝ) + 1) * (-1) ^ 0 := by
          have e_w : (LeanBridges.Counting.choose (2 * m + 1) (1 : ℤ) : ℝ) = 2 * (m : ℝ) + 1 := by have h := congrArg (fun x : ℤ => (x : ℝ)) s12; push_cast at h ⊢; linear_combination h
          exact congrArg (fun t : ℝ => t * (-1) ^ 0) e_w
      _ = 2 * (m : ℝ) + 1 := by ring1
  -- 14. calculation
  have s14 : (LeanBridges.Counting.choose (2 * m) (2 : ℤ) : ℤ) = m * (2 * m - 1) := by
    qify
    calc (LeanBridges.Counting.choose (2 * m) (2 : ℤ) : ℚ) = 2 * (m : ℚ) * (2 * (m : ℚ) - 1) / 2 := by
          have hI : (LeanBridges.Counting.choose (2 * m) (2 : ℤ) : ℚ) = 2 * (m : ℚ) * (2 * (m : ℚ) - 1) / 2 := by (have h := ((Parley.Items.Stdlib.Counting.mun_binomial_two (n := 2 * m) (mul_nonneg (by norm_num) (le_of_lt hH1)))); push_cast at h ⊢; exact h)
          exact hI
      _ = (m : ℚ) * (2 * (m : ℚ) - 1) := by ring1
  -- 15. inequalities
  have s15 : 2 ≤ 2 * m := by linarith only [hH1]
  -- 16. def:range0 n := 2m, k := 2, from 15
  have s16 : (2 : ℤ) ∈ Finset.Icc (0 : ℤ) (2 * m) := ((Parley.Items.Stdlib.Sums.def_range0 (k := (2 : ℤ)) (n := 2 * m) (mul_nonneg (by norm_num) (le_of_lt hH1)))).mpr ⟨by norm_num, s15⟩
  -- 17. thm:absorption n := 2m, k := 2, from 16
  have s17 : (LeanBridges.Counting.choose (2 * m + 1) (2 + 1 : ℤ) : ℚ) = (LeanBridges.Counting.choose (2 * m) (2 : ℤ) : ℚ) * ((2 * (m : ℚ) + 1) / (2 + 1)) := by
    have hI : (LeanBridges.Counting.choose (2 * m + 1) (2 + 1 : ℤ) : ℚ) = (LeanBridges.Counting.choose (2 * m) (2 : ℤ) : ℚ) * ((2 * (m : ℚ) + 1) / (2 + 1)) := by (have h := ((Parley.Items.Stdlib.Counting.thm_absorption (n := 2 * m) (mul_nonneg (by norm_num) (le_of_lt hH1)) (k := (2 : ℤ)) s16)); push_cast at h ⊢; exact h)
    exact hI
  -- 18. calculation
  have s18 : a 1 = -((m : ℝ) * (2 * (m : ℝ) - 1) * ((2 * (m : ℝ) + 1) / 3)) := by
    calc a 1 = (LeanBridges.Counting.choose (2 * m + 1) (2 * 1 + 1 : ℤ) : ℝ) * (-1) ^ 1 := by simp (disch := omega) only [hD3, Int.reduceToNat]
      _ = (LeanBridges.Counting.choose (2 * m + 1) (2 + 1 : ℤ) : ℝ) * (-1) ^ 1 := by norm_num
      _ = (LeanBridges.Counting.choose (2 * m) (2 : ℤ) : ℝ) * ((2 * (m : ℝ) + 1) / (2 + 1)) * (-1) ^ 1 := by
          have e_w : (LeanBridges.Counting.choose (2 * m + 1) (2 + 1 : ℤ) : ℝ) = (LeanBridges.Counting.choose (2 * m) (2 : ℤ) : ℝ) * ((2 * (m : ℝ) + 1) / (2 + 1)) := by have h := congrArg (fun x : ℚ => (x : ℝ)) s17; push_cast at h ⊢; linear_combination h
          exact congrArg (fun t : ℝ => t * (-1) ^ 1) e_w
      _ = (m : ℝ) * (2 * (m : ℝ) - 1) * ((2 * (m : ℝ) + 1) / (2 + 1)) * (-1) ^ 1 := by
          have e_w : (LeanBridges.Counting.choose (2 * m) (2 : ℤ) : ℝ) = (m : ℝ) * (2 * (m : ℝ) - 1) := by have h := congrArg (fun x : ℤ => (x : ℝ)) s14; push_cast at h ⊢; linear_combination h
          exact congrArg (fun t : ℝ => t * ((2 * (m : ℝ) + 1) / (2 + 1)) * (-1) ^ 1) e_w
      _ = -((m : ℝ) * (2 * (m : ℝ) - 1) * ((2 * (m : ℝ) + 1) / 3)) := by
          refine (show (m : ℝ) * (2 * (m : ℝ) - 1) * ((2 * (m : ℝ) + 1) / (2 + 1)) * (-1) ^ 1 = -((m : ℝ) * (2 * (m : ℝ) - 1) * ((2 * (m : ℝ) + 1) / 3)) ↔ (m : ℝ) * (2 * (m : ℝ) - 1) * ((2 * (m : ℝ) + 1) / (2 + 1)) * -1 = -((m : ℝ) * (2 * (m : ℝ) - 1) * ((2 * (m : ℝ) + 1) / 3)) by simp only [pow_one]).mpr ?_
          ring1
  set S : ℝ := ∑ k ∈ Finset.Icc (1 : ℤ) m, (r k : ℝ) with hD4
  -- 19. restate D4, 11
  have s19 : a 0 * S = -a 1 := by exact s11
  -- 20. calculation
  have s20 : (2 * (m : ℝ) + 1) * S = (m : ℝ) * (2 * (m : ℝ) - 1) * ((2 * (m : ℝ) + 1) / 3) := by
    calc (2 * (m : ℝ) + 1) * S = a 0 * S := congrArg (fun t : ℝ => t * S) s13.symm
      _ = -a 1 := s19
      _ = -(-((m : ℝ) * (2 * (m : ℝ) - 1) * ((2 * (m : ℝ) + 1) / 3))) := congrArg (fun t : ℝ => -t) s18
      _ = (m : ℝ) * (2 * (m : ℝ) - 1) * ((2 * (m : ℝ) + 1) / 3) := by ring1
  -- 21. calculation
  have s21 : S = (m : ℝ) * (2 * (m : ℝ) - 1) / 3 := by
    calc S = (2 * (m : ℝ) + 1) * S / (2 * (m : ℝ) + 1) := by have hz1 : 2 * (m : ℝ) + 1 ≠ 0 := (by positivity); field
      _ = (m : ℝ) * (2 * (m : ℝ) - 1) * ((2 * (m : ℝ) + 1) / 3) / (2 * (m : ℝ) + 1) := congrArg (fun t : ℝ => t / (2 * (m : ℝ) + 1)) s20
      _ = (m : ℝ) * (2 * (m : ℝ) - 1) / 3 := by have hz1 : (m : ℝ) * 2 + 1 ≠ 0 := (by positivity); field
  -- 22. restate D2, D4, 21, D1
  exact s21

end Parley.Proofs.Wiedijk.Basel.SumOfSquaredCotangents
