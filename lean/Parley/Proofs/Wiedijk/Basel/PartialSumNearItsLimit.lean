module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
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
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Lemmas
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
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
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
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums
public import Parley.Items.Stdlib.Trigonometry
public import Parley.Proofs.Wiedijk.Basel.AngleBelowAQuarterTurn
public import Parley.Proofs.Wiedijk.Basel.CotangentSquaredBounds
public import Parley.Proofs.Wiedijk.Basel.QuarterTurnFacts
public import Parley.Proofs.Wiedijk.Basel.SumOfSquaredCotangents

/-! Written from proofs/wiedijk/basel.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Basel.PartialSumNearItsLimit

lemma partial_sum_near_its_limit (m : ℤ) (hH1 : 0 < m) :
    abs ((∑ k ∈ Finset.Icc (1 : ℤ) m, (1 / (k : ℝ) ^ 2 : ℝ)) - Real.pi ^ 2 / 6) ≤ Real.pi ^ 2 * (1 / (m : ℝ)) := by
  have hD1_kind : 0 < 2 * m + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := 2 * m) (mul_nonneg (by norm_num) (le_of_lt hH1)))
  set! N : ℤ := 2 * m + 1 with hD1
  have hD1_pos := hD1_kind
  -- 1. mun:pi-positive
  have s1 : Real.pi > 0 := by exact Parley.Items.Stdlib.Trigonometry.mun_pi_positive
  -- 2. inequalities, from D1
  have s2 : N > 0 := by linarith only [hD1_pos, hD1]
  -- 3. proof
  have s3 : ∀ k : ℤ, k ∈ Finset.Icc 1 m → (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1) ∈ (Set.Ioo (0 : ℝ) (Real.pi / 2) : Set ℝ) := by
    intro k hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 3.1. lem:angle-below-a-quarter-turn, from K1
    exact (Parley.Proofs.Wiedijk.Basel.AngleBelowAQuarterTurn.angle_below_a_quarter_turn (m := m) hH1 (k := k) hK1)
  -- 4. proof
  have s4 : ∀ k : ℤ, k ∈ Finset.Icc 1 m → Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ≠ 0 := by
    intro k hK2
    have hK2_bounds := Finset.mem_Icc.mp hK2
    -- 4.1. instantiate k := k in line 3, from K2
    have s4_1 : (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1) ∈ (Set.Ioo (0 : ℝ) (Real.pi / 2) : Set ℝ) := by exact (s3 k hK2)
    -- 4.2. lem:quarter-turn-facts x := k·π/(2m + 1), from 4.1
    have s4_2a : 0 < (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1) := by exact (Parley.Proofs.Wiedijk.Basel.QuarterTurnFacts.quarter_turn_facts (x := (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) s4_1).1
    have s4_2b : (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1) < Real.pi := by exact (Parley.Proofs.Wiedijk.Basel.QuarterTurnFacts.quarter_turn_facts (x := (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) s4_1).2.1
    have s4_2c : Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) > 0 := by exact (Parley.Proofs.Wiedijk.Basel.QuarterTurnFacts.quarter_turn_facts (x := (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) s4_1).2.2.1
    have s4_2d : Real.cos ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) > 0 := by exact (Parley.Proofs.Wiedijk.Basel.QuarterTurnFacts.quarter_turn_facts (x := (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) s4_1).2.2.2
    -- 4.3. inequalities
    exact ne_of_gt (by linarith only [s4_2c])
  have r1706_1 : ∀ k : ℤ, k ∈ Finset.Icc 1 m → Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ≠ 0 := by exact s4
  set! r : ℤ → ℝ := fun k : ℤ => (Real.cos ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) / Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1))) ^ 2 with hD2
  have r1710_1 : Real.pi > 0 := by exact s1
  set! q : ℝ := (N : ℝ) ^ 2 / Real.pi ^ 2 with hD3
  -- 5. proof
  have s5 : ∀ k : ℤ, k ∈ Finset.Icc 1 m → r k ≤ q * (1 / (k : ℝ) ^ 2) ∧ q * (1 / (k : ℝ) ^ 2) ≤ r k + 1 := by
    intro k hK3
    have hK3_bounds := Finset.mem_Icc.mp hK3
    -- 5.1. instantiate k := k in line 3, from K3
    have s5_1 : (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1) ∈ (Set.Ioo (0 : ℝ) (Real.pi / 2) : Set ℝ) := by exact (s3 k hK3)
    -- 5.2. instantiate k := k in line 4, from K3
    have s5_2 : Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ≠ 0 := by exact (s4 k hK3)
    -- 5.3. def:open-interval a := 0, b := π/2, x := k·π/(2m + 1), from 5.1
    have s5_3 : (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1) > 0 := by exact (((Parley.Items.Stdlib.Calculus.def_open_interval (x := (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) (a := (0 : ℝ)) (b := Real.pi / 2))).mp s5_1).1.2
    -- 5.4. lem:cotangent-squared-bounds x := k·π/(2m + 1), from 5.1
    have r1728_1 : Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ≠ 0 := by exact s5_2
    have r1728_2 : (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1) > 0 := by exact s5_3
    have s5_4a : (Real.cos ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) / Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1))) ^ 2 ≤ 1 / ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2 := by exact (Parley.Proofs.Wiedijk.Basel.CotangentSquaredBounds.cotangent_squared_bounds (x := (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) s5_1).1
    have s5_4b : 1 / ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2 ≤ (Real.cos ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) / Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1))) ^ 2 + 1 := by exact (Parley.Proofs.Wiedijk.Basel.CotangentSquaredBounds.cotangent_squared_bounds (x := (k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) s5_1).2
    -- 5.5. D2, from K3
    have r1733_1 : Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ≠ 0 := by exact s5_2
    have s5_5 : r k = (Real.cos ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) / Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1))) ^ 2 := by simp (disch := omega) only [hD2]
    -- 5.6. calculation
    have r1737_1 : Real.pi > 0 := by exact s1
    have s5_6 : 1 / ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2 = q * (1 / (k : ℝ) ^ 2) := by
      calc 1 / ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2 = (2 * (m : ℝ) + 1) ^ 2 / Real.pi ^ 2 * (1 / (k : ℝ) ^ 2) := by have hz1 : 2 * (m : ℝ) + 1 ≠ 0 := (by positivity); have hz2 : (k : ℝ) ≠ 0 := (by exact_mod_cast (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hK3).1).ne'); have hz3 : Real.pi ≠ 0 := r1737_1.ne'; field
        _ = (N : ℝ) ^ 2 / Real.pi ^ 2 * (1 / (k : ℝ) ^ 2) := by simp (disch := omega) only [hD1]; push_cast; norm_num
        _ = q * (1 / (k : ℝ) ^ 2) := by simp (disch := omega) only [hD3]
    -- 5.7. calculation
    have s5_7 : r k ≤ q * (1 / (k : ℝ) ^ 2) := by
      calc r k = (Real.cos ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) / Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1))) ^ 2 := s5_5
        _ ≤ 1 / ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2 := s5_4a
        _ = q * (1 / (k : ℝ) ^ 2) := s5_6
    -- 5.8. calculation
    have r1750_1 : Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ≠ 0 := by exact s5_2
    have s5_8 : q * (1 / (k : ℝ) ^ 2) ≤ r k + 1 := by
      calc q * (1 / (k : ℝ) ^ 2) = 1 / ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) ^ 2 := s5_6.symm
        _ ≤ (Real.cos ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) / Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1))) ^ 2 + 1 := s5_4b
        _ = r k + 1 := congrArg (fun t : ℝ => t + 1) s5_5.symm
    -- 5.9. join 5.7, 5.8
    exact ⟨s5_7, s5_8⟩
  -- 6. proof
  have s6 : ∀ k : ℤ, k ∈ Finset.Icc 1 m → r k ≤ q * (1 / (k : ℝ) ^ 2) := by
    intro k hK4
    have hK4_bounds := Finset.mem_Icc.mp hK4
    -- 6.1. instantiate k := k in line 5, from K4
    have s6_1 : r k ≤ q * (1 / (k : ℝ) ^ 2) ∧ q * (1 / (k : ℝ) ^ 2) ≤ r k + 1 := by exact (s5 k hK4)
    -- 6.2. restate 6.1
    exact s6_1.1
  -- 7. proof
  have s7 : ∀ k : ℤ, k ∈ Finset.Icc 1 m → q * (1 / (k : ℝ) ^ 2) ≤ r k + 1 := by
    intro k hK5
    have hK5_bounds := Finset.mem_Icc.mp hK5
    -- 7.1. instantiate k := k in line 5, from K5
    have s7_1 : r k ≤ q * (1 / (k : ℝ) ^ 2) ∧ q * (1 / (k : ℝ) ^ 2) ≤ r k + 1 := by exact (s5 k hK5)
    -- 7.2. restate 7.1
    exact s7_1.2
  -- 8. proof
  -- what this block shows, Lean's types give
  -- 9. mun:function-into, from 8
  set! S : ℝ := ∑ k ∈ Finset.Icc (1 : ℤ) m, (r k : ℝ) with hD4
  set! T : ℝ := ∑ k ∈ Finset.Icc (1 : ℤ) m, (1 / (k : ℝ) ^ 2 : ℝ) with hD5
  -- 10. calculation
  have s10 : S = (m : ℝ) * (2 * (m : ℝ) - 1) / 3 := by
    calc S = (∑ k ∈ Finset.Icc (1 : ℤ) m, (r k : ℝ)) := by simp (disch := omega) only [hD4]
      _ = (∑ k ∈ Finset.Icc (1 : ℤ) m, ((Real.cos ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1)) / Real.sin ((k : ℝ) * Real.pi / (2 * (m : ℝ) + 1))) ^ 2 : ℝ)) := by simp (disch := omega) only [hD2]
      _ = (m : ℝ) * (2 * (m : ℝ) - 1) / 3 := by exact (Parley.Proofs.Wiedijk.Basel.SumOfSquaredCotangents.sum_of_squared_cotangents (m := m) hH1 s4)
  -- 11. calculation
  have s11 : q * T = (∑ k ∈ Finset.Icc (1 : ℤ) m, (q * (1 / (k : ℝ) ^ 2) : ℝ)) := by
    calc q * T = q * (∑ k ∈ Finset.Icc (1 : ℤ) m, (1 / (k : ℝ) ^ 2 : ℝ)) := by simp (disch := omega) only [hD5]
      _ = (∑ k ∈ Finset.Icc (1 : ℤ) m, (q * (1 / (k : ℝ) ^ 2) : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_scaled (t := (fun k : ℤ => 1 / (k : ℝ) ^ 2)) (a := (1 : ℤ)) (b := m) (c := q))
  -- 12. calculation
  have s12 : S ≤ q * T := by
    calc S = (∑ k ∈ Finset.Icc (1 : ℤ) m, (r k : ℝ)) := by simp (disch := omega) only [hD4]
      _ ≤ (∑ k ∈ Finset.Icc (1 : ℤ) m, (q * (1 / (k : ℝ) ^ 2) : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_le (t := r) (u := (fun k : ℤ => q * (1 / (k : ℝ) ^ 2))) (a := (1 : ℤ)) (b := m) s6)
      _ = q * T := s11.symm
  -- 13. inequalities, from H1
  have s13 : 1 ≤ m := by linarith only [hH1]
  -- 14. calculation
  have s14 : (∑ k ∈ Finset.Icc (1 : ℤ) m, (1 : ℤ)) = m := by
    calc (∑ k ∈ Finset.Icc (1 : ℤ) m, (1 : ℤ)) = (m - 1 + 1) * 1 := by exact (Parley.Items.Stdlib.Sums.mun_sum_constant (a := (1 : ℤ)) (b := m) s13 (c := (1 : ℤ)))
      _ = m := by
          refine (show (m - 1 + 1) * 1 = m ↔ m - 1 + 1 = m by simp only [mul_one]).mpr ?_
          ring1
  -- 15. calculation
  have s15 : q * T ≤ S + (m : ℝ) := by
    calc q * T = (∑ k ∈ Finset.Icc (1 : ℤ) m, (q * (1 / (k : ℝ) ^ 2) : ℝ)) := s11
      _ ≤ (∑ k ∈ Finset.Icc (1 : ℤ) m, (r k + 1 : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_le (t := (fun k : ℤ => q * (1 / (k : ℝ) ^ 2))) (u := (fun k : ℤ => r k + 1)) (a := (1 : ℤ)) (b := m) s7)
      _ = (∑ k ∈ Finset.Icc (1 : ℤ) m, (r k : ℝ)) + (∑ k ∈ Finset.Icc (1 : ℤ) m, (1 : ℝ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_add (t := r) (u := (fun k : ℤ => (1 : ℝ))) (a := (1 : ℤ)) (b := m))
      _ = S + (∑ k ∈ Finset.Icc (1 : ℤ) m, (1 : ℝ)) := by simp (disch := omega) only [hD4]
      _ = S + (m : ℝ) := by
          have e_w : (∑ k ∈ Finset.Icc (1 : ℤ) m, (1 : ℝ)) = (m : ℝ) := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s14; push_cast at hyp; linear_combination hyp
          exact congrArg (fun t : ℝ => S + t) e_w
  -- 16. inequalities, from 12
  have s16 : S - 1 / 3 ≤ q * T := by linarith only [s12]
  -- 17. calculation
  have s17 : (N : ℝ) ^ 2 / 6 - (N : ℝ) / 2 ≤ q * T := by
    calc (N : ℝ) ^ 2 / 6 - (N : ℝ) / 2 = (m : ℝ) * (2 * (m : ℝ) - 1) / 3 - 1 / 3 := by
          simp only [hD1] at ⊢
          push_cast at ⊢
          ring1
      _ = S - 1 / 3 := congrArg (fun t : ℝ => t - 1 / 3) s10.symm
      _ ≤ q * T := s16
  -- 18. inequalities
  have s18 : (N : ℚ) ^ 2 / 6 - 1 / 6 ≤ (N : ℚ) ^ 2 / 6 := by linarith
  -- 19. calculation
  have s19 : q * T ≤ (N : ℝ) ^ 2 / 6 := by
    calc q * T ≤ S + (m : ℝ) := s15
      _ = (m : ℝ) * (2 * (m : ℝ) - 1) / 3 + (m : ℝ) := congrArg (fun t : ℝ => t + (m : ℝ)) s10
      _ = (N : ℝ) ^ 2 / 6 - 1 / 6 := by
          simp only [hD1] at s18 ⊢
          push_cast at s18 ⊢
          ring1
      _ ≤ (N : ℝ) ^ 2 / 6 := (show (N : ℝ) ^ 2 / 6 - 1 / 6 ≤ (N : ℝ) ^ 2 / 6 by have hyp := (Rat.cast_le (K := ℝ)).mpr s18; simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at hyp; exact hyp)
  set! c : ℝ := Real.pi ^ 2 / (N : ℝ) ^ 2 with hD6
  -- 20. mun:power-positive a := π, m := 2, from 1
  have s20 : Real.pi ^ 2 > 0 := by
    have hI : Real.pi ^ 2 > 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_power_positive (a := Real.pi) (m := (2 : ℤ)) s1))
    exact hI
  -- 21. mun:power-positive a := N, m := 2, from 2
  have s21 : N ^ 2 > 0 := by
    have hI : N ^ 2 > 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_power_positive (a := (N : ℚ)) (m := (2 : ℤ)) (by exact_mod_cast s2)))
    exact hI
  -- 22. mun:quotient-positive x := π², y := N², from 20, 21
  have s22 : Real.pi ^ 2 / (N : ℝ) ^ 2 > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := Real.pi ^ 2) (y := (N : ℝ) ^ 2) s20 (by exact_mod_cast s21))
  -- 23. calculation
  have s23 : c > 0 := by
    calc c = Real.pi ^ 2 / (N : ℝ) ^ 2 := by simp (disch := omega) only [hD6]
      _ > 0 := s22
  -- 24. calculation
  have r1872_1 : Real.pi > 0 := by exact s1
  have s24 : c * (q * T) = T := by
    calc c * (q * T) = Real.pi ^ 2 / (N : ℝ) ^ 2 * (q * T) := by simp (disch := omega) only [hD6]
      _ = Real.pi ^ 2 / (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 / Real.pi ^ 2 * T) := by simp (disch := omega) only [hD3]
      _ = T := by have hz1 : (N : ℝ) ≠ 0 := (by positivity); have hz2 : Real.pi ≠ 0 := r1872_1.ne'; field
  -- 25. mun:multiply-le x := q·T, y := N²/6, from 19, 23
  have s25 : c * (q * T) ≤ c * ((N : ℝ) ^ 2 / 6) := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le (x := q * T) (y := (N : ℝ) ^ 2 / 6) (c := c) s19 s23)
  -- 26. mun:multiply-le x := N²/6 − N/2, y := q·T, from 17, 23
  have s26 : c * ((N : ℝ) ^ 2 / 6 - (N : ℝ) / 2) ≤ c * (q * T) := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le (x := (N : ℝ) ^ 2 / 6 - (N : ℝ) / 2) (y := q * T) (c := c) s17 s23)
  -- 27. calculation
  have s27 : T ≤ Real.pi ^ 2 / 6 := by
    calc T = c * (q * T) := s24.symm
      _ ≤ c * ((N : ℝ) ^ 2 / 6) := s25
      _ = Real.pi ^ 2 / (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 / 6) := by simp (disch := omega) only [hD6]
      _ = Real.pi ^ 2 / 6 := by have hz1 : (N : ℝ) ≠ 0 := (by positivity); field
  -- 28. calculation
  have s28 : Real.pi ^ 2 / 6 - Real.pi ^ 2 * (1 / (2 * (N : ℝ))) ≤ T := by
    calc Real.pi ^ 2 / 6 - Real.pi ^ 2 * (1 / (2 * (N : ℝ))) = Real.pi ^ 2 / (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 / 6 - (N : ℝ) / 2) := by have hz1 : (N : ℝ) ≠ 0 := (by positivity); field
      _ = c * ((N : ℝ) ^ 2 / 6 - (N : ℝ) / 2) := by simp (disch := omega) only [hD6]
      _ ≤ c * (q * T) := s26
      _ = T := s24
  -- 29. inequalities, from H1
  have s29 : m > 0 := by linarith only [hH1]
  -- 30. inequalities
  have s30 : 0 < 3 * m := by linarith only [s29]
  -- 31. inequalities
  have s31 : m ≤ 4 * m := by linarith only [s30]
  -- 32. inequalities, from 31
  have s32 : m ≤ 4 * m + 2 := by linarith only [s31]
  -- 33. calculation
  have s33 : m ≤ 2 * N := by
    calc m ≤ 4 * m + 2 := s32
      _ = 2 * (2 * m + 1) := by ring1
      _ = 2 * N := by simp (disch := omega) only [hD1]
  -- 34. mun:product-positive x := 2, y := N, from 2
  have s34 : 2 * N > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_positive (x := (2 : ℤ)) (y := N) (by norm_num) s2)
  -- 35. mun:reciprocal-order x := m, y := 2N, from 29, 33, 34
  have s35 : 1 / (2 * (N : ℚ)) ≤ 1 / (m : ℚ) := by exact ((Parley.Items.Stdlib.Numbers.mun_reciprocal_order (x := (m : ℚ)) (by exact_mod_cast s29) (y := 2 * (N : ℚ)) (by exact_mod_cast s34))).mp (by exact_mod_cast s33)
  -- 36. mun:multiply-le x := 1/(2N), y := 1/m, c := π², from 20, 35
  have s36 : Real.pi ^ 2 * (1 / (2 * (N : ℝ))) ≤ Real.pi ^ 2 * (1 / (m : ℝ)) := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le (x := 1 / (2 * (N : ℝ))) (y := 1 / (m : ℝ)) (c := Real.pi ^ 2) (show 1 / (2 * (N : ℝ)) ≤ 1 / (m : ℝ) by have hyp := (Rat.cast_le (K := ℝ)).mpr s35; simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at hyp; exact hyp) s20)
  -- 37. inequalities
  have s37 : Real.pi ^ 2 / 6 - Real.pi ^ 2 * (1 / (m : ℝ)) ≤ Real.pi ^ 2 / 6 - Real.pi ^ 2 * (1 / (2 * (N : ℝ))) := by linarith only [s36]
  -- 38. transitivity, from 37, 28
  have s38 : Real.pi ^ 2 / 6 - Real.pi ^ 2 * (1 / (m : ℝ)) ≤ T := by exact le_trans s37 s28
  -- 39. mun:reciprocal-positive x := m, from 29
  have s39 : 1 / (m : ℚ) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_reciprocal_positive (x := (m : ℚ)) (by exact_mod_cast s29))
  -- 40. mun:product-positive x := π², y := 1/m, from 20, 39
  have s40 : Real.pi ^ 2 * (1 / (m : ℝ)) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_positive (x := Real.pi ^ 2) (y := 1 / (m : ℝ)) s20 (show 1 / (m : ℝ) > 0 by have hyp := (Rat.cast_lt (K := ℝ)).mpr s39; simp only [Rat.cast_div, Rat.cast_zero, Rat.cast_one, Rat.cast_intCast] at hyp; exact hyp))
  -- 41. inequalities
  have s41 : Real.pi ^ 2 / 6 ≤ Real.pi ^ 2 / 6 + Real.pi ^ 2 * (1 / (m : ℝ)) := by linarith only [s40]
  -- 42. transitivity, from 27, 41
  have s42 : T ≤ Real.pi ^ 2 / 6 + Real.pi ^ 2 * (1 / (m : ℝ)) := by exact le_trans s27 s41
  -- 43. mun:abs-difference-le x := T, c := π²/6, δ := π²·(1/m), from 38, 42
  have s43 : abs (T - Real.pi ^ 2 / 6) ≤ Real.pi ^ 2 * (1 / (m : ℝ)) := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_le (x := T) (c := Real.pi ^ 2 / 6) (δ := Real.pi ^ 2 * (1 / (m : ℝ))))).mpr ⟨s38, s42⟩
  -- 44. restate D5, 43
  exact s43

end Parley.Proofs.Wiedijk.Basel.PartialSumNearItsLimit
