module

public import PowerTactics
public import Reasoning
public import Batteries.Classes.RatCast
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.FieldSimp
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
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SetNotationForOrder
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.Leibniz.OnePlusSquareNotZero
public import Parley.Proofs.Wiedijk.Leibniz.RemainderBetweenBounds
public import Parley.Proofs.Wiedijk.Leibniz.RemainderFunctions
public import Parley.Stdlib.Sequences.LimitByABound
public import Parley.Stdlib.Sequences.LimitOneOverN
public import Parley.Stdlib.Sequences.SeriesValueFromZero

/-! Written from proofs/wiedijk/leibniz.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.Leibniz.Leibniz

theorem leibniz :
    LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ b : ℤ, 0 < b → b ≥ N → abs ((∑ a ∈ Finset.Icc (0 : ℤ) b, ((-1) ^ a.toNat / (2 * (a : ℝ) + 1) : ℝ)) - L) < ε))) = Real.pi / 4 := by
  have r712_1 : ∀ k : ℤ, 0 ≤ k → 0 < 2 * k + 1 := by intro k h_k; (exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := 2 * k) (mul_nonneg (by norm_num) (h_k))))
  set! t : ℤ → ℚ := fun k : ℤ => (-1) ^ k.toNat / (2 * (k : ℚ) + 1) with hD1
  -- 1. lem:one-plus-square-not-zero
  have s1 : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := by intro x; (exact (Parley.Proofs.Wiedijk.Leibniz.OnePlusSquareNotZero.one_plus_square_not_zero (x := x)))
  -- 2. membership, from D1
  have r719_1 : ∀ k : ℤ, 0 ≤ k → 0 < 2 * k + 1 := by intro k h_k; (exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := 2 * k) (mul_nonneg (by norm_num) (h_k))))
  -- 3. lem:remainder-functions, from D1
  have r723_1 : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := by exact s1
  have s3 : ∀ n : ℤ, 0 ≤ n → (∃ F : ℝ → ℝ, Set.MapsTo F (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((F 0 = 0 ∧ Real.pi / 4 - (∑ k ∈ Finset.Icc (0 : ℤ) n, ((t k : ℝ) : ℝ)) = (-1) ^ (n + 1).toNat * F 1) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((F a - F x) / (a - x) - x ^ (2 * (n + 1)).toNat / (1 + x ^ 2)) < ε))))) := by exact (Parley.Proofs.Wiedijk.Leibniz.RemainderFunctions.remainder_functions (t := (fun k : ℤ => (-1) ^ k.toNat / (2 * (k : ℚ) + 1))) (fun _ _ => rfl) (g := (fun n : ℤ => (fun x : ℝ => x ^ (2 * n).toNat / (1 + x ^ 2)))) (fun _ _ _ => rfl))
  -- 4. proof
  have s4 : ∀ n : ℤ, 0 < n → abs ((∑ k ∈ Finset.Icc (0 : ℤ) n, ((t k : ℝ) : ℝ)) - Real.pi / 4) ≤ 1 / (n : ℝ) := by
    intro n hK1
    -- 4.1. instantiate n := n in line 3
    have r731_1 : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := by exact s1
    have s4_1 : ∃ F : ℝ → ℝ, Set.MapsTo F (Set.univ : Set ℝ) (Set.univ : Set ℝ) ∧ ((F 0 = 0 ∧ Real.pi / 4 - (∑ k ∈ Finset.Icc (0 : ℤ) n, ((t k : ℝ) : ℝ)) = (-1) ^ (n + 1).toNat * F 1) ∧ (∀ x : ℝ, ∀ ε : ℝ, ε > 0 → (∃ δ : ℝ, (δ > 0 ∧ (Set.Ioo (x - δ) (x + δ) : Set ℝ) ⊆ (Set.univ : Set ℝ)) ∧ (∀ a : ℝ, 0 < abs (a - x) ∧ abs (a - x) < δ → abs ((F a - F x) / (a - x) - x ^ (2 * (n + 1)).toNat / (1 + x ^ 2)) < ε)))) := by exact (s3 n (le_of_lt hK1))
    -- 4.2. obtain F from line 4.1
    obtain ⟨F, _, ⟨⟨s4_2a, s4_2b⟩, s4_2c⟩⟩ := s4_1
    -- 4.3. lem:remainder-between-bounds m := 2(n + 1), from 4.2
    have s4_3a : 0 ≤ F 1 := by exact (Parley.Proofs.Wiedijk.Leibniz.RemainderBetweenBounds.remainder_between_bounds (m := 2 * (n + 1)) (mul_nonneg (by norm_num) (add_nonneg (le_of_lt hK1) (by norm_num))) (F := F) s4_2a s4_2c).1
    have s4_3b : F 1 ≤ 1 / (2 * ((n : ℝ) + 1) + 1) := by
      have hI : F 1 ≤ 1 / (2 * ((n : ℝ) + 1) + 1) := by (have hyp := ((Parley.Proofs.Wiedijk.Leibniz.RemainderBetweenBounds.remainder_between_bounds (m := 2 * (n + 1)) (mul_nonneg (by norm_num) (add_nonneg (le_of_lt hK1) (by norm_num))) (F := F) s4_2a s4_2c).2); push_cast at hyp ⊢; exact hyp)
      exact hI
    -- 4.4. membership, from 4.2
    -- 4.5. mun:sum-real a := 0, b := n
    -- 4.6. algebra, from 4.2, 4.5
    have s4_6 : (∑ k ∈ Finset.Icc (0 : ℤ) n, ((t k : ℝ) : ℝ)) - Real.pi / 4 = -((-1) ^ (n + 1).toNat * F 1) := by linear_combination ((-16) / (((4 : ℝ)) * ((4 : ℝ)))) * s4_2b
    -- 4.7. calculation
    have s4_7 : (abs (-1) : ℤ) = 1 := by
      calc (abs (-1) : ℤ) = abs 1 := by exact (Parley.Items.Stdlib.Numbers.mun_abs_negative (x := (1 : ℤ)))
        _ = 1 := by exact Parley.Items.Stdlib.Numbers.mun_abs_one
    -- 4.8. calculation
    have s4_8 : (abs ((-1) ^ (n + 1).toNat) : ℤ) = 1 := by
      calc (abs ((-1) ^ (n + 1).toNat) : ℤ) = abs (-1) ^ (n + 1).toNat := by exact (Parley.Items.Stdlib.Numbers.mun_abs_power (x := (-1 : ℤ)) (n := n + 1) (add_nonneg (le_of_lt hK1) (by norm_num)))
        _ = 1 ^ (n + 1).toNat := congrArg (fun u : ℤ => u ^ (n + 1).toNat) s4_7
        _ = 1 := by (have hyp := (Parley.Items.Stdlib.Numbers.mun_one_power (m := n + 1)); simp only [parley_zpow_toNat (n := n + 1) (h := add_nonneg (le_of_lt hK1) (by norm_num))] at hyp ⊢; exact_mod_cast hyp)
    -- 4.9. def:abs x := F(1), from 4.3, 4.4
    have s4_9 : abs (F 1) = F 1 := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := F 1)) s4_3a
    -- 4.10. calculation
    have s4_10 : abs ((∑ k ∈ Finset.Icc (0 : ℤ) n, ((t k : ℝ) : ℝ)) - Real.pi / 4) = F 1 := by
      calc abs ((∑ k ∈ Finset.Icc (0 : ℤ) n, ((t k : ℝ) : ℝ)) - Real.pi / 4) = abs (-((-1) ^ (n + 1).toNat * F 1)) := congrArg (fun u : ℝ => abs u) s4_6
        _ = abs ((-1) ^ (n + 1).toNat * F 1) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_negative (x := (-1) ^ (n + 1).toNat * F 1))
        _ = abs ((-1) ^ (n + 1).toNat) * abs (F 1) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_product (x := ((-1) ^ (n + 1).toNat : ℝ)) (y := F 1))
        _ = 1 * abs (F 1) := by
            have e_w : (abs ((-1) ^ (n + 1).toNat) : ℝ) = 1 := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s4_8; push_cast at hyp ⊢; linear_combination hyp
            exact congrArg (fun u : ℝ => u * abs (F 1)) e_w
        _ = 1 * F 1 := congrArg (fun u : ℝ => 1 * u) s4_9
        _ = F 1 := by
            refine (show 1 * F 1 = F 1 ↔ F 1 = F 1 by simp only [one_mul]).mpr ?_
            ring1
    -- 4.11. inequalities, from K1
    have s4_11 : n ≤ 2 * (n + 1) + 1 := by linarith only [hK1]
    -- 4.12. mun:reciprocal-order x := n, y := 2(n + 1) + 1, from 4.11
    have r778_1 : n > 0 := by linarith only [hK1]
    have r778_2 : 2 * (n + 1) + 1 > 0 := by linarith only [hK1, hK1]
    have s4_12 : 1 / (2 * ((n : ℚ) + 1) + 1) ≤ 1 / (n : ℚ) := by exact ((Parley.Items.Stdlib.Numbers.mun_reciprocal_order (x := (n : ℚ)) (by exact_mod_cast r778_1) (y := 2 * ((n : ℚ) + 1) + 1) (by exact_mod_cast r778_2))).mp (by exact_mod_cast s4_11)
    -- 4.13. transitivity, from 4.10, 4.3, 4.12
    exact le_trans (Eq.trans_le s4_10 s4_3b) (show 1 / (2 * ((n : ℝ) + 1) + 1) ≤ 1 / (n : ℝ) by have hyp := (Rat.cast_le (K := ℝ)).mpr s4_12; simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at hyp; exact hyp)
  -- 5. thm:limit-one-over-n
  have s5 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (1 / (a : ℝ) - 0) < ε)) := by exact Parley.Stdlib.Sequences.LimitOneOverN.limit_one_over_n
  -- 6. membership
  -- 7. proof
  -- what this block shows, Lean's types give
  -- 8. thm:limit-by-a-bound a := (n ∈ ℕ ↦ Σ(k = 0 to n) t(k)), e := (n ∈ ℕ ↦ 1/n), L := π/4, from 4, 5
  have s8 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (0 : ℤ) a, ((t k : ℝ) : ℝ)) - Real.pi / 4) < ε)) := by exact (Parley.Stdlib.Sequences.LimitByABound.limit_by_a_bound (a := (fun n : ℤ => ∑ k ∈ Finset.Icc (0 : ℤ) n, ((t k : ℝ) : ℝ))) (e := (fun n : ℤ => 1 / (n : ℝ))) (L := Real.pi / 4) s4 s5)
  -- 9. thm:series-value-from-zero L := π/4, from D1, 2, 8
  have s9 : LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (0 : ℤ) a, ((t k : ℝ) : ℝ)) - L) < ε))) = Real.pi / 4 := (Parley.Stdlib.Sequences.SeriesValueFromZero.series_value_from_zero (t := (fun x : ℤ => ((t (x : ℤ) : ℚ) : ℝ))) (L := Real.pi / 4) s8)
  -- 10. restate D1, 9
  (have hyp := s9; simp only [hD1] at hyp ⊢; push_cast at hyp ⊢; exact hyp)

end Parley.Proofs.Wiedijk.Leibniz.Leibniz
