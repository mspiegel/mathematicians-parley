module

public import Functions
public import Reasoning
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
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
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sequences
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Setmm.HalvesSeries.PowerOfTwoAbove
public import Parley.Stdlib.Sequences.SeriesValue

/-! Written from proofs/setmm/halves-series.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.HalvesSeries.HalvesSeries

theorem halves_series :
    LeanBridges.Reasoning.the (Set.univ : Set ℝ) (fun L => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ b : ℤ, 0 < b → b ≥ N → abs ((∑ a ∈ Finset.Icc (1 : ℤ) b, (1 / 2 ^ a.toNat : ℝ)) - L) < ε))) = 1 := by
  -- 1. induction on m starting at 1
  have s1 : ∀ m : ℤ, 0 < m → (∑ k ∈ Finset.Icc (1 : ℤ) m, (1 / 2 ^ k.toNat : ℚ)) = 1 - 1 / 2 ^ m.toNat := by
    intro m h_m
    replace h_m : 1 ≤ m := by omega
    induction m, h_m using LeanBridges.Functions.le_induction with
    | base =>
      -- 1.1. calculation
      have s1_1 : (∑ k ∈ Finset.Icc (1 : ℤ) (1 : ℤ), (1 / 2 ^ k.toNat : ℚ)) = 1 - 1 / 2 ^ 1 := by
        calc (∑ k ∈ Finset.Icc (1 : ℤ) (1 : ℤ), (1 / 2 ^ k.toNat : ℚ)) = 1 / 2 ^ 1 := by
              have hI : (∑ b ∈ Finset.Icc (1 : ℤ) (1 : ℤ), (1 / 2 ^ b.toNat : ℚ)) = 1 / 2 ^ 1 := by exact ((Parley.Items.Stdlib.Sums.mun_sum_single (t := (fun k : ℤ => (1 / 2 ^ k.toNat : ℚ))) (a := (1 : ℤ))))
              exact hI
          _ = 1 - 1 / 2 ^ 1 := by norm_num
      simpa only [Int.reduceToNat, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using s1_1
    | succ m hK1 hIH =>
      -- 1.2. mun:sum-extended a := 1, n := m
      have r67_1 : m ≥ 1 := by linarith only [lt_of_lt_of_le zero_lt_one hK1]
      have s1_2 : (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), (1 / 2 ^ k.toNat : ℚ)) = (∑ k ∈ Finset.Icc (1 : ℤ) m, (1 / 2 ^ k.toNat : ℚ)) + 1 / 2 ^ (m + 1).toNat := by exact (Parley.Items.Stdlib.Sums.mun_sum_extended (t := (fun k : ℤ => (1 / 2 ^ k.toNat : ℚ))) (a := (1 : ℤ)) (n := m) r67_1)
      -- 1.3. substitute Σ(k = 1 to m) 1/2ᵏ = 1 − 1/2ᵐ (IH) into line 1.2
      have s1_3 : (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), (1 / 2 ^ k.toNat : ℚ)) = 1 - 1 / 2 ^ m.toNat + 1 / 2 ^ (m + 1).toNat := Eq.subst (motive := (fun t : ℚ => (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), (1 / 2 ^ k.toNat : ℚ)) = t + 1 / 2 ^ (m + 1).toNat)) hIH s1_2
      -- 1.4. mun:exponent-step a := 2
      have s1_4 : (2 ^ (m + 1).toNat : ℤ) = 2 ^ m.toNat * 2 := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := (2 : ℤ)) (m := m) (le_of_lt (lt_of_lt_of_le zero_lt_one hK1)))
      -- 1.5. substitute 2ᵐ⁺¹ = 2ᵐ·2 (line 1.4)
      have s1_5 : (1 / 2 ^ (m + 1).toNat : ℚ) = 1 / (2 ^ m.toNat * 2) := by
        have e_w : (2 ^ (m + 1).toNat : ℚ) = 2 ^ m.toNat * 2 := by have hyp := congrArg (fun x : ℤ => (x : ℚ)) s1_4; push_cast at hyp ⊢; linear_combination hyp
        (have hyp := congrArg (fun t : ℚ => 1 / t) e_w; push_cast at hyp ⊢; exact_mod_cast hyp)
      -- 1.6. calculation
      calc (∑ k ∈ Finset.Icc (1 : ℤ) (m + 1), (1 / 2 ^ k.toNat : ℚ)) = 1 - 1 / 2 ^ m.toNat + 1 / 2 ^ (m + 1).toNat := s1_3
        _ = 1 - 1 / 2 ^ m.toNat + 1 / (2 ^ m.toNat * 2) := congrArg (fun t : ℚ => 1 - 1 / 2 ^ m.toNat + t) s1_5
        _ = 1 - 1 / (2 ^ m.toNat * 2) := by have hz1 : (2 ^ m.toNat : ℚ) ≠ 0 := (by positivity); field
        _ = 1 - 1 / 2 ^ (m + 1).toNat := congrArg (fun t : ℚ => 1 - t) s1_5.symm
  -- 2. proof
  have s2 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / 2 ^ k.toNat : ℝ)) - 1) < ε)) := by
    intro ε
    intro hA1
    -- 2.1. obtain N: thm:archimedean x := ε, from A1
    obtain ⟨N, s2_1a, s2_1b⟩ := (Parley.Items.Stdlib.Numbers.thm_archimedean (x := ε) hA1)
    -- 2.2. proof
    have s2_2 : ∀ n : ℤ, 0 < n → n ≥ N → abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / 2 ^ k.toNat : ℝ)) - 1) < ε := by
      intro n hK3
      intro hA2
      -- 2.2.1. mun:power-nat a := 2, m := n
      have s2_2_1 : (0 : ℤ) < 2 ^ n.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_nat (a := (2 : ℤ)) (by norm_num) (m := n) (le_of_lt hK3))
      -- 2.2.2. lem:power-of-two-above
      have s2_2_2 : n ≤ 2 ^ n.toNat := by exact (Parley.Proofs.Setmm.HalvesSeries.PowerOfTwoAbove.power_of_two_above (n := n) hK3)
      -- 2.2.3. transitivity, from A2, 2.2.2
      have s2_2_3 : N ≤ 2 ^ n.toNat := by exact le_trans hA2 s2_2_2
      -- 2.2.4. mun:reciprocal-order x := N, y := 2ⁿ, from 2.2.3
      have r109_1 : N > 0 := by linarith only [s2_1a]
      have r109_2 : (2 ^ n.toNat : ℤ) > 0 := by linarith only [s2_2_1]
      have s2_2_4 : 1 / 2 ^ n.toNat ≤ 1 / (N : ℚ) := by exact ((Parley.Items.Stdlib.Numbers.mun_reciprocal_order (x := (N : ℚ)) (by exact_mod_cast r109_1) (y := (2 ^ n.toNat : ℚ)) (by exact_mod_cast r109_2))).mp (by exact_mod_cast s2_2_3)
      -- 2.2.5. transitivity, from 2.2.4, 2.1
      have s2_2_5 : 1 / 2 ^ n.toNat < ε := by exact lt_of_le_of_lt (show 1 / 2 ^ n.toNat ≤ 1 / (N : ℝ) by have hyp := (Rat.cast_le (K := ℝ)).mpr s2_2_4; simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat, Rat.cast_intCast] at hyp; exact hyp) s2_1b
      -- 2.2.6. mun:reciprocal-positive x := 2ⁿ
      have r117_1 : (2 ^ n.toNat : ℤ) > 0 := by linarith only [s2_2_1]
      have s2_2_6 : (1 / 2 ^ n.toNat : ℚ) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_reciprocal_positive (x := (2 ^ n.toNat : ℚ)) (by exact_mod_cast r117_1))
      -- 2.2.7. inequalities
      have s2_2_7 : 1 - ε < 1 - 1 / 2 ^ n.toNat := by linarith only [s2_2_5]
      -- 2.2.8. inequalities
      have s2_2_8 : (-(1 / 2 ^ n.toNat) : ℚ) < 0 := by linarith only [s2_2_6]
      -- 2.2.9. transitivity, from 2.2.8, A1
      have s2_2_9 : -(1 / 2 ^ n.toNat) < ε := by exact lt_trans (show (-(1 / 2 ^ n.toNat) : ℝ) < 0 by have hyp := (Rat.cast_lt (K := ℝ)).mpr s2_2_8; simp only [Rat.cast_div, Rat.cast_neg, Rat.cast_pow, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat] at hyp; exact hyp) hA1
      -- 2.2.10. inequalities
      have s2_2_10 : 1 - 1 / 2 ^ n.toNat < 1 + ε := by linarith only [s2_2_9]
      -- 2.2.11. join 2.2.7, 2.2.10
      have s2_2_11 : 1 - ε < 1 - 1 / 2 ^ n.toNat ∧ 1 - 1 / 2 ^ n.toNat < 1 + ε := ⟨s2_2_7, s2_2_10⟩
      -- 2.2.12. mun:abs-difference-lt x := 1 − 1/2ⁿ, c := 1, δ := ε, from 2.2.11
      have s2_2_12 : abs (1 - 1 / 2 ^ n.toNat - 1) < ε := ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := (1 - 1 / 2 ^ n.toNat : ℝ)) (c := (1 : ℝ)) (δ := ε))).mpr ⟨s2_2_11.1, s2_2_11.2⟩
      -- 2.2.13. substitute
      have c1 : 1 - 1 / 2 ^ n.toNat = (∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / 2 ^ k.toNat : ℚ)) := by exact (s1 n hK3).symm
      have row1 : abs ((∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / 2 ^ k.toNat : ℝ)) - 1) < ε := by
        have e_w : 1 - 1 / 2 ^ n.toNat = (∑ k ∈ Finset.Icc (1 : ℤ) n, (1 / 2 ^ k.toNat : ℝ)) := by have hyp := congrArg (fun x : ℚ => (x : ℝ)) c1; push_cast at hyp ⊢; linear_combination hyp
        exact Eq.subst (motive := (fun t : ℝ => abs (t - 1) < ε)) e_w s2_2_12
      exact row1
    -- 2.3. exhibit, from 2.2
    exact ⟨N, s2_1a, s2_2⟩
  -- 3. def:sequence-limit x := (n ∈ ℕ ↦ Σ(k = 1 to n) 1/2ᵏ), L := 1, from 2
  have s3 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((∑ k ∈ Finset.Icc (1 : ℤ) a, (1 / 2 ^ k.toNat : ℝ)) - 1) < ε)) := s2
  -- 4. proof
  -- what this block shows, Lean's types give
  -- 5. thm:series-value t := (k ∈ ℕ ↦ 1/2ᵏ), L := 1, from 3
  exact (Parley.Stdlib.Sequences.SeriesValue.series_value (t := (fun k : ℤ => 1 / 2 ^ k.toNat)) (L := (1 : ℝ)) s3)

end Parley.Proofs.Setmm.HalvesSeries.HalvesSeries
