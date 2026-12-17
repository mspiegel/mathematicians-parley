module

public import Counting
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Core
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Defs
public import Parley.Items.Stdlib.Calculus
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Hammack.TwoPowerOverFactorial.FactorialBeatsPower

/-! Written from proofs/hammack/two-power-over-factorial.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.TwoPowerOverFactorial.TwoPowerOverFactorial

theorem two_power_over_factorial (a : ℤ → ℝ) (hH2 : ∀ n : ℤ, 0 < n → a n = 2 ^ n.toNat / (LeanBridges.Counting.factorial n : ℝ)) :
    Filter.Tendsto (fun n : ℤ => (a n : ℝ)) Filter.atTop (nhds 0) := by
  -- the theorem. proof
  have hG : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ n : ℤ, 0 < n → n ≥ N → abs (a n) < ε)) := by
    intro ε
    intro hA1
    -- 1. inequalities
    have s1 : ε / 4 > 0 := by linarith only [hA1]
    -- 2. obtain N: thm:archimedean x := ε/4, from 1
    obtain ⟨N, s2a, s2b⟩ := (Parley.Items.Stdlib.Numbers.thm_archimedean (x := ε / 4) s1)
    -- 3. proof
    have s3 : ∀ n : ℤ, 0 < n → n ≥ N → abs (a n) < ε := by
      intro n hK2
      intro hA2
      -- 3.1. mun:factorial-nat
      have s3_1 : 0 < (LeanBridges.Counting.factorial n : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_factorial_nat (n := n) (le_of_lt hK2))
      -- 3.2. lem:factorial-beats-power
      have s3_2 : n * 2 ^ n.toNat ≤ 4 * (LeanBridges.Counting.factorial n : ℤ) := by exact (Parley.Proofs.Hammack.TwoPowerOverFactorial.FactorialBeatsPower.factorial_beats_power (n := n) hK2)
      -- 3.3. mun:product-positive x := n, y := n!, from 3.1
      have r129_1 : n > 0 := by linarith only [hK2]
      have s3_3 : n * (LeanBridges.Counting.factorial n : ℤ) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_positive (x := n) (y := (LeanBridges.Counting.factorial n : ℤ)) r129_1 s3_1)
      -- 3.4. calculation
      have s3_4 : 2 ^ n.toNat / (LeanBridges.Counting.factorial n : ℚ) ≤ 4 / (n : ℚ) := by
        calc 2 ^ n.toNat / (LeanBridges.Counting.factorial n : ℚ) = (n : ℚ) * 2 ^ n.toNat / ((n : ℚ) * (LeanBridges.Counting.factorial n : ℚ)) := by have hz1 : (LeanBridges.Counting.factorial n : ℚ) ≠ 0 := (by positivity); have hz2 : (n : ℚ) ≠ 0 := (by positivity); field
          _ ≤ 4 * (LeanBridges.Counting.factorial n : ℚ) / ((n : ℚ) * (LeanBridges.Counting.factorial n : ℚ)) := by exact (Parley.Items.Stdlib.Numbers.mun_divide_le (x := (n : ℚ) * 2 ^ n.toNat) (y := 4 * (LeanBridges.Counting.factorial n : ℚ)) (c := (n : ℚ) * (LeanBridges.Counting.factorial n : ℚ)) (by exact_mod_cast s3_2) (by exact_mod_cast s3_3))
          _ = 4 / (n : ℚ) := by have hz1 : (n : ℚ) ≠ 0 := (by positivity); have hz2 : (LeanBridges.Counting.factorial n : ℚ) ≠ 0 := (by positivity); field
      -- 3.5. mun:reciprocal-order x := N, y := n, from A2
      have r139_1 : N > 0 := by linarith only [s2a]
      have r139_2 : n > 0 := by linarith only [hK2]
      have s3_5 : 1 / (n : ℚ) ≤ 1 / (N : ℚ) := by exact ((Parley.Items.Stdlib.Numbers.mun_reciprocal_order (x := (N : ℚ)) (by exact_mod_cast r139_1) (y := (n : ℚ)) (by exact_mod_cast r139_2))).mp (by exact_mod_cast ge_iff_le.mp hA2)
      -- 3.6. inequalities
      have s3_6 : 4 / (n : ℚ) ≤ 4 / (N : ℚ) := by linarith only [s3_5, div_eq_mul_one_div (4 : ℚ) ((n : ℚ)), div_eq_mul_one_div (4 : ℚ) ((N : ℚ))]
      -- 3.7. inequalities
      have s3_7 : 4 / (N : ℝ) < ε := by linarith only [s2b, div_eq_mul_one_div (4 : ℝ) ((N : ℝ))]
      -- 3.8. mun:power-nat a := 2, m := n
      have s3_8 : (0 : ℤ) < 2 ^ n.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_nat (a := (2 : ℤ)) (by norm_num) (m := n) (le_of_lt hK2))
      -- 3.9. mun:quotient-positive x := 2^n, y := n!, from 3.1
      have r157_1 : (2 ^ n.toNat : ℤ) > 0 := by linarith only [s3_8]
      have s3_9 : 2 ^ n.toNat / (LeanBridges.Counting.factorial n : ℚ) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_positive (x := (2 ^ n.toNat : ℚ)) (y := (LeanBridges.Counting.factorial n : ℚ)) (by exact_mod_cast r157_1) (by exact_mod_cast s3_1))
      -- 3.10. transitivity, from 3.9, H2
      have s3_10 : 0 < a n := by exact LT.lt.trans_eq (show 2 ^ n.toNat / (LeanBridges.Counting.factorial n : ℝ) > 0 by have h := (Rat.cast_lt (K := ℝ)).mpr s3_9; simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_natCast] at h; exact h) (hH2 n hK2).symm
      -- 3.11. inequalities
      have s3_11 : 0 - ε < 0 := by linarith only [hA1]
      -- 3.12. transitivity, from 3.11, 3.10
      have s3_12 : 0 - ε < a n := by exact lt_trans s3_11 s3_10
      -- 3.13. transitivity, from H2, 3.4, 3.6, 3.7
      have s3_13 : a n < ε := by exact lt_of_le_of_lt (le_trans (Eq.trans_le (hH2 n hK2) (show 2 ^ n.toNat / (LeanBridges.Counting.factorial n : ℝ) ≤ 4 / (n : ℝ) by have h := (Rat.cast_le (K := ℝ)).mpr s3_4; simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_natCast] at h; exact h)) (show 4 / (n : ℝ) ≤ 4 / (N : ℝ) by have h := (Rat.cast_le (K := ℝ)).mpr s3_6; simp only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_intCast] at h; exact h)) s3_7
      -- 3.14. join 3.12, 3.13
      have s3_14 : 0 - ε < a n ∧ a n < ε := ⟨s3_12, s3_13⟩
      -- 3.15. mun:abs-difference-lt x := a(n), c := 0, δ := ε, from 3.14
      simpa only [sub_zero] using ((Parley.Items.Stdlib.Numbers.mun_abs_difference_lt (x := a n) (c := (0 : ℝ)) (δ := ε))).mpr ⟨s3_14.1, by simpa only [zero_add] using s3_14.2⟩
    -- 4. exhibit, from 3
    exact ⟨N, s2a, s3⟩
  -- the suffices line. def:tends-to L := 0, from G, H1
  exact ((Parley.Items.Stdlib.Calculus.def_tends_to (x := a) (L := (0 : ℝ)))).mpr (by simpa only [sub_zero] using hG)

end Parley.Proofs.Hammack.TwoPowerOverFactorial.TwoPowerOverFactorial
