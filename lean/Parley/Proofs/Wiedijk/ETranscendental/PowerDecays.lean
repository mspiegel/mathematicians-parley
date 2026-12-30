module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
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
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Logarithms
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Wiedijk.ETranscendental.ExpPower
public import Parley.Stdlib.Sequences.LimitByABound
public import Parley.Stdlib.Sequences.LimitMultiple
public import Parley.Stdlib.Sequences.LimitOneOverN

/-! Written from proofs/wiedijk/e-transcendental.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.ETranscendental.PowerDecays

lemma power_decays (q : ℤ) (hH1 : 0 ≤ q) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((a : ℝ) ^ q.toNat * Real.exp (-(a : ℝ)) - 0) < ε))) := by
  have hD3_kind : 0 < q + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := q) hH1)
  set! m : ℤ := q + 1 with hD3
  have hD3_pos := hD3_kind
  have hD4_kind : 0 < m ^ m.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_nat (a := m) hD3_pos (m := m) (le_of_lt hD3_pos))
  set! K : ℤ := m ^ m.toNat with hD4
  have hD4_pos := hD4_kind
  -- 1. proof
  have s1 : ∀ n : ℤ, 0 < n → abs ((n : ℝ) ^ q.toNat * Real.exp (-(n : ℝ)) - 0) ≤ (K : ℝ) * (1 / (n : ℝ)) := by
    intro n hK1
    -- 1.1. thm:one-plus-at-most-exp x := n/m
    have s1_1 : 1 + (n : ℝ) / (m : ℝ) ≤ Real.exp ((n : ℝ) / (m : ℝ)) := by exact (Parley.Items.Stdlib.Logarithms.thm_one_plus_at_most_exp (x := (n : ℝ) / (m : ℝ)))
    -- 1.2. inequalities, from 1.1
    have s1_2 : (n : ℝ) / (m : ℝ) < Real.exp ((n : ℝ) / (m : ℝ)) := by linarith only [s1_1]
    -- 1.3. mun:quotient-nonneg x := n, y := m
    have r163_1 : n ≥ 0 := by linarith only [hK1]
    have r163_2 : m > 0 := by linarith only [hD3_pos, hD3]
    have s1_3 : 0 ≤ (n : ℚ) / (m : ℚ) := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_nonneg (x := (n : ℚ)) (y := (m : ℚ)) (by exact_mod_cast r163_1) (by exact_mod_cast r163_2))
    -- 1.4. mun:power-less x := n/m, y := exp(n/m), n := m, from 1.2, 1.3
    have s1_4 : ((n : ℝ) / (m : ℝ)) ^ m.toNat < Real.exp ((n : ℝ) / (m : ℝ)) ^ m.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_less (x := (n : ℝ) / (m : ℝ)) (y := Real.exp ((n : ℝ) / (m : ℝ))) (n := m) hD3_pos (show 0 ≤ (n : ℝ) / (m : ℝ) by have hyp := (Rat.cast_le (K := ℝ)).mpr s1_3; simp only [Rat.cast_div, Rat.cast_zero, Rat.cast_intCast] at hyp; exact hyp) s1_2)
    -- 1.5. lem:exp-power x := n/m
    have s1_5 : ∀ j : ℤ, 0 ≤ j → Real.exp ((n : ℝ) / (m : ℝ)) ^ j.toNat = Real.exp ((j : ℝ) * ((n : ℝ) / (m : ℝ))) := by exact (Parley.Proofs.Wiedijk.ETranscendental.ExpPower.exp_power (x := (n : ℝ) / (m : ℝ)))
    -- 1.6. instantiate j := m in line 1.5
    have s1_6 : Real.exp ((n : ℝ) / (m : ℝ)) ^ m.toNat = Real.exp ((m : ℝ) * ((n : ℝ) / (m : ℝ))) := by exact (s1_5 m (le_of_lt hD3_pos))
    -- 1.7. substitute
    have s1_7 : ((n : ℝ) / (m : ℝ)) ^ m.toNat < Real.exp (n : ℝ) := by
      have c1 : Real.exp ((n : ℝ) / (m : ℝ)) ^ m.toNat = Real.exp ((m : ℝ) * ((n : ℝ) / (m : ℝ))) := congrArg (fun t : ℝ => t) s1_6
      have row1 : ((n : ℝ) / (m : ℝ)) ^ m.toNat < Real.exp ((m : ℝ) * ((n : ℝ) / (m : ℝ))) := Eq.subst (motive := (fun t : ℝ => ((n : ℝ) / (m : ℝ)) ^ m.toNat < t)) c1 s1_4
      have c2 : (m : ℚ) * ((n : ℚ) / (m : ℚ)) = (n : ℚ) := by have hz1 : (m : ℚ) ≠ 0 := (by positivity); field
      have row2 : ((n : ℝ) / (m : ℝ)) ^ m.toNat < Real.exp (n : ℝ) := by
        have e_w : (m : ℝ) * ((n : ℝ) / (m : ℝ)) = (n : ℝ) := by have hyp := congrArg (fun x : ℚ => (x : ℝ)) c2; push_cast at hyp; linear_combination hyp
        exact Eq.subst (motive := (fun t : ℝ => ((n : ℝ) / (m : ℝ)) ^ m.toNat < Real.exp t)) e_w row1
      exact row2
    -- 1.8. inequalities, from D4
    have s1_8 : K > 0 := by linarith only [hD4_pos, hD4]
    -- 1.9. algebra
    have s1_9 : (n : ℚ) = (m : ℚ) * ((n : ℚ) / (m : ℚ)) := by have hz1 : (m : ℚ) ≠ 0 := (by positivity); field
    -- 1.10. calculation
    have s1_10 : (n : ℚ) ^ m.toNat = (K : ℚ) * ((n : ℚ) / (m : ℚ)) ^ m.toNat := by
      calc (n : ℚ) ^ m.toNat = ((m : ℚ) * ((n : ℚ) / (m : ℚ))) ^ m.toNat := congrArg (fun t : ℚ => t ^ m.toNat) s1_9
        _ = (m : ℚ) ^ m.toNat * ((n : ℚ) / (m : ℚ)) ^ m.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_of_product (a := (m : ℚ)) (b := (n : ℚ) / (m : ℚ)) (n := m) (le_of_lt hD3_pos))
        _ = (K : ℚ) * ((n : ℚ) / (m : ℚ)) ^ m.toNat := by simp (disch := omega) only [hD4]; push_cast; norm_num
    -- 1.11. calculation
    have s1_11 : n ^ m.toNat = n ^ q.toNat * n := by
      calc n ^ m.toNat = n ^ (q + 1).toNat := by simp (disch := omega) only [hD3]
        _ = n ^ q.toNat * n := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := n) (m := q) hH1)
    -- 1.12. calculation
    have s1_12 : (n : ℝ) ^ q.toNat * (n : ℝ) < (K : ℝ) * Real.exp (n : ℝ) := by
      calc (n : ℝ) ^ q.toNat * (n : ℝ) = (n : ℝ) ^ m.toNat := by exact_mod_cast s1_11.symm
        _ = (K : ℝ) * ((n : ℝ) / (m : ℝ)) ^ m.toNat := (show (n : ℝ) ^ m.toNat = (K : ℝ) * ((n : ℝ) / (m : ℝ)) ^ m.toNat by have hyp := (Rat.cast_inj (α := ℝ)).mpr s1_10; simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_intCast] at hyp; exact hyp)
        _ < (K : ℝ) * Real.exp (n : ℝ) := by exact ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := ((n : ℝ) / (m : ℝ)) ^ m.toNat) (y := Real.exp (n : ℝ)) (c := (K : ℝ)) (by exact_mod_cast s1_8))).mp s1_7
    -- 1.13. mun:exp-positive x := −n
    have s1_13 : Real.exp (-(n : ℝ)) > 0 := by exact (Parley.Items.Stdlib.Logarithms.mun_exp_positive (x := -(n : ℝ)))
    -- 1.14. calculation
    have s1_14 : Real.exp (-(n : ℝ)) * Real.exp (n : ℝ) = 1 := by
      calc Real.exp (-(n : ℝ)) * Real.exp (n : ℝ) = Real.exp (-(n : ℝ) + (n : ℝ)) := by
            have hI : Real.exp (-(n : ℝ) + (n : ℝ)) = Real.exp (-(n : ℝ)) * Real.exp (n : ℝ) := by (have hyp := ((Parley.Items.Stdlib.Logarithms.mun_exp_sum (a := -(n : ℂ)) (b := (n : ℂ)))); simp only [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_neg, ← Complex.ofReal_intCast] at hyp; exact_mod_cast hyp)
            exact hI.symm
        _ = Real.exp (0 : ℝ) := by rw [show Real.exp (-(n : ℝ) + (n : ℝ)) = Real.exp (0 : ℝ) by ring_nf]
        _ = 1 := by
            have hv1 : Real.exp (0 : ℝ) = 1 := by rw [Real.exp_zero]
            linear_combination hv1
    -- 1.15. calculation
    have s1_15 : (n : ℝ) ^ q.toNat * Real.exp (-(n : ℝ)) * (n : ℝ) < (K : ℝ) := by
      calc (n : ℝ) ^ q.toNat * Real.exp (-(n : ℝ)) * (n : ℝ) = Real.exp (-(n : ℝ)) * ((n : ℝ) ^ q.toNat * (n : ℝ)) := by ring1
        _ < Real.exp (-(n : ℝ)) * ((K : ℝ) * Real.exp (n : ℝ)) := by exact ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := (n : ℝ) ^ q.toNat * (n : ℝ)) (y := (K : ℝ) * Real.exp (n : ℝ)) (c := Real.exp (-(n : ℝ))) s1_13)).mp s1_12
        _ = (K : ℝ) := by linear_combination ((K : ℝ)) * s1_14
    -- 1.16. mun:reciprocal-positive x := n
    have r221_1 : n > 0 := by linarith only [hK1]
    have s1_16 : 1 / (n : ℚ) > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_reciprocal_positive (x := (n : ℚ)) (by exact_mod_cast r221_1))
    -- 1.17. calculation
    have s1_17 : (n : ℝ) ^ q.toNat * Real.exp (-(n : ℝ)) < (K : ℝ) * (1 / (n : ℝ)) := by
      calc (n : ℝ) ^ q.toNat * Real.exp (-(n : ℝ)) = 1 / (n : ℝ) * ((n : ℝ) ^ q.toNat * Real.exp (-(n : ℝ)) * (n : ℝ)) := by have hz1 : (n : ℝ) ≠ 0 := (by positivity); field
        _ < 1 / (n : ℝ) * (K : ℝ) := by exact ((Parley.Items.Stdlib.Numbers.mun_less_scaled (x := (n : ℝ) ^ q.toNat * Real.exp (-(n : ℝ)) * (n : ℝ)) (y := (K : ℝ)) (c := 1 / (n : ℝ)) (show 1 / (n : ℝ) > 0 by have hyp := (Rat.cast_lt (K := ℝ)).mpr s1_16; simp only [Rat.cast_div, Rat.cast_zero, Rat.cast_one, Rat.cast_intCast] at hyp; exact hyp))).mp s1_15
        _ = (K : ℝ) * (1 / (n : ℝ)) := by have hz1 : (n : ℝ) ≠ 0 := (by positivity); field
    -- 1.18. mun:power-nonneg a := n, m := q
    have r231_1 : n ≥ 0 := by linarith only [hK1]
    have s1_18 : n ^ q.toNat ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_power_nonneg (a := n) (m := q) hH1 r231_1)
    -- 1.19. inequalities
    have s1_19 : Real.exp (-(n : ℝ)) ≥ 0 := by linarith only [s1_13]
    -- 1.20. mun:product-nonneg x := n^q, y := exp(−n), from 1.18, 1.19
    have s1_20 : (n : ℝ) ^ q.toNat * Real.exp (-(n : ℝ)) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := (n : ℝ) ^ q.toNat) (y := Real.exp (-(n : ℝ))) (by exact_mod_cast s1_18) s1_19)
    -- 1.21. inequalities
    have s1_21 : (n : ℝ) ^ q.toNat * Real.exp (-(n : ℝ)) ≤ (K : ℝ) * (1 / (n : ℝ)) := by linarith only [s1_17]
    -- 1.22. calculation
    calc abs ((n : ℝ) ^ q.toNat * Real.exp (-(n : ℝ)) - 0) = abs ((n : ℝ) ^ q.toNat * Real.exp (-(n : ℝ))) := by
          refine (show abs ((n : ℝ) ^ q.toNat * Real.exp (-(n : ℝ)) - 0) = abs ((n : ℝ) ^ q.toNat * Real.exp (-(n : ℝ))) ↔ abs ((n : ℝ) ^ q.toNat * Real.exp (-(n : ℝ))) = abs ((n : ℝ) ^ q.toNat * Real.exp (-(n : ℝ))) by simp only [sub_zero]).mpr ?_
          ring1
      _ = (n : ℝ) ^ q.toNat * Real.exp (-(n : ℝ)) := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := (n : ℝ) ^ q.toNat * Real.exp (-(n : ℝ)))) s1_20
      _ ≤ (K : ℝ) * (1 / (n : ℝ)) := s1_21
  -- 2. thm:limit-one-over-n
  have s2 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (1 / (a : ℝ) - 0) < ε)) := by exact Parley.Stdlib.Sequences.LimitOneOverN.limit_one_over_n
  -- 3. membership
  -- 4. thm:limit-multiple a := (n ∈ ℕ ↦ 1/n), from 2
  have s4 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((K : ℝ) * (1 / (a : ℝ)) - (K : ℝ) * 0) < ε)) := by exact (Parley.Stdlib.Sequences.LimitMultiple.limit_multiple (a := (fun n : ℤ => 1 / (n : ℝ))) (c := (K : ℝ)) (L := (0 : ℝ)) s2)
  -- 5. substitute
  have s5 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((K : ℝ) * (1 / (a : ℝ)) - 0) < ε)) := by
    have c1 : K * 0 = 0 := by ring1
    have row1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((K : ℝ) * (1 / (a : ℝ)) - 0) < ε)) := by
      have e_w : (K : ℝ) * 0 = 0 := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) c1; push_cast at hyp; linear_combination hyp
      exact Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs ((K : ℝ) * (1 / (a : ℝ)) - t) < ε)))) e_w s4
    exact row1
  -- 6. membership
  -- 7. membership
  -- 8. thm:limit-by-a-bound a := (n ∈ ℕ ↦ n^q·exp(−n)), e := (n ∈ ℕ ↦ K·(1/n)), from 1, 5
  exact (Parley.Stdlib.Sequences.LimitByABound.limit_by_a_bound (a := (fun n : ℤ => (n : ℝ) ^ q.toNat * Real.exp (-(n : ℝ)))) (e := (fun n : ℤ => (K : ℝ) * (1 / (n : ℝ)))) (L := (0 : ℝ)) s1 s5)

end Parley.Proofs.Wiedijk.ETranscendental.PowerDecays
