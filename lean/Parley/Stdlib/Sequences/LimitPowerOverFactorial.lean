module

public import Counting
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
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
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Stdlib.Numbers.AbsBounds
public import Parley.Stdlib.Sequences.FactorialOutgrowsPower
public import Parley.Stdlib.Sequences.LimitLaterStart
public import Parley.Stdlib.Sequences.LimitMultiple
public import Parley.Stdlib.Sequences.LimitOneOverN
public import Parley.Stdlib.Sequences.LimitSqueeze

/-! Written from corpus/stdlib/sequences.proof by parley build lean. -/

public section

namespace Parley.Stdlib.Sequences.LimitPowerOverFactorial

theorem limit_power_over_factorial (x : ℝ) :
    (∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (x ^ a.toNat / (LeanBridges.Counting.factorial a : ℝ) - 0) < ε))) := by
  -- 1. mun:abs-nonneg
  have s1 : abs x ≥ 0 := by
    have hI : abs x ≥ 0 := by exact_mod_cast ((Parley.Items.Stdlib.Numbers.mun_abs_nonneg (x := (x : ℂ))))
    exact hI
  -- 2. obtain K: thm:archimedean-natural x := |x|
  obtain ⟨K, s2a, s2b⟩ := (Parley.Items.Stdlib.Numbers.thm_archimedean_natural (x := abs x))
  -- 3. mun:factorial-outgrows-power y := |x|, from 1, 2
  have s3 : ∀ j : ℤ, 0 ≤ j → abs x ^ (K + j).toNat / (LeanBridges.Counting.factorial (K + j) : ℝ) ≤ abs x ^ K.toNat / (LeanBridges.Counting.factorial K : ℝ) := by exact (Parley.Stdlib.Sequences.FactorialOutgrowsPower.factorial_outgrows_power (y := abs x) s1 (K := K) s2a s2b)
  -- 4. mun:power-nonneg a := |x|, m := K, from 1
  have s4 : abs x ^ K.toNat ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_power_nonneg (a := abs x) (m := K) (le_of_lt s2a) s1)
  -- 5. mun:factorial-nat n := K
  have s5 : 0 < (LeanBridges.Counting.factorial K : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_factorial_nat (n := K) (le_of_lt s2a))
  -- 6. inequalities, from 5
  have s6 : (LeanBridges.Counting.factorial K : ℤ) > 0 := by linarith only [s5]
  -- 7. mun:quotient-nonneg x := |x|^K, y := K!, from 4, 6
  have s7 : abs x ^ K.toNat / (LeanBridges.Counting.factorial K : ℝ) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_nonneg (x := abs x ^ K.toNat) (y := (LeanBridges.Counting.factorial K : ℝ)) s4 (by exact_mod_cast s6))
  set! c : ℝ := abs x * (abs x ^ K.toNat / (LeanBridges.Counting.factorial K : ℝ)) with hD3
  -- 8. proof
  have s8 : ∀ n : ℤ, 0 < n → abs (x ^ (n + (K + 1)).toNat / (LeanBridges.Counting.factorial (n + (K + 1)) : ℝ)) ≤ c * (1 / (n : ℝ)) := by
    intro n hK1
    -- 8.1. def:factorial n := K + n
    have s8_1 : (LeanBridges.Counting.factorial (K + n + 1) : ℤ) = (LeanBridges.Counting.factorial (K + n) : ℤ) * (K + n + 1) := by exact (Parley.Items.Stdlib.Counting.def_factorial_3 (n := K + n) (add_nonneg (le_of_lt s2a) (le_of_lt hK1)))
    -- 8.2. mun:exponent-step a := |x|, m := K + n
    have s8_2 : abs x ^ (K + n + 1).toNat = abs x ^ (K + n).toNat * abs x := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := abs x) (m := K + n) (add_nonneg (le_of_lt s2a) (le_of_lt hK1)))
    -- 8.3. mun:factorial-nat n := K + n + 1
    have s8_3 : 0 < (LeanBridges.Counting.factorial (K + n + 1) : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_factorial_nat (n := K + n + 1) (add_nonneg (add_nonneg (le_of_lt s2a) (le_of_lt hK1)) (by norm_num)))
    -- 8.4. inequalities, from 8.3
    have s8_4 : (LeanBridges.Counting.factorial (K + n + 1) : ℤ) ≥ 0 := by linarith only [s8_3]
    -- 8.5. def:abs x := (K + n + 1)!, from 8.4
    have s8_5 : abs (LeanBridges.Counting.factorial (K + n + 1) : ℤ) = (LeanBridges.Counting.factorial (K + n + 1) : ℤ) := by exact (Parley.Items.Stdlib.Numbers.def_abs_1 (x := (LeanBridges.Counting.factorial (K + n + 1) : ℤ))) s8_4
    -- 8.6. mun:abs-power n := K + n + 1
    have s8_6 : abs (x ^ (K + n + 1).toNat) = abs x ^ (K + n + 1).toNat := by exact (Parley.Items.Stdlib.Numbers.mun_abs_power (x := x) (n := K + n + 1) (add_nonneg (add_nonneg (le_of_lt s2a) (le_of_lt hK1)) (by norm_num)))
    -- 8.7. mun:factorial-nonzero n := K + n + 1
    have s8_7 : (LeanBridges.Counting.factorial (K + n + 1) : ℤ) ≠ 0 := by exact (Parley.Items.Stdlib.Counting.mun_factorial_nonzero (n := K + n + 1) (add_nonneg (add_nonneg (le_of_lt s2a) (le_of_lt hK1)) (by norm_num)))
    -- 8.8. substitute |(K + n + 1)!| = (K + n + 1)! (line 8.5) into line 8.7
    have s8_8 : abs (LeanBridges.Counting.factorial (K + n + 1) : ℤ) ≠ 0 := Eq.subst (motive := (fun t : ℤ => t ≠ 0)) s8_5.symm s8_7
    -- 8.9. algebra
    have s8_9 : n + (K + 1) = K + n + 1 := by ring1
    -- 8.10. mun:abs-quotient x := x^(K + n + 1), y := (K + n + 1)!, from 8.7
    have s8_10 : abs (x ^ (K + n + 1).toNat / (LeanBridges.Counting.factorial (K + n + 1) : ℝ)) = abs (x ^ (K + n + 1).toNat) / abs (LeanBridges.Counting.factorial (K + n + 1) : ℝ) := by exact (Parley.Items.Stdlib.Numbers.mun_abs_quotient (x := x ^ (K + n + 1).toNat) (y := (LeanBridges.Counting.factorial (K + n + 1) : ℝ)) (by exact_mod_cast s8_7))
    -- 8.11. inequalities, from K1, 2
    have s8_11 : K + n + 1 > 0 := by linarith only [hK1, s2a]
    -- 8.12. instantiate j := n in line 3
    have s8_12 : abs x ^ (K + n).toNat / (LeanBridges.Counting.factorial (K + n) : ℝ) ≤ abs x ^ K.toNat / (LeanBridges.Counting.factorial K : ℝ) := by exact (s3 n (le_of_lt hK1))
    -- 8.13. inequalities, from 2
    have s8_13 : n ≤ K + n + 1 := by linarith only [s2a]
    -- 8.14. mun:quotients-compared x := |x|, y := K + n + 1, z := |x|, w := n, from 1, 8.13
    have r1917_1 : abs x ≤ abs x := by linarith
    have r1917_2 : 0 < n := by linarith only [hK1]
    have s8_14 : abs x / ((K : ℝ) + (n : ℝ) + 1) ≤ abs x / (n : ℝ) := by exact (Parley.Items.Stdlib.Numbers.mun_quotients_compared (x := abs x) (y := (K : ℝ) + (n : ℝ) + 1) (z := abs x) (w := (n : ℝ)) s1 r1917_1 (by exact_mod_cast r1917_2) (by exact_mod_cast s8_13))
    -- 8.15. mun:quotient-nonneg x := |x|, y := K + n + 1, from 1, 8.11
    have s8_15 : abs x / ((K : ℝ) + (n : ℝ) + 1) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_quotient_nonneg (x := abs x) (y := (K : ℝ) + (n : ℝ) + 1) s1 (by exact_mod_cast s8_11))
    -- 8.16. mun:multiply-le-nonneg x := |x|^(K + n)/(K + n)!, y := |x|^K/K!, c := |x|/(K + n + 1), from 8.12, 8.15
    have s8_16 : abs x ^ (K + n).toNat / (LeanBridges.Counting.factorial (K + n) : ℝ) * (abs x / ((K : ℝ) + (n : ℝ) + 1)) ≤ abs x ^ K.toNat / (LeanBridges.Counting.factorial K : ℝ) * (abs x / ((K : ℝ) + (n : ℝ) + 1)) := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le_nonneg (x := abs x ^ (K + n).toNat / (LeanBridges.Counting.factorial (K + n) : ℝ)) (y := abs x ^ K.toNat / (LeanBridges.Counting.factorial K : ℝ)) (c := abs x / ((K : ℝ) + (n : ℝ) + 1)) s8_12 s8_15)
    -- 8.17. mun:multiply-le-nonneg x := |x|/(K + n + 1), y := |x|/n, c := |x|^K/K!, from 7, 8.14
    have s8_17 : abs x / ((K : ℝ) + (n : ℝ) + 1) * (abs x ^ K.toNat / (LeanBridges.Counting.factorial K : ℝ)) ≤ abs x / (n : ℝ) * (abs x ^ K.toNat / (LeanBridges.Counting.factorial K : ℝ)) := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le_nonneg (x := abs x / ((K : ℝ) + (n : ℝ) + 1)) (y := abs x / (n : ℝ)) (c := abs x ^ K.toNat / (LeanBridges.Counting.factorial K : ℝ)) s8_14 s7)
    -- 8.18. calculation
    have r1931_1 : abs (LeanBridges.Counting.factorial (K + n + 1) : ℤ) ≠ 0 := by exact s8_8
    calc abs (x ^ (n + (K + 1)).toNat / (LeanBridges.Counting.factorial (n + (K + 1)) : ℝ)) = abs (x ^ (K + n + 1).toNat / (LeanBridges.Counting.factorial (K + n + 1) : ℝ)) := congrArg (fun t : ℤ => abs (x ^ t.toNat / (LeanBridges.Counting.factorial t : ℝ))) s8_9
      _ = abs (x ^ (K + n + 1).toNat) / abs (LeanBridges.Counting.factorial (K + n + 1) : ℝ) := s8_10
      _ = abs x ^ (K + n + 1).toNat / abs (LeanBridges.Counting.factorial (K + n + 1) : ℝ) := congrArg (fun t : ℝ => t / abs (LeanBridges.Counting.factorial (K + n + 1) : ℝ)) s8_6
      _ = abs x ^ (K + n + 1).toNat / (LeanBridges.Counting.factorial (K + n + 1) : ℝ) := by
          have e_w : abs (LeanBridges.Counting.factorial (K + n + 1) : ℝ) = (LeanBridges.Counting.factorial (K + n + 1) : ℝ) := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s8_5; push_cast at hyp ⊢; linear_combination hyp
          exact congrArg (fun t : ℝ => abs x ^ (K + n + 1).toNat / t) e_w
      _ = abs x ^ (K + n).toNat * abs x / (LeanBridges.Counting.factorial (K + n + 1) : ℝ) := congrArg (fun t : ℝ => t / (LeanBridges.Counting.factorial (K + n + 1) : ℝ)) s8_2
      _ = abs x ^ (K + n).toNat * abs x / ((LeanBridges.Counting.factorial (K + n) : ℝ) * ((K : ℝ) + (n : ℝ) + 1)) := by
          have e_w : (LeanBridges.Counting.factorial (K + n + 1) : ℝ) = (LeanBridges.Counting.factorial (K + n) : ℝ) * ((K : ℝ) + (n : ℝ) + 1) := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) s8_1; push_cast at hyp ⊢; linear_combination hyp
          exact congrArg (fun t : ℝ => abs x ^ (K + n).toNat * abs x / t) e_w
      _ = abs x ^ (K + n).toNat / (LeanBridges.Counting.factorial (K + n) : ℝ) * (abs x / ((K : ℝ) + (n : ℝ) + 1)) := by have hz1 : (LeanBridges.Counting.factorial (K + n) : ℝ) ≠ 0 := (by positivity); have hz2 : (K : ℝ) + (n : ℝ) + 1 ≠ 0 := (by positivity); field
      _ ≤ abs x ^ K.toNat / (LeanBridges.Counting.factorial K : ℝ) * (abs x / ((K : ℝ) + (n : ℝ) + 1)) := s8_16
      _ = abs x / ((K : ℝ) + (n : ℝ) + 1) * (abs x ^ K.toNat / (LeanBridges.Counting.factorial K : ℝ)) := by have hz1 : (LeanBridges.Counting.factorial K : ℝ) ≠ 0 := (by positivity); have hz2 : (K : ℝ) + (n : ℝ) + 1 ≠ 0 := (by positivity); field
      _ ≤ abs x / (n : ℝ) * (abs x ^ K.toNat / (LeanBridges.Counting.factorial K : ℝ)) := s8_17
      _ = c * (1 / (n : ℝ)) := by
          simp only [hD3] at ⊢
          push_cast at ⊢
          have hz1 : (n : ℝ) ≠ 0 := (by positivity); have hz2 : (LeanBridges.Counting.factorial K : ℝ) ≠ 0 := (by positivity); field
  -- 9. thm:limit-one-over-n
  have s9 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (1 / (a : ℝ) - 0) < ε)) := by exact Parley.Stdlib.Sequences.LimitOneOverN.limit_one_over_n
  -- 10. proof
  -- what this block shows, Lean's types give
  -- 11. thm:limit-multiple a := (n ∈ ℕ ↦ 1/n), L := 0, from 9
  have s11 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (c * (1 / (a : ℝ)) - c * 0) < ε)) := by exact (Parley.Stdlib.Sequences.LimitMultiple.limit_multiple (a := (fun n : ℤ => 1 / (n : ℝ))) (c := c) (L := (0 : ℝ)) s9)
  -- 12. thm:limit-multiple a := (n ∈ ℕ ↦ 1/n), c := −c, L := 0, from 9
  have s12 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (-c * (1 / (a : ℝ)) - -c * 0) < ε)) := by exact (Parley.Stdlib.Sequences.LimitMultiple.limit_multiple (a := (fun n : ℤ => 1 / (n : ℝ))) (c := -c) (L := (0 : ℝ)) s9)
  -- 13. substitute
  have s13 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (c * (1 / (a : ℝ)) - 0) < ε)) := by
    have c1 : c * 0 = 0 := by ring1
    have row1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (c * (1 / (a : ℝ)) - 0) < ε)) := Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (c * (1 / (a : ℝ)) - t) < ε)))) c1 s11
    exact row1
  -- 14. substitute
  have s14 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (-c * (1 / (a : ℝ)) - 0) < ε)) := by
    have c1 : -c * 0 = 0 := by ring1
    have row1 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (-c * (1 / (a : ℝ)) - 0) < ε)) := Eq.subst (motive := (fun t : ℝ => ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (-c * (1 / (a : ℝ)) - t) < ε)))) c1 s12
    exact row1
  -- 15. proof
  -- what this block shows, Lean's types give
  -- 16. proof
  have s16 : ∀ n : ℤ, 0 < n → n ≥ 1 → -c * (1 / (n : ℝ)) ≤ x ^ (n + (K + 1)).toNat / (LeanBridges.Counting.factorial (n + (K + 1)) : ℝ) := by
    intro n hK1
    intro hA1
    set! v : ℝ := x ^ (n + (K + 1)).toNat / (LeanBridges.Counting.factorial (n + (K + 1)) : ℝ) with hD4
    -- 16.1. instantiate n := n in line 8
    have s16_1 : abs (x ^ (n + (K + 1)).toNat / (LeanBridges.Counting.factorial (n + (K + 1)) : ℝ)) ≤ c * (1 / (n : ℝ)) := by exact (s8 n hK1)
    -- 16.2. substitute v = x^(n + (K + 1))/(n + (K + 1))! (D4) into line 16.1
    have s16_2 : abs v ≤ c * (1 / (n : ℝ)) := Eq.subst (motive := (fun t : ℝ => abs t ≤ c * (1 / (n : ℝ)))) hD4.symm s16_1
    -- 16.3. mun:abs-bounds x := v
    have s16_3 : -v ≤ abs v := by exact (Parley.Stdlib.Numbers.AbsBounds.abs_bounds (x := v)).2
    -- 16.4. transitivity, from 16.3, 16.2
    have s16_4 : -v ≤ c * (1 / (n : ℝ)) := by exact le_trans s16_3 s16_2
    -- 16.5. inequalities
    have s16_5 : -c * (1 / (n : ℝ)) ≤ v := by linarith only [s16_4]
    -- 16.6. substitute v = x^(n + (K + 1))/(n + (K + 1))! (D4) into line 16.5
    exact Eq.subst (motive := (fun t : ℝ => -c * (1 / (n : ℝ)) ≤ t)) hD4 s16_5
  -- 17. proof
  have s17 : ∀ n : ℤ, 0 < n → n ≥ 1 → x ^ (n + (K + 1)).toNat / (LeanBridges.Counting.factorial (n + (K + 1)) : ℝ) ≤ c * (1 / (n : ℝ)) := by
    intro n hK1
    intro hA1
    -- 17.1. instantiate n := n in line 8
    have s17_1 : abs (x ^ (n + (K + 1)).toNat / (LeanBridges.Counting.factorial (n + (K + 1)) : ℝ)) ≤ c * (1 / (n : ℝ)) := by exact (s8 n hK1)
    -- 17.2. mun:abs-bounds x := x^(n + (K + 1))/(n + (K + 1))!
    have s17_2 : x ^ (n + (K + 1)).toNat / (LeanBridges.Counting.factorial (n + (K + 1)) : ℝ) ≤ abs (x ^ (n + (K + 1)).toNat / (LeanBridges.Counting.factorial (n + (K + 1)) : ℝ)) := by exact (Parley.Stdlib.Numbers.AbsBounds.abs_bounds (x := x ^ (n + (K + 1)).toNat / (LeanBridges.Counting.factorial (n + (K + 1)) : ℝ))).1
    -- 17.3. transitivity, from 17.2, 17.1
    exact le_trans s17_2 s17_1
  -- 18. proof
  -- what this block shows, Lean's types give
  -- 19. proof
  -- what this block shows, Lean's types give
  -- 20. thm:limit-squeeze a := (n ∈ ℕ ↦ (−c)·(1/n)), b := (n ∈ ℕ ↦ x^(n + (K + 1))/(n + (K + 1))!), c := (n ∈ ℕ ↦ c·(1/n)), L := 0, K := 1, from 13, 14, 16, 17
  have s20 : ∀ ε : ℝ, ε > 0 → (∃ N : ℤ, 0 < N ∧ (∀ a : ℤ, 0 < a → a ≥ N → abs (x ^ (a + (K + 1)).toNat / (LeanBridges.Counting.factorial (a + (K + 1)) : ℝ) - 0) < ε)) := by exact (Parley.Stdlib.Sequences.LimitSqueeze.limit_squeeze (a := (fun n : ℤ => -c * (1 / (n : ℝ)))) (b := (fun n : ℤ => x ^ (n + (K + 1)).toNat / (LeanBridges.Counting.factorial (n + (K + 1)) : ℝ))) (c := (fun n : ℤ => c * (1 / (n : ℝ)))) (L := (0 : ℝ)) (K := (1 : ℤ)) (by norm_num) s16 s17 s14 s13)
  -- 21. proof
  -- what this block shows, Lean's types give
  -- 22. thm:limit-later-start x := (n ∈ ℕ ↦ xⁿ/n!), L := 0, K := K + 1, from 20
  exact (Parley.Stdlib.Sequences.LimitLaterStart.limit_later_start (x := (fun n : ℤ => x ^ n.toNat / (LeanBridges.Counting.factorial n : ℝ))) (L := (0 : ℝ)) (K := K + 1) (add_pos (s2a) (by norm_num)) s20)

end Parley.Stdlib.Sequences.LimitPowerOverFactorial
