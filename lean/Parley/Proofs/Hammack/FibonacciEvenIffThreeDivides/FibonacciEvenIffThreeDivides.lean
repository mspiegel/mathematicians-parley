module

public import Functions
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Qify
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Hammack.CubeCongruentModThree.ResidueModThree
public import Parley.Proofs.Hammack.FibonacciEvenIffThreeDivides.OddPlusEven
public import Parley.Proofs.Hammack.FibonacciNumbers.FibonacciNatural
public import Parley.Proofs.Hammack.FibonacciNumbers.FibonacciRecurrence
public import Parley.Proofs.Setmm.Parity.EvenPlusOdd
public import Parley.Proofs.Setmm.Parity.OddPlusOdd

/-! Written from proofs/hammack/fibonacci-even-iff-three-divides.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.FibonacciEvenIffThreeDivides.FibonacciEvenIffThreeDivides

theorem fibonacci_even_iff_three_divides (n : ℤ) (hH1 : 0 < n) (F : ℤ → ℤ) (G : ℤ → ℤ) (hD1 : F 0 = (0 : ℤ) ∧ G 0 = (1 : ℤ) ∧ (∀ k : ℤ, 0 ≤ k → F (k + 1) = G k) ∧ (∀ k : ℤ, 0 ≤ k → G (k + 1) = F k + G k)) :
    ((2 : ℤ) ∣ F n ↔ (3 : ℤ) ∣ n) := by
  -- 1. thm:fibonacci-natural
  have s1 : ∀ k : ℤ, 0 ≤ k → 0 ≤ F k ∧ 0 ≤ G k := by exact (Parley.Proofs.Hammack.FibonacciNumbers.FibonacciNatural.fibonacci_natural (F := F) (G := G) hD1)
  -- 2. proof
  -- what this block shows, Lean's types give
  -- 3. thm:fibonacci-recurrence
  have s3 : ∀ k : ℤ, 0 ≤ k → F (k + 2) = F k + F (k + 1) := by exact (Parley.Proofs.Hammack.FibonacciNumbers.FibonacciRecurrence.fibonacci_recurrence (F := F) (G := G) hD1)
  -- 4. induction on k starting at 0
  have s4 : ∀ k : ℤ, 0 ≤ k → ((2 : ℤ) ∣ F (3 * k) ∧ True ∧ ¬ (2 : ℤ) ∣ F (3 * k + 1)) ∧ True ∧ ¬ (2 : ℤ) ∣ F (3 * k + 2) := by
    intro k h_k
    replace h_k : 0 ≤ k := by omega
    induction k, h_k using LeanBridges.Functions.le_induction with
    | base =>
      -- 4.1. D1
      have s4_1 : F 0 = 0 := by have h := hD1.1; ring_nf at h ⊢; linarith
      -- 4.2. D1
      have s4_2 : F 1 = G 0 := by have h := hD1.2.2.1 (0 : ℤ) (by norm_num); ring_nf at h ⊢; linarith
      -- 4.3. D1
      have s4_3 : G 0 = 1 := by have h := hD1.2.1; ring_nf at h ⊢; linarith
      -- 4.4. calculation
      have s4_4 : F 1 = 1 := by
        calc F 1 = G 0 := s4_2
          _ = 1 := s4_3
      -- 4.5. instantiate k := 0 in line 3
      have s4_5 : F 2 = F 0 + F 1 := by simpa only [zero_add, Int.cast_zero] using (s3 (0 : ℤ) (by norm_num))
      -- 4.6. calculation
      have s4_6 : F (3 * 0) = 2 * 0 := by
        calc F (3 * 0) = F 0 := by norm_num
          _ = 0 := s4_1
          _ = 2 * 0 := by norm_num
      -- 4.7. mun:even-form n := F(3·0), from 4.6
      have s4_7 : (2 : ℤ) ∣ F (3 * 0) := ((Parley.Items.Stdlib.Divisibility.mun_even_form (n := F (3 * 0)))).mpr ⟨(0 : ℤ), s4_6⟩
      -- 4.8. calculation
      have s4_8 : F (3 * 0 + 1) = 2 * 0 + 1 := by
        calc F (3 * 0 + 1) = F 1 := by norm_num
          _ = 1 := s4_4
          _ = 2 * 0 + 1 := by norm_num
      -- 4.9. mun:odd-form n := F(3·0 + 1), from 4.8
      have s4_9 : True ∧ ¬ (2 : ℤ) ∣ F (3 * 0 + 1) := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := F (3 * 0 + 1)))).mpr ⟨(0 : ℤ), s4_8⟩
      -- 4.10. calculation
      have s4_10 : F (3 * 0 + 2) = 2 * 0 + 1 := by
        calc F (3 * 0 + 2) = F 2 := by norm_num
          _ = 1 := by linear_combination s4_1 + s4_4 + s4_5
          _ = 2 * 0 + 1 := by norm_num
      -- 4.11. mun:odd-form n := F(3·0 + 2), from 4.10
      have s4_11 : True ∧ ¬ (2 : ℤ) ∣ F (3 * 0 + 2) := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := F (3 * 0 + 2)))).mpr ⟨(0 : ℤ), s4_10⟩
      -- 4.12. join 4.7, 4.9, 4.11
      exact ⟨⟨s4_7, s4_9⟩, s4_11⟩
    | succ k hK2 hIH1 =>
      -- 4.13. instantiate k := 3k + 1 in line 2
      -- 4.14. instantiate k := 3k + 2 in line 2
      -- 4.15. instantiate k := 3k + 1 in line 3
      have s4_15 : F (3 * k + 1 + 2) = F (3 * k + 1) + F (3 * k + 1 + 1) := by exact (s3 (3 * k + 1) (add_nonneg (mul_nonneg (by norm_num) (hK2)) (by norm_num)))
      -- 4.16. substitute
      have s4_16 : F (3 * (k + 1)) = F (3 * k + 1) + F (3 * k + 1 + 1) := by
        have c1 : 3 * k + 1 + 2 = 3 * (k + 1) := by ring1
        have row1 : F (3 * (k + 1)) = F (3 * k + 1) + F (3 * k + 1 + 1) := Eq.subst (motive := (fun t : ℤ => F t = F (3 * k + 1) + F (3 * k + 1 + 1))) c1 s4_15
        exact row1
      -- 4.17. substitute
      have s4_17 : F (3 * (k + 1)) = F (3 * k + 1) + F (3 * k + 2) := by
        have c1 : 3 * k + 1 + 1 = 3 * k + 2 := by ring1
        have row1 : F (3 * (k + 1)) = F (3 * k + 1) + F (3 * k + 2) := Eq.subst (motive := (fun t : ℤ => F (3 * (k + 1)) = F (3 * k + 1) + F t)) c1 s4_16
        exact row1
      -- 4.18. thm:odd-plus-odd A := F(3k + 1), B := F(3k + 2), from IH1
      have s4_18 : (2 : ℤ) ∣ F (3 * k + 1) + F (3 * k + 2) := by exact (Parley.Proofs.Setmm.Parity.OddPlusOdd.odd_plus_odd (A := F (3 * k + 1)) (B := F (3 * k + 2)) hIH1.1.2 hIH1.2)
      -- 4.19. substitute F(3(k + 1)) = F(3k + 1) + F(3k + 2) (line 4.17) into line 4.18
      have s4_19 : (2 : ℤ) ∣ F (3 * (k + 1)) := Eq.subst (motive := (fun t : ℤ => (2 : ℤ) ∣ t)) s4_17.symm s4_18
      -- 4.20. instantiate k := 3k + 2 in line 3
      have s4_20 : F (3 * k + 2 + 2) = F (3 * k + 2) + F (3 * k + 2 + 1) := by exact (s3 (3 * k + 2) (add_nonneg (mul_nonneg (by norm_num) (hK2)) (by norm_num)))
      -- 4.21. substitute
      have s4_21 : F (3 * (k + 1) + 1) = F (3 * k + 2) + F (3 * k + 2 + 1) := by
        have c1 : 3 * k + 2 + 2 = 3 * (k + 1) + 1 := by ring1
        have row1 : F (3 * (k + 1) + 1) = F (3 * k + 2) + F (3 * k + 2 + 1) := Eq.subst (motive := (fun t : ℤ => F t = F (3 * k + 2) + F (3 * k + 2 + 1))) c1 s4_20
        exact row1
      -- 4.22. substitute
      have s4_22 : F (3 * (k + 1) + 1) = F (3 * k + 2) + F (3 * (k + 1)) := by
        have c1 : 3 * k + 2 + 1 = 3 * (k + 1) := by ring1
        have row1 : F (3 * (k + 1) + 1) = F (3 * k + 2) + F (3 * (k + 1)) := Eq.subst (motive := (fun t : ℤ => F (3 * (k + 1) + 1) = F (3 * k + 2) + F t)) c1 s4_21
        exact row1
      -- 4.23. instantiate k := 3(k + 1) in line 2
      -- 4.24. lem:odd-plus-even A := F(3k + 2), B := F(3(k + 1)), from IH1, 4.19
      have s4_24 : True ∧ ¬ (2 : ℤ) ∣ F (3 * k + 2) + F (3 * (k + 1)) := by exact (Parley.Proofs.Hammack.FibonacciEvenIffThreeDivides.OddPlusEven.odd_plus_even (A := F (3 * k + 2)) (B := F (3 * (k + 1))) hIH1.2 s4_19)
      -- 4.25. substitute F(3(k + 1) + 1) = F(3k + 2) + F(3(k + 1)) (line 4.22) into line 4.24
      have s4_25 : True ∧ ¬ (2 : ℤ) ∣ F (3 * (k + 1) + 1) := Eq.subst (motive := (fun t : ℤ => True ∧ ¬ (2 : ℤ) ∣ t)) s4_22.symm s4_24
      -- 4.26. instantiate k := 3(k + 1) + 1 in line 2
      -- 4.27. thm:even-plus-odd A := F(3(k + 1)), B := F(3(k + 1) + 1), from 4.19, 4.25
      have s4_27 : True ∧ ¬ (2 : ℤ) ∣ F (3 * (k + 1)) + F (3 * (k + 1) + 1) := by exact (Parley.Proofs.Setmm.Parity.EvenPlusOdd.even_plus_odd (A := F (3 * (k + 1))) (B := F (3 * (k + 1) + 1)) s4_19 s4_25)
      -- 4.28. substitute
      have s4_28 : True ∧ ¬ (2 : ℤ) ∣ F (3 * (k + 1) + 2) := by
        have c1 : F (3 * (k + 1)) + F (3 * (k + 1) + 1) = F (3 * (k + 1) + 2) := by exact (s3 (3 * (k + 1)) (mul_nonneg (by norm_num) (add_nonneg (hK2) (by norm_num)))).symm
        have row1 : True ∧ ¬ (2 : ℤ) ∣ F (3 * (k + 1) + 2) := Eq.subst (motive := (fun t : ℤ => True ∧ ¬ (2 : ℤ) ∣ t)) c1 s4_27
        exact row1
      -- 4.29. join 4.19, 4.25, 4.28
      exact ⟨⟨s4_19, s4_25⟩, s4_28⟩
  -- 5. both directions
  constructor
  · skip
    intro hP1
    -- 5.1. mun:mod-less a := n, b := 3
    have s5_1 : n % (3 : ℤ) < 3 := by exact (Parley.Items.Stdlib.Divisibility.mun_mod_less (a := n) (b := (3 : ℤ)) (by norm_num))
    -- 5.2. lem:residue-mod-three r := n mod 3, from 5.1
    have s5_2 : (n % (3 : ℤ) = 0 ∨ n % (3 : ℤ) = 1) ∨ n % (3 : ℤ) = 2 := by exact (Parley.Proofs.Hammack.CubeCongruentModThree.ResidueModThree.residue_mod_three (r := n % (3 : ℤ)) (Int.emod_nonneg _ (ne_of_gt (by norm_num))) s5_1)
    -- 5.3. obtain q: mun:mod-remainder a := n, m := 3, r := n mod 3, from 5.1
    obtain ⟨q, s5_3⟩ := ((Parley.Items.Stdlib.Divisibility.mun_mod_remainder (a := n) (m := (3 : ℤ)) (by norm_num) (r := n % (3 : ℤ)) (Int.emod_nonneg _ (ne_of_gt (by norm_num))) s5_1)).mp rfl
    -- 5.4. algebra, from 5.3
    have s5_4 : q * 3 = n - n % (3 : ℤ) := by linear_combination s5_3
    -- 5.5. inequalities, from H1
    have s5_5 : n ≥ 1 := by linarith only [hH1]
    -- 5.6. inequalities
    have s5_6 : n - n % (3 : ℤ) > n - 3 := by linarith only [s5_1]
    -- 5.7. inequalities
    have s5_7 : n - 3 ≥ -2 := by linarith only [s5_5]
    -- 5.8. transitivity, from 5.4, 5.6, 5.7
    have s5_8 : q * 3 > -2 := by exact LT.lt.trans_eq (lt_of_le_of_lt s5_7 s5_6) s5_4.symm
    -- 5.9. inequalities
    have s5_9 : (q : ℚ) > -(2 / 3) := by linarith only [(show (q : ℚ) * 3 > -2 by exact_mod_cast s5_8)]
    -- 5.10. calculation
    have s5_10 : q > -1 := by
      qify
      calc (q : ℚ) > -(2 / 3) := s5_9
        _ > -1 := by norm_num
    -- 5.11. calculation
    have s5_11 : 0 ≤ q := by
      calc (0 : ℤ) = -1 + 1 := by norm_num
        _ ≤ q := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := (-1 : ℤ)) (n := q) s5_10)
    -- 5.12. mun:nat0-as-int n := q, from 5.11
    have s5_12 : 0 ≤ q := by
      have hI : 0 ≤ q := by (have h := (((Parley.Items.Stdlib.Numbers.mun_nat0_as_int (n := q))).mpr ⟨⟨_, rfl⟩, s5_11⟩); simp only [Int.cast_id, exists_eq_right] at h; exact h)
      exact hI
    -- 5.13. cases, from 5.2
    rcases s5_2 with (hC1 | hC2) | hC3
    · skip
      -- 5.13.1. substitute n mod 3 = 0 (C1) into line 5.3
      have s5_13_1 : q * 3 = n := by (have h := Eq.subst (motive := (fun t : ℤ => q * 3 + t = n)) hC1 s5_3; push_cast [add_zero] at h ⊢; exact_mod_cast h)
      -- 5.13.2. algebra, from 5.13.1
      have s5_13_2 : n = 3 * q := by linear_combination (-1) * s5_13_1
      -- 5.13.3. def:divides d := 3, from 5.13.2
      exact ((Parley.Items.Stdlib.Divisibility.def_divides (d := (3 : ℤ)) (n := n))).mpr ⟨q, s5_13_2⟩
    · skip
      -- 5.13.4. substitute n mod 3 = 1 (C2) into line 5.3
      have s5_13_4 : q * 3 + 1 = n := Eq.subst (motive := (fun t : ℤ => q * 3 + t = n)) hC2 s5_3
      -- 5.13.5. algebra, from 5.13.4
      have s5_13_5 : n = 3 * q + 1 := by linear_combination (-1) * s5_13_4
      -- 5.13.6. instantiate k := q in line 4, from 5.12
      have s5_13_6 : ((2 : ℤ) ∣ F (3 * q) ∧ True ∧ ¬ (2 : ℤ) ∣ F (3 * q + 1)) ∧ True ∧ ¬ (2 : ℤ) ∣ F (3 * q + 2) := by exact (s4 q s5_12)
      -- 5.13.7. instantiate k := 3q + 1 in line 2
      have r266_1 : 0 ≤ 3 * q + 1 := add_nonneg (mul_nonneg (by norm_num) (le_trans (by norm_num) s5_11)) (by norm_num)
      -- 5.13.8. substitute n = 3q + 1 (line 5.13.5) into P1
      have s5_13_8 : (2 : ℤ) ∣ F (3 * q + 1) := Eq.subst (motive := (fun t : ℤ => (2 : ℤ) ∣ F t)) s5_13_5 hP1
      -- 5.13.9. mun:not-both n := F(3q + 1), from 5.13.8
      have r273_2 : 0 ≤ 3 * q + 1 := add_nonneg (mul_nonneg (by norm_num) (le_trans (by norm_num) s5_11)) (by norm_num)
      have s5_13_9 : ¬ (True ∧ ¬ (2 : ℤ) ∣ F (3 * q + 1)) := by exact (Parley.Items.Stdlib.Divisibility.mun_not_both (n := F (3 * q + 1)) s5_13_8)
      exact absurd s5_13_6.1.2 s5_13_9
    · skip
      -- 5.13.10. substitute n mod 3 = 2 (C3) into line 5.3
      have s5_13_10 : q * 3 + 2 = n := Eq.subst (motive := (fun t : ℤ => q * 3 + t = n)) hC3 s5_3
      -- 5.13.11. algebra, from 5.13.10
      have s5_13_11 : n = 3 * q + 2 := by linear_combination (-1) * s5_13_10
      -- 5.13.12. instantiate k := q in line 4, from 5.12
      have s5_13_12 : ((2 : ℤ) ∣ F (3 * q) ∧ True ∧ ¬ (2 : ℤ) ∣ F (3 * q + 1)) ∧ True ∧ ¬ (2 : ℤ) ∣ F (3 * q + 2) := by exact (s4 q s5_12)
      -- 5.13.13. instantiate k := 3q + 2 in line 2
      have r290_1 : 0 ≤ 3 * q + 2 := add_nonneg (mul_nonneg (by norm_num) (le_trans (by norm_num) s5_11)) (by norm_num)
      -- 5.13.14. substitute n = 3q + 2 (line 5.13.11) into P1
      have s5_13_14 : (2 : ℤ) ∣ F (3 * q + 2) := Eq.subst (motive := (fun t : ℤ => (2 : ℤ) ∣ F t)) s5_13_11 hP1
      -- 5.13.15. mun:not-both n := F(3q + 2), from 5.13.14
      have r297_2 : 0 ≤ 3 * q + 2 := add_nonneg (mul_nonneg (by norm_num) (le_trans (by norm_num) s5_11)) (by norm_num)
      have s5_13_15 : ¬ (True ∧ ¬ (2 : ℤ) ∣ F (3 * q + 2)) := by exact (Parley.Items.Stdlib.Divisibility.mun_not_both (n := F (3 * q + 2)) s5_13_14)
      exact absurd s5_13_12.2 s5_13_15
  · skip
    intro hP2
    -- 5.14. obtain k: def:divides d := 3, from P2
    obtain ⟨k, s5_14⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (3 : ℤ)) (n := n))).mp hP2
    -- 5.15. inequalities, from H1
    have s5_15 : n ≥ 1 := by linarith only [hH1]
    -- 5.16. transitivity, from 5.14, 5.15
    have s5_16 : 3 * k ≥ 1 := by exact LE.le.trans_eq s5_15 s5_14.symm.symm
    -- 5.17. inequalities
    have s5_17 : (k : ℚ) ≥ 1 / 3 := by linarith only [(show 3 * (k : ℚ) ≥ 1 by exact_mod_cast s5_16)]
    -- 5.18. calculation
    have s5_18 : k > 0 := by
      qify
      calc (k : ℚ) ≥ 1 / 3 := s5_17
        _ > 0 := by norm_num
    -- 5.19. mun:pos-int-nat m := k, from 5.18
    have s5_19 : 0 < k := by exact (Parley.Items.Stdlib.Numbers.mun_pos_int_nat (m := k) s5_18)
    -- 5.20. instantiate k := k in line 4, from 5.19
    have s5_20 : ((2 : ℤ) ∣ F (3 * k) ∧ True ∧ ¬ (2 : ℤ) ∣ F (3 * k + 1)) ∧ True ∧ ¬ (2 : ℤ) ∣ F (3 * k + 2) := by exact (s4 k (le_of_lt s5_19))
    -- 5.21. substitute n = 3·k (line 5.14) into line 5.20
    exact Eq.subst (motive := (fun t : ℤ => (2 : ℤ) ∣ F t)) s5_14.symm s5_20.1.1

end Parley.Proofs.Hammack.FibonacciEvenIffThreeDivides.FibonacciEvenIffThreeDivides
