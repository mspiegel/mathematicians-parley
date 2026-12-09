module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Hammack.FiveConsecutiveDivisible.FiveConsecutiveNatural

/-! Written from proofs/hammack/five-consecutive-divisible.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.FiveConsecutiveDivisible.FiveConsecutiveDivisible

theorem five_consecutive_divisible (n : ℤ) :
    (120 : ℤ) ∣ n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  -- 1. mun:range-or-outside a := −4, b := 0
  have s1 : (n < -4 ∨ n ∈ Finset.Icc (-4 : ℤ) (0 : ℤ)) ∨ 0 < n := by exact (Parley.Items.Stdlib.Sums.mun_range_or_outside (n := n) (a := (-4 : ℤ)) (b := (0 : ℤ)))
  -- 2. cases, from 1
  rcases s1 with (hC1 | hC2) | hC8
  · skip
    -- 2.1. inequalities
    have s2_1 : 0 < -n - 4 := by linarith only [hC1]
    have hD1_kind : 0 < -n - 4 := by exact (Parley.Items.Stdlib.Numbers.mun_pos_int_nat (m := -n - 4) s2_1)
    set k : ℤ := -n - 4 with hD1
    have hD1_pos := hD1_kind
    -- 2.2. mun:nat-minus-one n := k
    have s2_2 : 0 ≤ k - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := k) hD1_pos)
    set P : ℤ := (k - 1 + 1) * (k - 1 + 2) * (k - 1 + 3) * (k - 1 + 4) * (k - 1 + 5) with hD2
    -- 2.3. lem:five-consecutive-natural m := k − 1, from D2, 2.2
    have s2_3 : (120 : ℤ) ∣ P := by
      simp only [hD2] at ⊢
      push_cast at ⊢
      (have h := (Parley.Proofs.Hammack.FiveConsecutiveDivisible.FiveConsecutiveNatural.five_consecutive_natural (m := k - 1) s2_2); push_cast at h; exact h)
    -- 2.4. mun:divides-multiple e := 120, a := P, x := −1, from 2.3
    have s2_4 : (120 : ℤ) ∣ P * -1 := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_multiple (e := (120 : ℤ)) (a := P) (x := (-1 : ℤ)) s2_3)
    -- 2.5. algebra, from D1, D2
    have s2_5 : P * -1 = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
      simp only [hD1, hD2] at ⊢
      ring1
    -- 2.6. substitute P·(−1) = n·(n + 1)·(n + 2)·(n + 3)·(n + 4) (line 2.5) into line 2.4
    exact Eq.subst (motive := (fun t : ℤ => (120 : ℤ) ∣ t)) s2_5 s2_4
  · skip
    -- 2.7. inspection, from C2
    have s2_7 : (((n = -4 ∨ n = -3) ∨ n = -2) ∨ n = -1) ∨ n = 0 := by (have h := hC2; norm_num [Finset.mem_Icc, Set.mem_Icc] at h; norm_cast at h; omega)
    -- 2.8. cases, from 2.7
    rcases s2_7 with (((hC3 | hC4) | hC5) | hC6) | hC7
    · skip
      -- 2.8.1. algebra, from C3
      have s2_8_1 : n * (n + 1) * (n + 2) * (n + 3) * (n + 4) = 120 * 0 := by linear_combination (n ^ 4 + 6 * n ^ 3 + 11 * n ^ 2 + 6 * n) * hC3
      -- 2.8.2. def:divides d := 120, n := n·(n + 1)·(n + 2)·(n + 3)·(n + 4), from 2.8.1
      exact ((Parley.Items.Stdlib.Divisibility.def_divides (d := (120 : ℤ)) (n := n * (n + 1) * (n + 2) * (n + 3) * (n + 4)))).mpr ⟨(0 : ℤ), s2_8_1⟩
    · skip
      -- 2.8.3. algebra, from C4
      have s2_8_3 : n * (n + 1) * (n + 2) * (n + 3) * (n + 4) = 120 * 0 := by linear_combination (n ^ 4 + 7 * n ^ 3 + 14 * n ^ 2 + 8 * n) * hC4
      -- 2.8.4. def:divides d := 120, n := n·(n + 1)·(n + 2)·(n + 3)·(n + 4), from 2.8.3
      exact ((Parley.Items.Stdlib.Divisibility.def_divides (d := (120 : ℤ)) (n := n * (n + 1) * (n + 2) * (n + 3) * (n + 4)))).mpr ⟨(0 : ℤ), s2_8_3⟩
    · skip
      -- 2.8.5. algebra, from C5
      have s2_8_5 : n * (n + 1) * (n + 2) * (n + 3) * (n + 4) = 120 * 0 := by linear_combination (n ^ 4 + 8 * n ^ 3 + 19 * n ^ 2 + 12 * n) * hC5
      -- 2.8.6. def:divides d := 120, n := n·(n + 1)·(n + 2)·(n + 3)·(n + 4), from 2.8.5
      exact ((Parley.Items.Stdlib.Divisibility.def_divides (d := (120 : ℤ)) (n := n * (n + 1) * (n + 2) * (n + 3) * (n + 4)))).mpr ⟨(0 : ℤ), s2_8_5⟩
    · skip
      -- 2.8.7. algebra, from C6
      have s2_8_7 : n * (n + 1) * (n + 2) * (n + 3) * (n + 4) = 120 * 0 := by linear_combination (n ^ 4 + 9 * n ^ 3 + 26 * n ^ 2 + 24 * n) * hC6
      -- 2.8.8. def:divides d := 120, n := n·(n + 1)·(n + 2)·(n + 3)·(n + 4), from 2.8.7
      exact ((Parley.Items.Stdlib.Divisibility.def_divides (d := (120 : ℤ)) (n := n * (n + 1) * (n + 2) * (n + 3) * (n + 4)))).mpr ⟨(0 : ℤ), s2_8_7⟩
    · skip
      -- 2.8.9. algebra, from C7
      have s2_8_9 : n * (n + 1) * (n + 2) * (n + 3) * (n + 4) = 120 * 0 := by linear_combination (n ^ 4 + 10 * n ^ 3 + 35 * n ^ 2 + 50 * n + 24) * hC7
      -- 2.8.10. def:divides d := 120, n := n·(n + 1)·(n + 2)·(n + 3)·(n + 4), from 2.8.9
      exact ((Parley.Items.Stdlib.Divisibility.def_divides (d := (120 : ℤ)) (n := n * (n + 1) * (n + 2) * (n + 3) * (n + 4)))).mpr ⟨(0 : ℤ), s2_8_9⟩
  · skip
    -- 2.9. mun:pos-int-nat m := n, from C8
    have s2_9 : 0 < n := by exact (Parley.Items.Stdlib.Numbers.mun_pos_int_nat (m := n) hC8)
    -- 2.10. mun:nat-minus-one, from 2.9
    have s2_10 : 0 ≤ n - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := n) s2_9)
    -- 2.11. lem:five-consecutive-natural m := n − 1, from 2.10
    have s2_11 : (120 : ℤ) ∣ (n - 1 + 1) * (n - 1 + 2) * (n - 1 + 3) * (n - 1 + 4) * (n - 1 + 5) := by exact (Parley.Proofs.Hammack.FiveConsecutiveDivisible.FiveConsecutiveNatural.five_consecutive_natural (m := n - 1) s2_10)
    -- 2.12. substitute
    have c1 : (n - 1 + 1) * (n - 1 + 2) * (n - 1 + 3) * (n - 1 + 4) * (n - 1 + 5) = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by ring1
    have row1 : (120 : ℤ) ∣ n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := Eq.subst (motive := (fun t : ℤ => (120 : ℤ) ∣ t)) c1 s2_11
    exact row1

end Parley.Proofs.Hammack.FiveConsecutiveDivisible.FiveConsecutiveDivisible
