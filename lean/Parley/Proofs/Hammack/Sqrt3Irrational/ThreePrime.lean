module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning

/-! Written from proofs/hammack/sqrt3-irrational.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.Sqrt3Irrational.ThreePrime

lemma three_prime :
    Nat.Prime (3 : ℤ).toNat := by
  -- 1. proof
  have s1 : ∀ d : ℤ, 0 < d → d ∣ (3 : ℤ) → d = 1 ∨ d = 3 := by
    intro d hK
    intro hH
    -- 1.1. mun:divides-le e := d, m := 3, from H
    have s1_1 : d ≤ 3 := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_le (e := d) hK (m := (3 : ℤ)) (by norm_num) hH)
    -- 1.2. inequalities, from K
    have s1_2 : 1 ≤ d := by linarith only [hK]
    -- 1.3. mun:le-cases x := 1, y := d, from 1.2
    have s1_3 : 1 < d ∨ 1 = d := by exact ((Parley.Items.Stdlib.Numbers.mun_le_cases (x := (1 : ℤ)) (y := d))).mp s1_2
    -- 1.4. cases, from 1.3
    rcases s1_3 with hC1 | hC4
    · skip
      -- 1.4.1. mun:integer-step m := 1, n := d, from C1
      have s1_4_1 : 1 + 1 ≤ d := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := (1 : ℤ)) (n := d) hC1)
      -- 1.4.2. inequalities, from 1.4.1
      have s1_4_2 : 2 ≤ d := by linarith only [s1_4_1]
      -- 1.4.3. mun:le-cases x := 2, y := d, from 1.4.2
      have s1_4_3 : 2 < d ∨ 2 = d := by exact ((Parley.Items.Stdlib.Numbers.mun_le_cases (x := (2 : ℤ)) (y := d))).mp s1_4_2
      -- 1.4.4. cases, from 1.4.3
      rcases s1_4_3 with hC2 | hC3
      · skip
        -- 1.4.4.1. mun:integer-step m := 2, n := d, from C2
        have s1_4_4_1 : 2 + 1 ≤ d := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := (2 : ℤ)) (n := d) hC2)
        -- 1.4.4.2. inequalities, from 1.4.4.1
        have s1_4_4_2 : 3 ≤ d := by linarith only [s1_4_4_1]
        -- 1.4.4.3. antisymmetry, from 1.1, 1.4.4.2
        have s1_4_4_3 : d = 3 := le_antisymm s1_1 s1_4_4_2
        -- 1.4.4.4. mun:or-right, from 1.4.4.3
        exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := d = 1) (Q := d = 3) s1_4_4_3)
      · skip
        -- 1.4.4.5. substitute d = 2 (C3) into H
        have s1_4_4_5 : (2 : ℤ) ∣ (3 : ℤ) := by (have h := Eq.subst (motive := (fun t : ℤ => t ∣ (3 : ℤ))) hC3.symm hH; revert h; norm_num)
        -- 1.4.4.6. obtain k: def:divides d := 2, n := 3, from 1.4.4.5
        obtain ⟨k, s1_4_4_6⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (2 : ℤ)) (n := (3 : ℤ)))).mp s1_4_4_5
        -- 1.4.4.7. def:even n := 3, from 1.4.4.6
        have s1_4_4_7 : Even (3 : ℤ) := ((Parley.Items.Stdlib.Divisibility.def_even (n := (3 : ℤ)))).mpr ⟨k, s1_4_4_6⟩
        -- 1.4.4.8. arithmetic
        have s1_4_4_8 : (3 : ℤ) = 2 * 1 + 1 := by norm_num
        -- 1.4.4.9. def:odd n := 3, from 1.4.4.8
        have s1_4_4_9 : Odd (3 : ℤ) := ((Parley.Items.Stdlib.Divisibility.def_odd (n := (3 : ℤ)))).mpr ⟨(1 : ℤ), by norm_num⟩
        -- 1.4.4.10. mun:not-both n := 3, from 1.4.4.7
        have s1_4_4_10 : ¬ Odd (3 : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_not_both (n := (3 : ℤ)) s1_4_4_7)
        exact absurd s1_4_4_9 s1_4_4_10
    · skip
      -- 1.4.5. mun:or-left, from C4
      exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := d = 1) (Q := d = 3) hC4.symm)
  -- 2. def:prime p := 3, from 1
  exact ((Parley.Items.Stdlib.Divisibility.def_prime (p := (3 : ℤ)) (by norm_num))).mpr ⟨by norm_num, s1⟩

end Parley.Proofs.Hammack.Sqrt3Irrational.ThreePrime
