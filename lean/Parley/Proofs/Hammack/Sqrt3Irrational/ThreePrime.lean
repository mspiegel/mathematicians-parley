module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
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
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/hammack/sqrt3-irrational.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.Sqrt3Irrational.ThreePrime

lemma three_prime :
    Nat.Prime (3 : ℤ).toNat := by
  -- the theorem. proof
  have hG : ∀ d : ℤ, 0 < d → d ∣ (3 : ℤ) → d = 1 ∨ d = 3 := by
    intro d hK
    intro hH
    -- 1. mun:divides-le e := d, m := 3, from H
    have s1 : d ≤ 3 := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_le (e := d) hK (m := (3 : ℤ)) (by norm_num) hH)
    -- 2. inequalities, from K
    have s2 : 1 ≤ d := by linarith only [hK]
    -- 3. def:range-between k := d, a := 1, b := 3, from 1, 2
    have s3 : d ∈ Finset.Icc (1 : ℤ) (3 : ℤ) := ((Parley.Items.Stdlib.Sums.def_range_between (k := d) (a := (1 : ℤ)) (b := (3 : ℤ)))).mpr ⟨s2, s1⟩
    -- 4. inspection, from 3
    have s4 : (d = 1 ∨ d = 2) ∨ d = 3 := by (have h := s3; norm_num [Finset.mem_Icc, Set.mem_Icc] at h; norm_cast at h; omega)
    -- 5. cases, from 4
    rcases s4 with (hC1 | hC2) | hC3
    · skip
      -- 5.1. mun:or-left, from C1
      exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := d = 1) (Q := d = 3) hC1)
    · skip
      -- 5.2. substitute d = 2 (C2) into H
      have s5_2 : (2 : ℤ) ∣ (3 : ℤ) := by (have h := Eq.subst (motive := (fun t : ℤ => t ∣ (3 : ℤ))) hC2 hH; revert h; norm_num)
      -- 5.3. obtain k: def:divides d := 2, n := 3, from 5.2
      obtain ⟨k, s5_3⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (2 : ℤ)) (n := (3 : ℤ)))).mp s5_2
      -- 5.4. def:even n := 3, from 5.3
      have s5_4 : Even (3 : ℤ) := ((Parley.Items.Stdlib.Divisibility.def_even (n := (3 : ℤ)))).mpr ⟨k, s5_3⟩
      -- 5.5. arithmetic
      have s5_5 : (3 : ℤ) = 2 * 1 + 1 := by norm_num
      -- 5.6. def:odd n := 3, from 5.5
      have s5_6 : Odd (3 : ℤ) := ((Parley.Items.Stdlib.Divisibility.def_odd (n := (3 : ℤ)))).mpr ⟨(1 : ℤ), by norm_num⟩
      -- 5.7. mun:not-both n := 3, from 5.4
      have s5_7 : ¬ Odd (3 : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_not_both (n := (3 : ℤ)) s5_4)
      exact absurd s5_6 s5_7
    · skip
      -- 5.8. mun:or-right, from C3
      exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := d = 1) (Q := d = 3) hC3)
  -- the suffices line. def:prime p := 3, from G
  exact ((Parley.Items.Stdlib.Divisibility.def_prime (p := (3 : ℤ)) (by norm_num))).mpr ⟨by norm_num, hG⟩

end Parley.Proofs.Hammack.Sqrt3Irrational.ThreePrime
