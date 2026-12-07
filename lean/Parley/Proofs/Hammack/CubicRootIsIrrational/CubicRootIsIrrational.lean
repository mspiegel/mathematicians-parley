module

public import Batteries.Classes.RatCast
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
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
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Qify
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Wiedijk.Sqrt2Irrational.LowestTerms

/-! Written from proofs/hammack/cubic-root-is-irrational.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.CubicRootIsIrrational.CubicRootIsIrrational

theorem cubic_root_is_irrational (x : ℝ) (hH2 : x ^ 3 + x + 3 = 0) :
    Irrational x := by
  -- the theorem. contradiction
  have hG : ¬ (∃ m : ℚ, (m : ℝ) = x) := by
    intro hS
    -- 1. obtain p, q: lem:lowest-terms, from S
    obtain ⟨p, q, ⟨⟨s1a, s1b⟩, s1c⟩⟩ := (Parley.Proofs.Wiedijk.Sqrt2Irrational.LowestTerms.lowest_terms (x := (Classical.choose hS)))
    replace s1b : x = (p : ℝ) / (q : ℝ) := by rw [← Classical.choose_spec hS]; exact_mod_cast s1b
    -- 2. substitute x = p/q (line 1) into H2
    have s2 : ((p : ℚ) / (q : ℚ)) ^ 3 + (p : ℚ) / (q : ℚ) + 3 = 0 := by (have h := Eq.subst (motive := (fun t : ℝ => t ^ 3 + t + 3 = 0)) s1b hH2; push_cast at h ⊢; exact_mod_cast h)
    -- 3. algebra, from 2
    have r30_1 : q ≠ 0 := ne_of_gt (by linarith only [s1a])
    have s3 : p ^ 3 + p * q ^ 2 + 3 * q ^ 3 = 0 := by qify at *; have hz1 : (q : ℚ) ≠ 0 := (by exact_mod_cast r30_1); linear_combination (norm := (field)) ((q : ℚ) ^ 3) * s2
    -- 4. mun:even-or-odd n := p
    have s4 : Even p ∨ Odd p := by exact (Parley.Items.Stdlib.Divisibility.mun_even_or_odd (n := p))
    -- 5. cases, from 4
    have s5 : Even (1 : ℤ) := by
      rcases s4 with hC1 | hC4
      · skip
        -- 5.1. obtain r: def:even n := p, from C1
        obtain ⟨r, s5_1⟩ := ((Parley.Items.Stdlib.Divisibility.def_even (n := p))).mp hC1
        -- 5.2. mun:even-or-odd n := q
        have s5_2 : Even q ∨ Odd q := by exact (Parley.Items.Stdlib.Divisibility.mun_even_or_odd (n := q))
        -- 5.3. cases, from 5.2
        rcases s5_2 with hC2 | hC3
        · skip
          -- 5.3.1. obtain s: def:even n := q, from C2
          obtain ⟨s, s5_3_1⟩ := ((Parley.Items.Stdlib.Divisibility.def_even (n := q))).mp hC2
          -- 5.3.2. def:divides d := 2, n := p, from 5.1
          have s5_3_2 : (2 : ℤ) ∣ p := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (2 : ℤ)) (n := p))).mpr ⟨r, s5_1⟩
          -- 5.3.3. def:divides d := 2, n := q, from 5.3.1
          have s5_3_3 : (2 : ℤ) ∣ q := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (2 : ℤ)) (n := q))).mpr ⟨s, s5_3_1⟩
          -- 5.3.4. exhibit, from 5.3.2, 5.3.3
          have r64_1 : (2 : ℤ) > 1 := by norm_num
          have s5_3_4 : ∃ d : ℤ, (d > 1 ∧ d ∣ p) ∧ d ∣ q := ⟨(2 : ℤ), ⟨⟨by norm_num, s5_3_2⟩, s5_3_3⟩⟩
          exact absurd s5_3_4 s1c
        · skip
          -- 5.3.5. obtain s: def:odd n := q, from C3
          obtain ⟨s, s5_3_5⟩ := ((Parley.Items.Stdlib.Divisibility.def_odd (n := q))).mp hC3
          -- 5.3.6. substitute
          have s5_3_6 : (2 * r) ^ 3 + 2 * r * (2 * s + 1) ^ 2 + 3 * (2 * s + 1) ^ 3 = 0 := by
            have c1 : p = 2 * r := congrArg (fun t : ℤ => t) s5_1
            have row1 : (2 * r) ^ 3 + 2 * r * q ^ 2 + 3 * q ^ 3 = 0 := Eq.subst (motive := (fun t : ℤ => t ^ 3 + t * q ^ 2 + 3 * q ^ 3 = 0)) c1 s3
            have c2 : q = 2 * s + 1 := congrArg (fun t : ℤ => t) s5_3_5
            have row2 : (2 * r) ^ 3 + 2 * r * (2 * s + 1) ^ 2 + 3 * (2 * s + 1) ^ 3 = 0 := Eq.subst (motive := (fun t : ℤ => (2 * r) ^ 3 + 2 * r * t ^ 2 + 3 * t ^ 3 = 0)) c2 row1
            exact row2
          -- 5.3.7. algebra, from 5.3.6
          have s5_3_7 : 1 = 2 * -(4 * r ^ 3 + 4 * r * s ^ 2 + 4 * r * s + r + 12 * s ^ 3 + 18 * s ^ 2 + 9 * s + 1) := by linear_combination s5_3_6
          -- 5.3.8. def:even n := 1, from 5.3.7
          exact ((Parley.Items.Stdlib.Divisibility.def_even (n := (1 : ℤ)))).mpr ⟨-(4 * r ^ 3 + 4 * r * s ^ 2 + 4 * r * s + r + 12 * s ^ 3 + 18 * s ^ 2 + 9 * s + 1), s5_3_7⟩
      · skip
        -- 5.4. obtain r: def:odd n := p, from C4
        obtain ⟨r, s5_4⟩ := ((Parley.Items.Stdlib.Divisibility.def_odd (n := p))).mp hC4
        -- 5.5. substitute p = 2r + 1 (line 5.4) into line 3
        have s5_5 : (2 * r + 1) ^ 3 + (2 * r + 1) * q ^ 2 + 3 * q ^ 3 = 0 := Eq.subst (motive := (fun t : ℤ => t ^ 3 + t * q ^ 2 + 3 * q ^ 3 = 0)) s5_4 s3
        -- 5.6. mun:even-or-odd n := q
        have s5_6 : Even q ∨ Odd q := by exact (Parley.Items.Stdlib.Divisibility.mun_even_or_odd (n := q))
        -- 5.7. cases, from 5.6
        rcases s5_6 with hC5 | hC6
        · skip
          -- 5.7.1. obtain s: def:even n := q, from C5
          obtain ⟨s, s5_7_1⟩ := ((Parley.Items.Stdlib.Divisibility.def_even (n := q))).mp hC5
          -- 5.7.2. substitute q = 2s (line 5.7.1) into line 5.5
          have s5_7_2 : (2 * r + 1) ^ 3 + (2 * r + 1) * (2 * s) ^ 2 + 3 * (2 * s) ^ 3 = 0 := Eq.subst (motive := (fun t : ℤ => (2 * r + 1) ^ 3 + (2 * r + 1) * t ^ 2 + 3 * t ^ 3 = 0)) s5_7_1 s5_5
          -- 5.7.3. algebra, from 5.7.2
          have s5_7_3 : 1 = 2 * -(4 * r ^ 3 + 6 * r ^ 2 + 3 * r + 4 * r * s ^ 2 + 2 * s ^ 2 + 12 * s ^ 3) := by linear_combination s5_7_2
          -- 5.7.4. def:even n := 1, from 5.7.3
          exact ((Parley.Items.Stdlib.Divisibility.def_even (n := (1 : ℤ)))).mpr ⟨-(4 * r ^ 3 + 6 * r ^ 2 + 3 * r + 4 * r * s ^ 2 + 2 * s ^ 2 + 12 * s ^ 3), s5_7_3⟩
        · skip
          -- 5.7.5. obtain s: def:odd n := q, from C6
          obtain ⟨s, s5_7_5⟩ := ((Parley.Items.Stdlib.Divisibility.def_odd (n := q))).mp hC6
          -- 5.7.6. substitute q = 2s + 1 (line 5.7.5) into line 5.5
          have s5_7_6 : (2 * r + 1) ^ 3 + (2 * r + 1) * (2 * s + 1) ^ 2 + 3 * (2 * s + 1) ^ 3 = 0 := Eq.subst (motive := (fun t : ℤ => (2 * r + 1) ^ 3 + (2 * r + 1) * t ^ 2 + 3 * t ^ 3 = 0)) s5_7_5 s5_5
          -- 5.7.7. algebra, from 5.7.6
          have s5_7_7 : 1 = 2 * -(4 * r ^ 3 + 6 * r ^ 2 + 4 * r + 4 * r * s ^ 2 + 4 * r * s + 12 * s ^ 3 + 20 * s ^ 2 + 11 * s + 2) := by linear_combination s5_7_6
          -- 5.7.8. def:even n := 1, from 5.7.7
          exact ((Parley.Items.Stdlib.Divisibility.def_even (n := (1 : ℤ)))).mpr ⟨-(4 * r ^ 3 + 6 * r ^ 2 + 4 * r + 4 * r * s ^ 2 + 4 * r * s + 12 * s ^ 3 + 20 * s ^ 2 + 11 * s + 2), s5_7_7⟩
    -- 6. mun:not-both n := 1, from 5
    have s6 : ¬ Odd (1 : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_not_both (n := (1 : ℤ)) s5)
    -- 7. arithmetic
    have s7 : Odd (1 : ℤ) := by norm_num
    exact s6 s7
  -- the suffices line. def:irrational, from G
  exact ((Parley.Items.Stdlib.Numbers.def_irrational (x := x))).mpr ⟨by trivial, hG⟩

end Parley.Proofs.Hammack.CubicRootIsIrrational.CubicRootIsIrrational
