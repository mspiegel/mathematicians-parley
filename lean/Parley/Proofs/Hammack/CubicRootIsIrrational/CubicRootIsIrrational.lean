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
    -- 5. mun:even-or-odd n := q
    have s5 : Even q ∨ Odd q := by exact (Parley.Items.Stdlib.Divisibility.mun_even_or_odd (n := q))
    -- 6. cases, from 4, 5
    have s6 : Even (1 : ℤ) := by
      rcases s4, s5 with ⟨_ | _, _ | _⟩
      · skip
        rename_i hC1 hC2
        -- 6.1. obtain r: def:even n := p, from C1
        obtain ⟨r, s6_1⟩ := ((Parley.Items.Stdlib.Divisibility.def_even (n := p))).mp hC1
        -- 6.2. obtain s: def:even n := q, from C2
        obtain ⟨s, s6_2⟩ := ((Parley.Items.Stdlib.Divisibility.def_even (n := q))).mp hC2
        -- 6.3. def:divides d := 2, n := p, from 6.1
        have s6_3 : (2 : ℤ) ∣ p := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (2 : ℤ)) (n := p))).mpr ⟨r, s6_1⟩
        -- 6.4. def:divides d := 2, n := q, from 6.2
        have s6_4 : (2 : ℤ) ∣ q := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (2 : ℤ)) (n := q))).mpr ⟨s, s6_2⟩
        -- 6.5. exhibit, from 6.3, 6.4
        have r59_1 : (2 : ℤ) > 1 := by norm_num
        have s6_5 : ∃ d : ℤ, (d > 1 ∧ d ∣ p) ∧ d ∣ q := ⟨(2 : ℤ), ⟨⟨by norm_num, s6_3⟩, s6_4⟩⟩
        exact absurd s6_5 s1c
      · skip
        rename_i hC3 hC4
        -- 6.6. obtain r: def:even n := p, from C3
        obtain ⟨r, s6_6⟩ := ((Parley.Items.Stdlib.Divisibility.def_even (n := p))).mp hC3
        -- 6.7. obtain s: def:odd n := q, from C4
        obtain ⟨s, s6_7⟩ := ((Parley.Items.Stdlib.Divisibility.def_odd (n := q))).mp hC4
        -- 6.8. substitute
        have s6_8 : (2 * r) ^ 3 + 2 * r * (2 * s + 1) ^ 2 + 3 * (2 * s + 1) ^ 3 = 0 := by
          have c1 : p = 2 * r := congrArg (fun t : ℤ => t) s6_6
          have row1 : (2 * r) ^ 3 + 2 * r * q ^ 2 + 3 * q ^ 3 = 0 := Eq.subst (motive := (fun t : ℤ => t ^ 3 + t * q ^ 2 + 3 * q ^ 3 = 0)) c1 s3
          have c2 : q = 2 * s + 1 := congrArg (fun t : ℤ => t) s6_7
          have row2 : (2 * r) ^ 3 + 2 * r * (2 * s + 1) ^ 2 + 3 * (2 * s + 1) ^ 3 = 0 := Eq.subst (motive := (fun t : ℤ => (2 * r) ^ 3 + 2 * r * t ^ 2 + 3 * t ^ 3 = 0)) c2 row1
          exact row2
        -- 6.9. algebra, from 6.8
        have s6_9 : 1 = 2 * -(4 * r ^ 3 + 4 * r * s ^ 2 + 4 * r * s + r + 12 * s ^ 3 + 18 * s ^ 2 + 9 * s + 1) := by linear_combination s6_8
        -- 6.10. def:even n := 1, from 6.9
        exact ((Parley.Items.Stdlib.Divisibility.def_even (n := (1 : ℤ)))).mpr ⟨-(4 * r ^ 3 + 4 * r * s ^ 2 + 4 * r * s + r + 12 * s ^ 3 + 18 * s ^ 2 + 9 * s + 1), s6_9⟩
      · skip
        rename_i hC5 hC6
        -- 6.11. obtain r: def:odd n := p, from C5
        obtain ⟨r, s6_11⟩ := ((Parley.Items.Stdlib.Divisibility.def_odd (n := p))).mp hC5
        -- 6.12. obtain s: def:even n := q, from C6
        obtain ⟨s, s6_12⟩ := ((Parley.Items.Stdlib.Divisibility.def_even (n := q))).mp hC6
        -- 6.13. substitute
        have s6_13 : (2 * r + 1) ^ 3 + (2 * r + 1) * (2 * s) ^ 2 + 3 * (2 * s) ^ 3 = 0 := by
          have c1 : p = 2 * r + 1 := congrArg (fun t : ℤ => t) s6_11
          have row1 : (2 * r + 1) ^ 3 + (2 * r + 1) * q ^ 2 + 3 * q ^ 3 = 0 := Eq.subst (motive := (fun t : ℤ => t ^ 3 + t * q ^ 2 + 3 * q ^ 3 = 0)) c1 s3
          have c2 : q = 2 * s := congrArg (fun t : ℤ => t) s6_12
          have row2 : (2 * r + 1) ^ 3 + (2 * r + 1) * (2 * s) ^ 2 + 3 * (2 * s) ^ 3 = 0 := Eq.subst (motive := (fun t : ℤ => (2 * r + 1) ^ 3 + (2 * r + 1) * t ^ 2 + 3 * t ^ 3 = 0)) c2 row1
          exact row2
        -- 6.14. algebra, from 6.13
        have s6_14 : 1 = 2 * -(4 * r ^ 3 + 6 * r ^ 2 + 3 * r + 4 * r * s ^ 2 + 2 * s ^ 2 + 12 * s ^ 3) := by linear_combination s6_13
        -- 6.15. def:even n := 1, from 6.14
        exact ((Parley.Items.Stdlib.Divisibility.def_even (n := (1 : ℤ)))).mpr ⟨-(4 * r ^ 3 + 6 * r ^ 2 + 3 * r + 4 * r * s ^ 2 + 2 * s ^ 2 + 12 * s ^ 3), s6_14⟩
      · skip
        rename_i hC7 hC8
        -- 6.16. obtain r: def:odd n := p, from C7
        obtain ⟨r, s6_16⟩ := ((Parley.Items.Stdlib.Divisibility.def_odd (n := p))).mp hC7
        -- 6.17. obtain s: def:odd n := q, from C8
        obtain ⟨s, s6_17⟩ := ((Parley.Items.Stdlib.Divisibility.def_odd (n := q))).mp hC8
        -- 6.18. substitute
        have s6_18 : (2 * r + 1) ^ 3 + (2 * r + 1) * (2 * s + 1) ^ 2 + 3 * (2 * s + 1) ^ 3 = 0 := by
          have c1 : p = 2 * r + 1 := congrArg (fun t : ℤ => t) s6_16
          have row1 : (2 * r + 1) ^ 3 + (2 * r + 1) * q ^ 2 + 3 * q ^ 3 = 0 := Eq.subst (motive := (fun t : ℤ => t ^ 3 + t * q ^ 2 + 3 * q ^ 3 = 0)) c1 s3
          have c2 : q = 2 * s + 1 := congrArg (fun t : ℤ => t) s6_17
          have row2 : (2 * r + 1) ^ 3 + (2 * r + 1) * (2 * s + 1) ^ 2 + 3 * (2 * s + 1) ^ 3 = 0 := Eq.subst (motive := (fun t : ℤ => (2 * r + 1) ^ 3 + (2 * r + 1) * t ^ 2 + 3 * t ^ 3 = 0)) c2 row1
          exact row2
        -- 6.19. algebra, from 6.18
        have s6_19 : 1 = 2 * -(4 * r ^ 3 + 6 * r ^ 2 + 4 * r + 4 * r * s ^ 2 + 4 * r * s + 12 * s ^ 3 + 20 * s ^ 2 + 11 * s + 2) := by linear_combination s6_18
        -- 6.20. def:even n := 1, from 6.19
        exact ((Parley.Items.Stdlib.Divisibility.def_even (n := (1 : ℤ)))).mpr ⟨-(4 * r ^ 3 + 6 * r ^ 2 + 4 * r + 4 * r * s ^ 2 + 4 * r * s + 12 * s ^ 3 + 20 * s ^ 2 + 11 * s + 2), s6_19⟩
    -- 7. mun:not-both n := 1, from 6
    have s7 : ¬ Odd (1 : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_not_both (n := (1 : ℤ)) s6)
    -- 8. arithmetic
    have s8 : Odd (1 : ℤ) := by norm_num
    exact s7 s8
  -- the suffices line. def:irrational, from G
  exact ((Parley.Items.Stdlib.Numbers.def_irrational (x := x))).mpr ⟨by trivial, hG⟩

end Parley.Proofs.Hammack.CubicRootIsIrrational.CubicRootIsIrrational
