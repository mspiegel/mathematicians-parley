module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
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
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Reasoning
public import Parley.Proofs.Wiedijk.Sqrt2Irrational.EvenSquare

/-! Written from proofs/wiedijk/pythagorean-triples.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.PythagoreanTriples.EvenLeg

lemma even_leg (a : ℤ) (hH1 : 0 < a) (b : ℤ) (hH2 : 0 < b) (c : ℤ) (hH3 : 0 < c) (hH4 : a ^ 2 + b ^ 2 = c ^ 2) :
    ((2 : ℤ) ∣ a ∨ (2 : ℤ) ∣ b) := by
  -- 1. mun:even-or-odd n := a
  have s1 : (2 : ℤ) ∣ a ∨ True ∧ ¬ (2 : ℤ) ∣ a := by exact (Parley.Items.Stdlib.Divisibility.mun_even_or_odd (n := a))
  -- 2. cases, from 1
  rcases s1 with hC1 | hC2
  · skip
    -- 2.1. mun:or-left, from C1
    exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := (2 : ℤ) ∣ a) (Q := (2 : ℤ) ∣ b) hC1)
  · skip
    -- 2.2. contradiction
    have s2_2 : ¬ (True ∧ ¬ (2 : ℤ) ∣ b) := by
      intro hS
      -- 2.2.1. obtain p: mun:odd-form n := a, from C2
      obtain ⟨p, s2_2_1⟩ := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := a))).mp hC2
      -- 2.2.2. obtain q: mun:odd-form n := b, from S
      obtain ⟨q, s2_2_2⟩ := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := b))).mp hS
      -- 2.2.3. substitute
      have s2_2_3 : (2 * p + 1) ^ 2 + (2 * q + 1) ^ 2 = c ^ 2 := by
        have c1 : a = 2 * p + 1 := congrArg (fun t : ℤ => t) s2_2_1
        have row1 : (2 * p + 1) ^ 2 + b ^ 2 = c ^ 2 := Eq.subst (motive := (fun t : ℤ => t ^ 2 + b ^ 2 = c ^ 2)) c1 hH4
        have c2 : b = 2 * q + 1 := congrArg (fun t : ℤ => t) s2_2_2
        have row2 : (2 * p + 1) ^ 2 + (2 * q + 1) ^ 2 = c ^ 2 := Eq.subst (motive := (fun t : ℤ => (2 * p + 1) ^ 2 + t ^ 2 = c ^ 2)) c2 row1
        exact row2
      -- 2.2.4. calculation
      have s2_2_4 : c ^ 2 = 2 * (2 * p ^ 2 + 2 * p + 2 * q ^ 2 + 2 * q + 1) := by
        calc c ^ 2 = (2 * p + 1) ^ 2 + (2 * q + 1) ^ 2 := s2_2_3.symm
          _ = 2 * (2 * p ^ 2 + 2 * p + 2 * q ^ 2 + 2 * q + 1) := by ring1
      -- 2.2.5. mun:even-form n := c², from 2.2.4
      have s2_2_5 : (2 : ℤ) ∣ c ^ 2 := ((Parley.Items.Stdlib.Divisibility.mun_even_form (n := c ^ 2))).mpr ⟨2 * p ^ 2 + 2 * p + 2 * q ^ 2 + 2 * q + 1, s2_2_4⟩
      -- 2.2.6. lem:even-square n := c, from 2.2.5
      have s2_2_6 : (2 : ℤ) ∣ c := by exact (Parley.Proofs.Wiedijk.Sqrt2Irrational.EvenSquare.even_square (n := c) s2_2_5)
      -- 2.2.7. obtain r: mun:even-form n := c, from 2.2.6
      obtain ⟨r, s2_2_7⟩ := ((Parley.Items.Stdlib.Divisibility.mun_even_form (n := c))).mp s2_2_6
      -- 2.2.8. substitute c = 2r (line 2.2.7) into line 2.2.3
      have s2_2_8 : (2 * p + 1) ^ 2 + (2 * q + 1) ^ 2 = (2 * r) ^ 2 := Eq.subst (motive := (fun t : ℤ => (2 * p + 1) ^ 2 + (2 * q + 1) ^ 2 = t ^ 2)) s2_2_7 s2_2_3
      -- 2.2.9. algebra, from 2.2.8
      have s2_2_9 : 2 = 4 * (r ^ 2 - p ^ 2 - p - q ^ 2 - q) := by linear_combination s2_2_8
      -- 2.2.10. def:divides d := 4, n := 2, from 2.2.9
      have s2_2_10 : (4 : ℤ) ∣ (2 : ℤ) := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (4 : ℤ)) (n := (2 : ℤ)))).mpr ⟨r ^ 2 - p ^ 2 - p - q ^ 2 - q, s2_2_9⟩
      exact absurd s2_2_10 (by norm_num)
    -- 2.3. mun:even-or-odd n := b
    have s2_3 : (2 : ℤ) ∣ b ∨ True ∧ ¬ (2 : ℤ) ∣ b := by exact (Parley.Items.Stdlib.Divisibility.mun_even_or_odd (n := b))
    -- 2.4. mun:disjunctive-syllogism P := b is even, Q := b is odd, from 2.2, 2.3
    have s2_4 : (2 : ℤ) ∣ b := by exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism (P := (2 : ℤ) ∣ b) (Q := True ∧ ¬ (2 : ℤ) ∣ b) s2_3 s2_2)
    -- 2.5. mun:or-right, from 2.4
    exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := (2 : ℤ) ∣ a) (Q := (2 : ℤ) ∣ b) s2_4)

end Parley.Proofs.Wiedijk.PythagoreanTriples.EvenLeg
