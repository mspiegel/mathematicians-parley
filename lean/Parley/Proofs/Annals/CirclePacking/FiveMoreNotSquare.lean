module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Init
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Qify
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Divisibility
public import Parley.Proofs.Hammack.EightDividesOddSquare.EightDividesOddSquare

/-! Written from proofs/annals/circle-packing.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.CirclePacking.FiveMoreNotSquare

theorem five_more_not_square (a : ℤ) (hH2 : (8 : ℤ) ∣ a - 5) (w : ℤ) :
    a ≠ w ^ 2 := by
  -- the theorem. contradiction
  intro hS
  -- 1. obtain i: def:divides, from H2
  obtain ⟨i, s1⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (8 : ℤ)) (n := a - 5))).mp hH2
  -- 2. mun:even-or-odd
  have s2 : (2 : ℤ) ∣ w ∨ True ∧ ¬ (2 : ℤ) ∣ w := by exact (Parley.Items.Stdlib.Divisibility.mun_even_or_odd (n := w))
  -- 3. cases, from 2
  have s3 : ∃ k : ℤ, 1 = 2 * k := by
    rcases s2 with hC1 | hC2
    · skip
      -- 3.1. obtain u: mun:even-form, from C1
      obtain ⟨u, s3_1⟩ := ((Parley.Items.Stdlib.Divisibility.mun_even_form (n := w))).mp hC1
      -- 3.2. calculation
      have s3_2 : 1 = 2 * (2 * u ^ 2 - 4 * i - 2) := by
        calc (1 : ℤ) = w ^ 2 - 5 - 8 * i + 1 := by linear_combination hS + (-1) * s1
          _ = (2 * u) ^ 2 - 5 - 8 * i + 1 := congrArg (fun t : ℤ => t ^ 2 - 5 - 8 * i + 1) s3_1
          _ = 2 * (2 * u ^ 2 - 4 * i - 2) := by ring1
      -- 3.3. exhibit, from 3.2
      exact ⟨2 * u ^ 2 - 4 * i - 2, s3_2⟩
    · skip
      -- 3.4. thm:eight-divides-odd-square, from C2
      have s3_4 : (8 : ℤ) ∣ w ^ 2 - 1 := by exact (Parley.Proofs.Hammack.EightDividesOddSquare.EightDividesOddSquare.eight_divides_odd_square (n := w) hC2)
      -- 3.5. obtain m: def:divides, from 3.4
      obtain ⟨m, s3_5⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (8 : ℤ)) (n := w ^ 2 - 1))).mp s3_4
      -- 3.6. algebra, from S, 1, 3.5
      have s3_6 : 1 = 2 * (m - i) := by qify at *; linear_combination ((1 / 4 : ℚ)) * hS + (-(1 / 4 : ℚ)) * s1 + ((1 / 4 : ℚ)) * s3_5
      -- 3.7. exhibit, from 3.6
      exact ⟨m - i, s3_6⟩
  -- 4. def:divides, from 3
  have s4 : (2 : ℤ) ∣ (1 : ℤ) := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (2 : ℤ)) (n := (1 : ℤ)))).mpr s3
  -- 5. mun:divides-one, from 4
  have s5 : (2 : ℤ) = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_one (d := (2 : ℤ)) (by norm_num) s4)
  exact absurd s5 (by norm_num)

end Parley.Proofs.Annals.CirclePacking.FiveMoreNotSquare
