module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility

/-! Written from proofs/setmm/odd-before-even.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.OddBeforeEven.OddBeforeEven

theorem odd_before_even (N : ℤ) :
    (True ∧ ¬ (2 : ℤ) ∣ N ↔ (2 : ℤ) ∣ N + 1) := by
  -- the theorem. both directions
  constructor
  · skip
    intro hD1
    -- 1. obtain k: mun:odd-form, from D1
    obtain ⟨k, s1⟩ := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := N))).mp hD1
    -- 2. algebra, from 1
    have s2 : N + 1 = 2 * (k + 1) := by linear_combination s1
    -- 3. def:divides d := 2, n := N + 1, from 2
    exact ((Parley.Items.Stdlib.Divisibility.def_divides (d := (2 : ℤ)) (n := N + 1))).mpr ⟨k + 1, s2⟩
  · skip
    intro hD2
    -- 4. obtain j: def:divides d := 2, n := N + 1, from D2
    obtain ⟨j, s4⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (2 : ℤ)) (n := N + 1))).mp hD2
    -- 5. algebra, from 4
    have s5 : N = 2 * (j - 1) + 1 := by linear_combination s4
    -- 6. mun:odd-form n := N, from 5
    exact ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := N))).mpr ⟨j - 1, s5⟩

end Parley.Proofs.Setmm.OddBeforeEven.OddBeforeEven
