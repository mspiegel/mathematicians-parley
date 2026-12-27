module

public import PowerTactics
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
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.PowerOfMinusOne

lemma power_of_minus_one (N : ℤ) (hH1 : 0 ≤ N) :
    (((-1) ^ N.toNat : ℤ) = 1 ∨ ((-1) ^ N.toNat : ℤ) = -1) := by
  -- 1. mun:even-or-odd
  have s1 : (2 : ℤ) ∣ N ∨ True ∧ ¬ (2 : ℤ) ∣ N := by exact (Parley.Items.Stdlib.Divisibility.mun_even_or_odd (n := N))
  -- 2. cases, from 1
  rcases s1 with hC1 | hC2
  · skip
    -- 2.1. obtain k: mun:even-form, from C1
    obtain ⟨k, s2_1⟩ := ((Parley.Items.Stdlib.Divisibility.mun_even_form (n := N))).mp hC1
    -- 2.2. mun:minus-one-even-power
    have s2_2 : ((-1) ^ (2 * k) : ℚ) = 1 := by exact (Parley.Items.Stdlib.Numbers.mun_minus_one_even_power (n := k))
    -- 2.3. substitute N = 2k (line 2.1) into line 2.2
    have s2_3 : ((-1) ^ N.toNat : ℤ) = 1 := by (have hyp := Eq.subst (motive := (fun t : ℤ => ((-1) ^ t : ℚ) = 1)) s2_1.symm s2_2; simp only [parley_zpow_toNat (n := N) (h := hH1)] at hyp ⊢; exact_mod_cast hyp)
    -- 2.4. mun:or-left, from 2.3
    exact (Parley.Items.Stdlib.Reasoning.mun_or_left (P := ((-1) ^ N.toNat : ℤ) = 1) (Q := ((-1) ^ N.toNat : ℤ) = -1) s2_3)
  · skip
    -- 2.5. mun:minus-one-odd-power, from C2
    have s2_5 : ((-1) ^ N.toNat : ℤ) = -1 := by (have hyp := (Parley.Items.Stdlib.Numbers.mun_minus_one_odd_power (n := N) hC2); simp only [parley_zpow_toNat (n := N) (h := hH1)] at hyp ⊢; exact_mod_cast hyp)
    -- 2.6. mun:or-right, from 2.5
    exact (Parley.Items.Stdlib.Reasoning.mun_or_right (P := ((-1) ^ N.toNat : ℤ) = 1) (Q := ((-1) ^ N.toNat : ℤ) = -1) s2_5)

end Parley.Proofs.Wiedijk.QuadraticReciprocity.PowerOfMinusOne
