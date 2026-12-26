module

public import PowerTactics
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers
public import Parley.Tests.Elaborator.ACongruentPowerInTwoForms.APowerCongruentToOne

/-! Written from tests/elaborator/a-congruent-power-in-two-forms.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ACongruentPowerInTwoForms.ThePowerPutAtAnotherExponent

theorem the_power_put_at_another_exponent (p : ℤ) (hH1 : 0 < p) (h : ℤ) (hH2 : 0 < h) (hH3 : p = 2 * h + 1) (a : ℤ) (hH5 : ∀ n : ℤ, 0 ≤ n → a ^ n.toNat ≡ (1 : ℤ) [ZMOD p]) :
    a ^ (2 * h).toNat ≡ (1 : ℤ) [ZMOD p] := by
  -- 1. thm:a-power-congruent-to-one, from H5
  have r42_1 : 0 ≤ p - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := p) hH1)
  have s1 : ∃ m : ℤ, (m : ℚ) = (a : ℚ) ^ (p - 1) ∧ m ≡ (1 : ℤ) [ZMOD p] := by exact (Parley.Tests.Elaborator.ACongruentPowerInTwoForms.APowerCongruentToOne.a_power_congruent_to_one (p := p) hH1 (a := a) hH5)
  -- 2. algebra, from H3
  have s2 : p - 1 = 2 * h := by linear_combination hH3
  -- 3. substitute p − 1 = 2·h (line 2) into line 1
  exact parley_witness_at (Eq.subst (motive := (fun t : ℤ => ∃ m : ℤ, (m : ℚ) = (a : ℚ) ^ t ∧ m ≡ (1 : ℤ) [ZMOD p])) s2 s1) _ (by simp only [parley_zpow_toNat (n := 2 * h) (h := mul_nonneg (by norm_num) (le_of_lt hH2))]; norm_cast)

end Parley.Tests.Elaborator.ACongruentPowerInTwoForms.ThePowerPutAtAnotherExponent
