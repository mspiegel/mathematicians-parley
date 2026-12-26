module

public import PowerTactics
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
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

namespace Parley.Tests.Elaborator.ACongruentPowerInTwoForms.ThePowerCitedAsANaturalOne

theorem the_power_cited_as_a_natural_one (p : ℤ) (hH1 : 0 < p) (a : ℤ) (hH3 : ∀ n : ℤ, 0 ≤ n → a ^ n.toNat ≡ (1 : ℤ) [ZMOD p]) :
    (∃ n : ℤ, 0 ≤ n ∧ a ^ n.toNat ≡ (1 : ℤ) [ZMOD p]) := by
  -- 1. mun:nat-minus-one n := p
  have s1 : 0 ≤ p - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := p) hH1)
  -- 2. thm:a-power-congruent-to-one, from H3, 1
  have s2 : a ^ (p - 1).toNat ≡ (1 : ℤ) [ZMOD p] := parley_witness_at (Parley.Tests.Elaborator.ACongruentPowerInTwoForms.APowerCongruentToOne.a_power_congruent_to_one (p := p) hH1 (a := a) hH3) _ (by simp only [parley_zpow_toNat (n := p - 1) (h := s1)]; norm_cast)
  -- 3. exhibit, from 1, 2
  exact ⟨p - 1, s1, s2⟩

end Parley.Tests.Elaborator.ACongruentPowerInTwoForms.ThePowerCitedAsANaturalOne
