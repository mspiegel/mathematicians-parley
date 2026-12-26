module

public import Mathlib.Algebra.Group.DivInvMonoid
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
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from tests/elaborator/a-congruent-power-in-two-forms.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ACongruentPowerInTwoForms.APowerCongruentToOne

theorem a_power_congruent_to_one (p : ℤ) (hH1 : 0 < p) (a : ℤ) (hH3 : ∀ n : ℤ, 0 ≤ n → a ^ n.toNat ≡ (1 : ℤ) [ZMOD p]) :
    (∃ m : ℤ, (m : ℚ) = (a : ℚ) ^ (p - 1) ∧ m ≡ (1 : ℤ) [ZMOD p]) := by
  -- 1. instantiate n := p − 1 in H3
  have r11_1 : 0 ≤ p - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := p) hH1)
  have whole1 : ((a : ℚ) : ℚ) ^ (p - 1).toNat = (a : ℚ) ^ (p - 1) := by rw [← zpow_natCast, Int.toNat_of_nonneg r11_1]
  refine ⟨(a ^ (p - 1).toNat), by (push_cast; simp only [whole1]), ?_⟩
  (exact (hH3 (p - 1) r11_1))

end Parley.Tests.Elaborator.ACongruentPowerInTwoForms.APowerCongruentToOne
