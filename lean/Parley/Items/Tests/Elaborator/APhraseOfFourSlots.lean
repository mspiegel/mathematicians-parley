module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.Notation
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq

/-! Written from tests/elaborator/a-phrase-of-four-slots.proof by parley build lean. -/

public section

namespace Parley.Items.Tests.Elaborator.APhraseOfFourSlots

theorem def_shared_divisor_of_three (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) :
    (((∃ m : ℤ, (m : ℂ) = d) ∧ (∃ m : ℤ, (m : ℂ) = d ∧ (∃ m₀ : ℤ, (m₀ : ℂ) = a ∧ m ∣ m₀))) ∧ (∃ m : ℤ, (m : ℂ) = d ∧ (∃ m₀ : ℤ, (m₀ : ℂ) = b ∧ m ∣ m₀))) ∧ (∃ m : ℤ, (m : ℂ) = d ∧ (∃ m₀ : ℤ, (m₀ : ℂ) = c ∧ m ∣ m₀)) ↔ (((∃ m : ℤ, (m : ℂ) = d) ∧ (∃ m : ℤ, (m : ℂ) = d ∧ (∃ m₀ : ℤ, (m₀ : ℂ) = a ∧ m ∣ m₀))) ∧ (∃ m : ℤ, (m : ℂ) = d ∧ (∃ m₀ : ℤ, (m₀ : ℂ) = b ∧ m ∣ m₀))) ∧ (∃ m : ℤ, (m : ℂ) = d ∧ (∃ m₀ : ℤ, (m₀ : ℂ) = c ∧ m ∣ m₀)) :=
  Iff.rfl

end Parley.Items.Tests.Elaborator.APhraseOfFourSlots
