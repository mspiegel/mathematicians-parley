module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity.Basic

/-! Written from proofs/annals/marked-circles.proof by parley build lean. -/

public section

namespace Parley.Items.Proofs.Annals.MarkedCircles

theorem def_marking (b : ℂ) (c : ℂ) (d : ℂ) (n : ℂ) :
    (∃ v : ℤ, (∃ m : ℤ, (m : ℂ) = n ∧ jacobiSym v m.toNat = -1) ∧ (∃ s : ℤ, ∃ t : ℤ, ((∃ m : ℤ, (m : ℂ) = b ∧ (∃ m₀ : ℤ, (m₀ : ℂ) = n ∧ m ≡ v * s ^ 2 [ZMOD m₀])) ∧ (∃ m : ℤ, (m : ℂ) = c ∧ (∃ m₀ : ℤ, (m₀ : ℂ) = n ∧ m ≡ v * t ^ 2 [ZMOD m₀]))) ∧ (∃ m : ℤ, (m : ℂ) = d ∧ (∃ m₀ : ℤ, (m₀ : ℂ) = n ∧ m ≡ v * (s + t) ^ 2 [ZMOD m₀])))) ↔ (∃ v : ℤ, (∃ m : ℤ, (m : ℂ) = n ∧ jacobiSym v m.toNat = -1) ∧ (∃ s : ℤ, ∃ t : ℤ, ((∃ m : ℤ, (m : ℂ) = b ∧ (∃ m₀ : ℤ, (m₀ : ℂ) = n ∧ m ≡ v * s ^ 2 [ZMOD m₀])) ∧ (∃ m : ℤ, (m : ℂ) = c ∧ (∃ m₀ : ℤ, (m₀ : ℂ) = n ∧ m ≡ v * t ^ 2 [ZMOD m₀]))) ∧ (∃ m : ℤ, (m : ℂ) = d ∧ (∃ m₀ : ℤ, (m₀ : ℂ) = n ∧ m ≡ v * (s + t) ^ 2 [ZMOD m₀])))) :=
  Iff.rfl

end Parley.Items.Proofs.Annals.MarkedCircles
