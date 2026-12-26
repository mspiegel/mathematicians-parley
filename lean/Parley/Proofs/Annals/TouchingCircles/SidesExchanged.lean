module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Proofs.Annals.TouchingCircles

/-! Written from proofs/annals/touching-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.TouchingCircles.SidesExchanged

theorem sides_exchanged (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : ((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2) ∧ a + b + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d))) :
    (((((((8 : ℤ) ∣ b - 5 ∧ (8 : ℤ) ∣ a - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (b ^ 2 + a ^ 2 + c ^ 2 + d ^ 2) = (b + a + c + d) ^ 2) ∧ b + a + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ b) ∧ p ∣ a) ∧ p ∣ c) ∧ p ∣ d))) := by
  -- 1. D1, from H5
  have s1a : (8 : ℤ) ∣ a - 5 := hH5.1.1.1.1.1.1
  have s1b : (8 : ℤ) ∣ b - 5 := hH5.1.1.1.1.1.2
  have s1c : (4 : ℤ) ∣ c := hH5.1.1.1.1.2
  have s1d : (4 : ℤ) ∣ d := hH5.1.1.1.2
  have s1e : 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2 := hH5.1.1.2
  have s1f : a + b + c + d > 0 := hH5.1.2
  have s1g : ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d)) := hH5.2
  -- 2. algebra, from 1
  have s2 : 2 * (b ^ 2 + a ^ 2 + c ^ 2 + d ^ 2) = (b + a + c + d) ^ 2 := by linear_combination s1e
  -- 3. inequalities, from 1
  have s3 : b + a + c + d > 0 := by linarith only [s1f]
  -- 4. contradiction
  have s4 : ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ b) ∧ p ∣ a) ∧ p ∣ c) ∧ p ∣ d)) := by
    intro hS
    -- 4.1. obtain p from S
    obtain ⟨p, s4_1a, ⟨⟨⟨⟨s4_1b, s4_1c⟩, s4_1d⟩, s4_1e⟩, s4_1f⟩⟩ := hS
    -- 4.2. exhibit, from 4.1
    have s4_2 : ∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d) := ⟨p, s4_1a, ⟨⟨⟨⟨s4_1b, s4_1d⟩, s4_1c⟩, s4_1e⟩, s4_1f⟩⟩
    exact s1g s4_2
  -- 5. D1, from 1, 2, 3, 4
  exact ⟨⟨⟨⟨⟨⟨s1b, s1a⟩, s1c⟩, s1d⟩, s2⟩, s3⟩, s4⟩

end Parley.Proofs.Annals.TouchingCircles.SidesExchanged
