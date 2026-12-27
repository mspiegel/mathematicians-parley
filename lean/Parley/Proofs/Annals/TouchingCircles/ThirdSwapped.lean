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
public import Parley.Items.Stdlib.Divisibility
public import Parley.Proofs.Annals.TouchingCircles.DividesSwappedBack
public import Parley.Proofs.Annals.TouchingCircles.SideNotZero
public import Parley.Proofs.Annals.TouchingCircles.SumAfterSwap

/-! Written from proofs/annals/touching-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.TouchingCircles.ThirdSwapped

theorem third_swapped (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : ((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2) ∧ a + b + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d))) :
    (((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ 2 * (a + b + d) - c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (a ^ 2 + b ^ 2 + (2 * (a + b + d) - c) ^ 2 + d ^ 2) = (a + b + (2 * (a + b + d) - c) + d) ^ 2) ∧ a + b + (2 * (a + b + d) - c) + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ 2 * (a + b + d) - c) ∧ p ∣ d))) := by
  -- 1. D1, from H5
  have s1a : (8 : ℤ) ∣ a - 5 := hH5.1.1.1.1.1.1
  have s1b : (8 : ℤ) ∣ b - 5 := hH5.1.1.1.1.1.2
  have s1c : (4 : ℤ) ∣ c := hH5.1.1.1.1.2
  have s1d : (4 : ℤ) ∣ d := hH5.1.1.1.2
  have s1e : 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2 := hH5.1.1.2
  have s1f : a + b + c + d > 0 := hH5.1.2
  have s1g : ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d)) := hH5.2
  -- 2. obtain r: def:divides, from 1
  obtain ⟨r, s2⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (8 : ℤ)) (n := a - 5))).mp s1a
  -- 3. obtain s: def:divides, from 1
  obtain ⟨s, s3⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (8 : ℤ)) (n := b - 5))).mp s1b
  -- 4. obtain u: def:divides, from 1
  obtain ⟨u, s4⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (4 : ℤ)) (n := c))).mp s1c
  -- 5. obtain v: def:divides, from 1
  obtain ⟨v, s5⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (4 : ℤ)) (n := d))).mp s1d
  -- 6. algebra, from 2, 3, 4, 5
  have s6 : 2 * (a + b + d) - c = 4 * (4 * r + 4 * s + 5 + 2 * v - u) := by linear_combination (2) * s2 + (2) * s3 + (-1) * s4 + (2) * s5
  -- 7. def:divides d := 4, from 6
  have s7 : (4 : ℤ) ∣ 2 * (a + b + d) - c := ((Parley.Items.Stdlib.Divisibility.def_divides (d := (4 : ℤ)) (n := 2 * (a + b + d) - c))).mpr ⟨4 * r + 4 * s + 5 + 2 * v - u, s6⟩
  -- 8. algebra, from 1
  have s8 : 2 * (a ^ 2 + b ^ 2 + (2 * (a + b + d) - c) ^ 2 + d ^ 2) = (a + b + (2 * (a + b + d) - c) + d) ^ 2 := by linear_combination s1e
  -- 9. lem:side-not-zero, from 1
  have s9 : a ≠ 0 := by exact (Parley.Proofs.Annals.TouchingCircles.SideNotZero.side_not_zero (x := a) s1a)
  -- 10. algebra, from 1
  have s10 : 2 * (c ^ 2 + a ^ 2 + b ^ 2 + d ^ 2) = (c + a + b + d) ^ 2 := by linear_combination s1e
  -- 11. inequalities, from 1
  have s11 : c + a + b + d > 0 := by linarith only [s1f]
  -- 12. thm:sum-after-swap, from 9, 10, 11
  have s12 : 2 * (a + b + d) - c + a + b + d > 0 := by exact (Parley.Proofs.Annals.TouchingCircles.SumAfterSwap.sum_after_swap (a := c) (b := a) (c := b) (d := d) s10 s11 s9)
  -- 13. inequalities, from 12
  have s13 : a + b + (2 * (a + b + d) - c) + d > 0 := by linarith only [s12]
  -- 14. contradiction
  have s14 : ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ 2 * (a + b + d) - c) ∧ p ∣ d)) := by
    intro hS
    -- 14.1. obtain p from S
    obtain ⟨p, s14_1a, ⟨⟨⟨⟨s14_1b, s14_1c⟩, s14_1d⟩, s14_1e⟩, s14_1f⟩⟩ := hS
    -- 14.2. lem:divides-swapped-back, from 14.1
    have s14_2 : p ∣ c := by exact (Parley.Proofs.Annals.TouchingCircles.DividesSwappedBack.divides_swapped_back (p := p) (x := a) (y := b) (z := d) (w := c) s14_1c s14_1d s14_1f s14_1e)
    -- 14.3. exhibit, from 14.1, 14.2
    have s14_3 : ∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d) := ⟨p, s14_1a, ⟨⟨⟨⟨s14_1b, s14_1c⟩, s14_1d⟩, s14_2⟩, s14_1f⟩⟩
    exact s1g s14_3
  -- 15. D1, from 1, 7, 8, 13, 14
  exact ⟨⟨⟨⟨⟨⟨s1a, s1b⟩, s7⟩, s1d⟩, s8⟩, s13⟩, s14⟩

end Parley.Proofs.Annals.TouchingCircles.ThirdSwapped
