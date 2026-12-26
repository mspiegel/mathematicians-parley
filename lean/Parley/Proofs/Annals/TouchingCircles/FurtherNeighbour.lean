module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Defs.PartialOrder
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
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Annals.TouchingCircles.DividesNeighbour
public import Parley.Proofs.Annals.TouchingCircles.FurtherRemainders
public import Parley.Proofs.Annals.TouchingCircles.PairTimesSumPositive
public import Parley.Proofs.Annals.TouchingCircles.SideAndEndSum

/-! Written from proofs/annals/touching-circles.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.TouchingCircles.FurtherNeighbour

theorem further_neighbour (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : ((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2) ∧ a + b + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d))) (k : ℤ) (n : ℤ) (hH8 : n = (a + c) * (2 * k) ^ 2 - (a + c + b - d) * (2 * k) + b) (y : ℤ) (hH10 : y = (a + c) * (2 * k - 1) ^ 2 - (a + c + b - d) * (2 * k - 1) + b) :
    (((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ n - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ y) ∧ 2 * (a ^ 2 + n ^ 2 + c ^ 2 + y ^ 2) = (a + n + c + y) ^ 2) ∧ a + n + c + y > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ n) ∧ p ∣ c) ∧ p ∣ y))) := by
  -- 1. D1, from H5
  have s1a : (8 : ℤ) ∣ a - 5 := hH5.1.1.1.1.1.1
  have s1b : (8 : ℤ) ∣ b - 5 := hH5.1.1.1.1.1.2
  have s1c : (4 : ℤ) ∣ c := hH5.1.1.1.1.2
  have s1d : (4 : ℤ) ∣ d := hH5.1.1.1.2
  have s1e : 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2 := hH5.1.1.2
  have s1f : ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d)) := hH5.2
  -- 2. lem:further-remainders, from H8, H10, 1
  have s2 : (8 : ℤ) ∣ n - 5 ∧ (4 : ℤ) ∣ y := ⟨by exact ((Parley.Proofs.Annals.TouchingCircles.FurtherRemainders.further_remainders (a := a) (b := b) (c := c) (d := d) s1a s1b s1c s1d (k := k) (n := n) hH8 (y := y) hH10)).1, by exact ((Parley.Proofs.Annals.TouchingCircles.FurtherRemainders.further_remainders (a := a) (b := b) (c := c) (d := d) s1a s1b s1c s1d (k := k) (n := n) hH8 (y := y) hH10)).2⟩
  -- 3. algebra, from H8, H10
  have s3 : n - y = 2 * (a + c) * (2 * k - 1) - (b - d) := by linear_combination hH8 + (-1) * hH10
  -- 4. algebra, from H8, H10
  have s4 : n + y = 2 * (a + c) * (2 * k - 1) ^ 2 - 2 * (b - d) * (2 * k - 1) + (b + d) := by linear_combination hH8 + hH10
  -- 5. calculation
  have s5 : (a - c) ^ 2 + (n - y) ^ 2 = 2 * (a + c) * (n + y) := by
    calc (a - c) ^ 2 + (n - y) ^ 2 = (a - c) ^ 2 + (2 * (a + c) * (2 * k - 1) - (b - d)) ^ 2 := congrArg (fun t : ℤ => (a - c) ^ 2 + t ^ 2) s3
      _ = 2 * (a + c) * (2 * (a + c) * (2 * k - 1) ^ 2 - 2 * (b - d) * (2 * k - 1) + (b + d)) := by linear_combination s1e
      _ = 2 * (a + c) * (n + y) := congrArg (fun t : ℤ => 2 * (a + c) * t) s4.symm
  -- 6. algebra, from 5
  have s6 : 2 * (a ^ 2 + n ^ 2 + c ^ 2 + y ^ 2) = (a + n + c + y) ^ 2 := by linear_combination s5
  -- 7. thm:side-and-end-sum, from H5
  have s7 : a + c > 0 := by exact (Parley.Proofs.Annals.TouchingCircles.SideAndEndSum.side_and_end_sum (a := a) (b := b) (c := c) (d := d) hH5)
  -- 8. algebra, from 5
  have s8 : 2 * (a ^ 2 + c ^ 2 + n ^ 2 + y ^ 2) = (a + c + n + y) ^ 2 := by linear_combination s5
  -- 9. lem:pair-times-sum-positive, from 8
  have r610_1 : a + c ≠ 0 := ne_of_gt (by linarith only [s7])
  have s9 : (a + c) * (a + c + n + y) > 0 := by exact (Parley.Proofs.Annals.TouchingCircles.PairTimesSumPositive.pair_times_sum_positive (a := a) (b := c) (c := n) (d := y) s8 r610_1)
  -- 10. mun:factor-positive, from 9
  have r614_1 : a + c ≥ 0 := by linarith only [s7]
  have s10 : a + c + n + y > 0 := by exact (Parley.Items.Stdlib.Numbers.mun_factor_positive (a := a + c) (b := a + c + n + y) r614_1 s9)
  -- 11. inequalities, from 10
  have s11 : a + n + c + y > 0 := by linarith only [s10]
  -- 12. algebra, from H8, 3
  have s12 : b = (a + c) * (2 * k) ^ 2 - (a + c + n - y) * (2 * k) + n := by linear_combination (-1) * hH8 + (2 * k) * s3
  -- 13. algebra, from H8, 3
  have s13 : d = (a + c) * (2 * k - 1) ^ 2 - (a + c + n - y) * (2 * k - 1) + n := by linear_combination (-1) * hH8 + (2 * k - 1) * s3
  -- 14. contradiction
  have s14 : ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ n) ∧ p ∣ c) ∧ p ∣ y)) := by
    intro hS
    -- 14.1. obtain p from S
    obtain ⟨p, s14_1a, ⟨⟨⟨⟨s14_1b, s14_1c⟩, s14_1d⟩, s14_1e⟩, s14_1f⟩⟩ := hS
    -- 14.2. lem:divides-neighbour, from 14.1
    have s14_2 : p ∣ (a + c) * (2 * k) ^ 2 - (a + c + n - y) * (2 * k) + n := by exact (Parley.Proofs.Annals.TouchingCircles.DividesNeighbour.divides_neighbour (p := p) (a := a) (b := n) (c := c) (d := y) s14_1c s14_1d s14_1e s14_1f (i := 2 * k))
    -- 14.3. substitute
    have s14_3 : p ∣ b := by
      have c1 : (a + c) * (2 * k) ^ 2 - (a + c + n - y) * (2 * k) + n = b := congrArg (fun t : ℤ => t) s12.symm
      have row1 : p ∣ b := Eq.subst (motive := (fun t : ℤ => p ∣ t)) c1 s14_2
      exact row1
    -- 14.4. lem:divides-neighbour, from 14.1
    have s14_4 : p ∣ (a + c) * (2 * k - 1) ^ 2 - (a + c + n - y) * (2 * k - 1) + n := by exact (Parley.Proofs.Annals.TouchingCircles.DividesNeighbour.divides_neighbour (p := p) (a := a) (b := n) (c := c) (d := y) s14_1c s14_1d s14_1e s14_1f (i := 2 * k - 1))
    -- 14.5. substitute
    have s14_5 : p ∣ d := by
      have c1 : (a + c) * (2 * k - 1) ^ 2 - (a + c + n - y) * (2 * k - 1) + n = d := congrArg (fun t : ℤ => t) s13.symm
      have row1 : p ∣ d := Eq.subst (motive := (fun t : ℤ => p ∣ t)) c1 s14_4
      exact row1
    -- 14.6. exhibit, from 14.1, 14.3, 14.5
    have s14_6 : ∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d) := ⟨p, s14_1a, ⟨⟨⟨⟨s14_1b, s14_1c⟩, s14_3⟩, s14_1e⟩, s14_5⟩⟩
    exact s1f s14_6
  -- 15. D1, from 1, 2, 6, 11, 14
  exact ⟨⟨⟨⟨⟨⟨s1a, s2.1⟩, s1c⟩, s2.2⟩, s6⟩, s11⟩, s14⟩

end Parley.Proofs.Annals.TouchingCircles.FurtherNeighbour
