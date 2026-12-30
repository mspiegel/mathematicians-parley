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
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Set
public import Parley.Items.Proofs.Annals.TouchingCircles
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Proofs.Annals.TouchingCircles.SideNotZero

/-! Written from proofs/annals/circle-packing.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.CirclePacking.SidesCoprime

lemma sides_coprime (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : ((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2) ∧ a + b + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d))) (hH6 : c = 0) :
    (Int.gcd a b : ℤ) = 1 := by
  -- 1. def:touching, from H5
  have s1 : (8 : ℤ) ∣ a - 5 := hH5.1.1.1.1.1.1
  -- 2. lem:side-not-zero, from 1
  have s2 : a ≠ 0 := by exact (Parley.Proofs.Annals.TouchingCircles.SideNotZero.side_not_zero (x := a) s1)
  -- 3. contradiction
  have s3 : ¬ (a = 0 ∧ b = 0) := by
    intro hS
    -- 3.1. restate S
    have s3_1 : a = 0 := by exact hS.1
    exact s2 s3_1
  have hD1_kind : 0 < (Int.gcd a b : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_natural (a := a) (b := b) s3)
  set! g : ℤ := (Int.gcd a b : ℤ) with hD1
  have hD1_pos := hD1_kind
  -- 4. def:touching, from H5
  have s4 : 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2 := hH5.1.1.2
  -- 5. substitute c = 0 (H6) into line 4
  have s5 : 2 * (a ^ 2 + b ^ 2 + 0 ^ 2 + d ^ 2) = (a + b + 0 + d) ^ 2 := Eq.subst (motive := (fun t : ℤ => 2 * (a ^ 2 + b ^ 2 + t ^ 2 + d ^ 2) = (a + b + t + d) ^ 2)) hH6 s4
  -- 6. algebra, from 5
  have s6 : (a + b - d) ^ 2 = 2 ^ 2 * (a * b) := by linear_combination (norm := ring_nf) s5
  -- 7. def:touching, from H5
  have s7 : ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d)) := hH5.2
  -- 8. contradiction
  have s8 : ¬ 1 < g := by
    intro hS1
    -- 8.1. obtain p: thm:prime-factor, from S1
    obtain ⟨p, s8_1a, ⟨s8_1b, s8_1c⟩⟩ := (Parley.Items.Stdlib.Divisibility.thm_prime_factor (m := g) hD1_pos hS1)
    -- 8.2. mun:divides-transitive, from 8.1
    have r504_1 : g ∣ a := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_integer_2 (a := a) (b := b))
    have s8_2 : p ∣ a := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_transitive (d := p) (e := g) (n := a) s8_1c r504_1)
    -- 8.3. mun:divides-transitive, from 8.1
    have r508_1 : g ∣ b := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_integer_3 (a := a) (b := b))
    have s8_3 : p ∣ b := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_transitive (d := p) (e := g) (n := b) s8_1c r508_1)
    -- 8.4. mun:divides-multiple, from 8.2
    have s8_4 : p ∣ a * (2 ^ 2 * b) := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_multiple (e := p) (a := a) (x := 2 ^ 2 * b) s8_2)
    -- 8.5. substitute
    have s8_5 : p ∣ (a + b - d) ^ 2 := by
      have c1 : a * (2 ^ 2 * b) = (a + b - d) ^ 2 := by linear_combination (-1) * s6
      have row1 : p ∣ (a + b - d) ^ 2 := Eq.subst (motive := (fun t : ℤ => p ∣ t)) c1 s8_4
      exact row1
    -- 8.6. thm:prime-divides-power, from 8.1, 8.5
    have s8_6 : p ∣ a + b - d := by exact ((Parley.Items.Stdlib.Divisibility.thm_prime_divides_power (p := p) s8_1a s8_1b (a := a + b - d) (n := (2 : ℤ)) (by norm_num))).mp (by simpa only [Int.reduceToNat] using s8_5)
    -- 8.7. mun:divides-sum, from 8.2, 8.3
    have s8_7 : p ∣ a + b := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_sum (d := p) (a := a) (b := b) s8_2 s8_3)
    -- 8.8. mun:divides-difference, from 8.6, 8.7
    have s8_8 : p ∣ a + b - (a + b - d) := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_difference (d := p) (a := a + b) (b := a + b - d) s8_7 s8_6)
    -- 8.9. substitute
    have s8_9 : p ∣ d := by
      have c1 : a + b - (a + b - d) = d := by ring1
      have row1 : p ∣ d := Eq.subst (motive := (fun t : ℤ => p ∣ t)) c1 s8_8
      exact row1
    -- 8.10. mun:divides-multiple, from 8.2
    have s8_10 : p ∣ a * 0 := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_multiple (e := p) (a := a) (x := (0 : ℤ)) s8_2)
    -- 8.11. substitute
    have s8_11 : p ∣ c := by
      have c1 : a * 0 = c := by linear_combination (-1) * hH6
      have row1 : p ∣ c := Eq.subst (motive := (fun t : ℤ => p ∣ t)) c1 s8_10
      exact row1
    -- 8.12. exhibit, from 8.1, 8.2, 8.3, 8.9, 8.11
    have s8_12 : ∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d) := ⟨p, s8_1a, ⟨⟨⟨⟨s8_1b, s8_2⟩, s8_3⟩, s8_11⟩, s8_9⟩⟩
    exact s7 s8_12
  -- 9. mun:le-cases
  have r545_1 : 1 ≤ g := by linarith only [hD1_pos, hD1]
  have s9 : 1 < g ∨ 1 = g := by exact ((Parley.Items.Stdlib.Numbers.mun_le_cases (x := (1 : ℤ)) (y := g))).mp r545_1
  -- 10. mun:disjunctive-syllogism-left, from 8, 9
  have s10 : 1 = g := by exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism_left (P := 1 < g) (Q := 1 = g) s9 s8)
  -- 11. transitivity, from D1, 10
  exact Eq.trans hD1.symm s10.symm

end Parley.Proofs.Annals.CirclePacking.SidesCoprime
