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
public import Parley.Items.Proofs.Annals.TouchingCircles
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Reasoning
public import Parley.Proofs.Annals.QuadraticAvoids.OddPrimeDivisor
public import Parley.Proofs.Annals.QuadraticAvoids.QuadraticAvoids

/-! Written from proofs/annals/circle-packing.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.CirclePacking.OddNeighbour

lemma odd_neighbour (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : ((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2) ∧ a + b + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d))) (q : ℤ) (hH6 : 0 < q) (hH7 : True ∧ ¬ (2 : ℤ) ∣ q) (hH8 : q ∣ c) :
    (∃ k : ℤ, (Int.gcd ((a + c) * (2 * k) ^ 2 - (a + c + b - d) * (2 * k) + b) q : ℤ) = 1) := by
  -- 1. def:touching, from H5
  have s1 : ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d)) := hH5.2
  -- 2. proof
  have s2 : ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ q → ¬ ((p ∣ 2 ^ 2 * (a + c) ∧ p ∣ 2 * -(a + c + b - d)) ∧ p ∣ b) := by
    intro p hK1
    intro hA1
    -- 2.1. lem:odd-prime-divisor N := q, from A1, H7
    have s2_1 : ¬ p ∣ (2 : ℤ) := by exact (Parley.Proofs.Annals.QuadraticAvoids.OddPrimeDivisor.odd_prime_divisor (N := q) hH6 hH7 (p := p) hK1 hA1.1 hA1.2)
    -- 2.2. mun:divides-transitive, from A1, H8
    have s2_2 : p ∣ c := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_transitive (d := p) (e := q) (n := c) hA1.2 hH8)
    -- 2.3. contradiction
    intro hS
    -- 2.3.1. thm:prime-divides-product, from A1, S
    have s2_3_1 : p ∣ (2 ^ 2 : ℤ) ∨ p ∣ a + c := by exact ((Parley.Items.Stdlib.Divisibility.thm_prime_divides_product (p := p) hK1 hA1.1 (m := (2 ^ 2 : ℤ)) (n := a + c))).mp hS.1.1
    -- 2.3.2. contradiction
    have s2_3_2 : ¬ p ∣ (2 ^ 2 : ℤ) := by
      intro hS1
      -- 2.3.2.1. thm:prime-divides-power, from A1, S1
      have s2_3_2_1 : p ∣ (2 : ℤ) := by exact ((Parley.Items.Stdlib.Divisibility.thm_prime_divides_power (p := p) hK1 hA1.1 (a := (2 : ℤ)) (n := (2 : ℤ)) (by norm_num))).mp (by simpa only [Int.reduceToNat] using hS1)
      exact s2_1 s2_3_2_1
    -- 2.3.3. mun:disjunctive-syllogism-left, from 2.3.1, 2.3.2
    have s2_3_3 : p ∣ a + c := by exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism_left (P := p ∣ (2 ^ 2 : ℤ)) (Q := p ∣ a + c) s2_3_1 s2_3_2)
    -- 2.3.4. mun:divides-difference, from 2.2, 2.3.3
    have s2_3_4 : p ∣ a + c - c := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_difference (d := p) (a := a + c) (b := c) s2_3_3 s2_2)
    -- 2.3.5. substitute
    have s2_3_5 : p ∣ a := by
      have c1 : a + c - c = a := by ring1
      have row1 : p ∣ a := Eq.subst (motive := (fun t : ℤ => p ∣ t)) c1 s2_3_4
      exact row1
    -- 2.3.6. thm:prime-divides-product, from A1, S
    have s2_3_6 : p ∣ (2 : ℤ) ∨ p ∣ -(a + c + b - d) := by exact ((Parley.Items.Stdlib.Divisibility.thm_prime_divides_product (p := p) hK1 hA1.1 (m := (2 : ℤ)) (n := -(a + c + b - d)))).mp hS.1.2
    -- 2.3.7. mun:disjunctive-syllogism-left, from 2.1, 2.3.6
    have s2_3_7 : p ∣ -(a + c + b - d) := by exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism_left (P := p ∣ (2 : ℤ)) (Q := p ∣ -(a + c + b - d)) s2_3_6 s2_1)
    -- 2.3.8. mun:divides-sum, from S, 2.3.3
    have s2_3_8 : p ∣ a + c + b := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_sum (d := p) (a := a + c) (b := b) s2_3_3 hS.2)
    -- 2.3.9. mun:divides-sum, from 2.3.7, 2.3.8
    have s2_3_9 : p ∣ a + c + b + -(a + c + b - d) := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_sum (d := p) (a := a + c + b) (b := -(a + c + b - d)) s2_3_8 s2_3_7)
    -- 2.3.10. substitute
    have s2_3_10 : p ∣ d := by
      have c1 : a + c + b + -(a + c + b - d) = d := by ring1
      have row1 : p ∣ d := Eq.subst (motive := (fun t : ℤ => p ∣ t)) c1 s2_3_9
      exact row1
    -- 2.3.11. exhibit, from A1, S, 2.2, 2.3.5, 2.3.10
    have s2_3_11 : ∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d) := ⟨p, hK1, ⟨⟨⟨⟨hA1.1, s2_3_5⟩, hS.2⟩, s2_2⟩, s2_3_10⟩⟩
    exact s1 s2_3_11
  -- 3. obtain k: thm:quadratic-avoids N := q, A := 2²·(a + c), B := 2·(−(a + c + b − d)), C := b, from H7, 2
  obtain ⟨k, s3⟩ := (Parley.Proofs.Annals.QuadraticAvoids.QuadraticAvoids.quadratic_avoids (N := q) hH6 hH7 (A := 2 ^ 2 * (a + c)) (B := 2 * -(a + c + b - d)) (C := b) s2)
  -- 4. substitute
  have s4 : (Int.gcd ((a + c) * (2 * k) ^ 2 - (a + c + b - d) * (2 * k) + b) q : ℤ) = 1 := by
    have c1 : 2 ^ 2 * (a + c) * k ^ 2 + 2 * -(a + c + b - d) * k = (a + c) * (2 * k) ^ 2 - (a + c + b - d) * (2 * k) := by ring1
    have row1 : (Int.gcd ((a + c) * (2 * k) ^ 2 - (a + c + b - d) * (2 * k) + b) q : ℤ) = 1 := Eq.subst (motive := (fun t : ℤ => (Int.gcd (t + b) q : ℤ) = 1)) c1 s3
    exact row1
  -- 5. exhibit, from 4
  exact ⟨k, s4⟩

end Parley.Proofs.Annals.CirclePacking.OddNeighbour
