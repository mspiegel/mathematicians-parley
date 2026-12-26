module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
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
public import Parley.Proofs.Annals.CirclePacking.DividesSize
public import Parley.Proofs.Annals.MarkedCircles.SizeOdd
public import Parley.Proofs.Annals.QuadraticAvoids.QuadraticAvoids
public import Parley.Proofs.Wiedijk.QuadraticReciprocity.OddNaturalForm

/-! Written from proofs/annals/circle-packing.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.CirclePacking.CommonNeighbour

lemma common_neighbour (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (hH5 : ((((((8 : ℤ) ∣ a - 5 ∧ (8 : ℤ) ∣ b - 5) ∧ (4 : ℤ) ∣ c) ∧ (4 : ℤ) ∣ d) ∧ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = (a + b + c + d) ^ 2) ∧ a + b + c + d > 0) ∧ ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d))) (n : ℤ) (hH6 : 0 < n) (hH7 : a = n ∨ a = -n) (m : ℤ) (hH8 : 0 < m) (hH9 : b = m ∨ b = -m) :
    (∃ x : ℤ, (Int.gcd ((a + b) * x ^ 2 + -(a + b + c - d) * x + c) (n * m) : ℤ) = 1) := by
  -- 1. def:touching, from H5
  have s1 : (8 : ℤ) ∣ a - 5 := hH5.1.1.1.1.1.1
  -- 2. def:touching, from H5
  have s2 : (8 : ℤ) ∣ b - 5 := hH5.1.1.1.1.1.2
  -- 3. lem:size-odd, from H7, 1
  have s3 : True ∧ ¬ (2 : ℤ) ∣ n := by exact (Parley.Proofs.Annals.MarkedCircles.SizeOdd.size_odd (a := a) s1 (n := n) hH6 hH7)
  -- 4. lem:size-odd a := b, n := m, from H9, 2
  have s4 : True ∧ ¬ (2 : ℤ) ∣ m := by exact (Parley.Proofs.Annals.MarkedCircles.SizeOdd.size_odd (a := b) s2 (n := m) hH8 hH9)
  -- 5. obtain h: lem:odd-natural-form, from 3
  obtain ⟨h, s5a, s5b⟩ := (Parley.Proofs.Wiedijk.QuadraticReciprocity.OddNaturalForm.odd_natural_form (n := n) hH6 s3)
  -- 6. obtain k: lem:odd-natural-form n := m, from 4
  obtain ⟨k, s6a, s6b⟩ := (Parley.Proofs.Wiedijk.QuadraticReciprocity.OddNaturalForm.odd_natural_form (n := m) hH8 s4)
  -- 7. calculation
  have s7 : n * m = 2 * (2 * h * k + h + k) + 1 := by
    calc n * m = (2 * h + 1) * m := congrArg (fun t : ℤ => t * m) s5b
      _ = (2 * h + 1) * (2 * k + 1) := congrArg (fun t : ℤ => (2 * h + 1) * t) s6b
      _ = 2 * (2 * h * k + h + k) + 1 := by ring1
  -- 8. mun:odd-form, from 7
  have s8 : True ∧ ¬ (2 : ℤ) ∣ n * m := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := n * m))).mpr ⟨2 * h * k + h + k, s7⟩
  -- 9. def:touching, from H5
  have s9 : ¬ (∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d)) := hH5.2
  -- 10. proof
  have s10 : ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ n * m → ¬ ((p ∣ a + b ∧ p ∣ -(a + b + c - d)) ∧ p ∣ c) := by
    intro p hK1
    intro hA1
    -- 10.1. contradiction
    intro hS
    -- 10.1.1. thm:prime-divides-product, from A1
    have s10_1_1 : p ∣ n ∨ p ∣ m := by exact ((Parley.Items.Stdlib.Divisibility.thm_prime_divides_product (p := p) hK1 hA1.1 (m := n) (n := m))).mp hA1.2
    -- 10.1.2. cases, from 10.1.1
    have s10_1_2 : p ∣ a ∧ p ∣ b := by
      rcases s10_1_1 with hC1 | hC2
      · skip
        -- 10.1.2.1. lem:divides-size, from C1, H7
        have s10_1_2_1 : p ∣ a := by exact (Parley.Proofs.Annals.CirclePacking.DividesSize.divides_size (a := a) (n := n) hH6 hH7 (p := p) hC1)
        -- 10.1.2.2. mun:divides-difference, from S, 10.1.2.1
        have s10_1_2_2 : p ∣ a + b - a := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_difference (d := p) (a := a + b) (b := a) hS.1.1 s10_1_2_1)
        -- 10.1.2.3. substitute
        have s10_1_2_3 : p ∣ b := by
          have c1 : a + b - a = b := by ring1
          have row1 : p ∣ b := Eq.subst (motive := (fun t : ℤ => p ∣ t)) c1 s10_1_2_2
          exact row1
        -- 10.1.2.4. join 10.1.2.1, 10.1.2.3
        exact ⟨s10_1_2_1, s10_1_2_3⟩
      · skip
        -- 10.1.2.5. lem:divides-size a := b, n := m, from C2, H9
        have s10_1_2_5 : p ∣ b := by exact (Parley.Proofs.Annals.CirclePacking.DividesSize.divides_size (a := b) (n := m) hH8 hH9 (p := p) hC2)
        -- 10.1.2.6. mun:divides-difference, from S, 10.1.2.5
        have s10_1_2_6 : p ∣ a + b - b := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_difference (d := p) (a := a + b) (b := b) hS.1.1 s10_1_2_5)
        -- 10.1.2.7. substitute
        have s10_1_2_7 : p ∣ a := by
          have c1 : a + b - b = a := by ring1
          have row1 : p ∣ a := Eq.subst (motive := (fun t : ℤ => p ∣ t)) c1 s10_1_2_6
          exact row1
        -- 10.1.2.8. join 10.1.2.5, 10.1.2.7
        exact ⟨s10_1_2_7, s10_1_2_5⟩
    -- 10.1.3. mun:divides-sum, from S
    have s10_1_3 : p ∣ a + b + c := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_sum (d := p) (a := a + b) (b := c) hS.1.1 hS.2)
    -- 10.1.4. mun:divides-sum, from S, 10.1.3
    have s10_1_4 : p ∣ a + b + c + -(a + b + c - d) := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_sum (d := p) (a := a + b + c) (b := -(a + b + c - d)) s10_1_3 hS.1.2)
    -- 10.1.5. substitute
    have s10_1_5 : p ∣ d := by
      have c1 : a + b + c + -(a + b + c - d) = d := by ring1
      have row1 : p ∣ d := Eq.subst (motive := (fun t : ℤ => p ∣ t)) c1 s10_1_4
      exact row1
    -- 10.1.6. exhibit, from A1, S, 10.1.2, 10.1.5
    have s10_1_6 : ∃ p : ℤ, 0 < p ∧ ((((Nat.Prime p.toNat ∧ p ∣ a) ∧ p ∣ b) ∧ p ∣ c) ∧ p ∣ d) := ⟨p, hK1, ⟨⟨⟨⟨hA1.1, s10_1_2.1⟩, s10_1_2.2⟩, hS.2⟩, s10_1_5⟩⟩
    exact s9 s10_1_6
  -- 11. thm:quadratic-avoids N := n·m, A := a + b, B := −(a + b + c − d), C := c, from 8, 10
  exact (Parley.Proofs.Annals.QuadraticAvoids.QuadraticAvoids.quadratic_avoids (N := n * m) (mul_pos (hH6) (hH8)) s8 (A := a + b) (B := -(a + b + c - d)) (C := c) s10)

end Parley.Proofs.Annals.CirclePacking.CommonNeighbour
