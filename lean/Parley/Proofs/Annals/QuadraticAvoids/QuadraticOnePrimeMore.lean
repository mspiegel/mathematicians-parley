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
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Reasoning
public import Parley.Proofs.Annals.QuadraticAvoids.CoprimeOnePrimeMore
public import Parley.Proofs.Annals.QuadraticAvoids.PrimeDividesThreeValues
public import Parley.Proofs.Annals.QuadraticAvoids.QuadraticShifted

/-! Written from proofs/annals/quadratic-avoids.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.QuadraticAvoids.QuadraticOnePrimeMore

lemma quadratic_one_prime_more (p : ℤ) (hH1 : 0 < p) (hH2 : Nat.Prime p.toNat) (hH3 : ¬ p ∣ (2 : ℤ)) (A : ℤ) (B : ℤ) (C : ℤ) (hH7 : ¬ ((p ∣ A ∧ p ∣ B) ∧ p ∣ C)) (M : ℤ) (hH8 : 0 < M) (y : ℤ) (hH10 : (Int.gcd (A * y ^ 2 + B * y + C) M : ℤ) = 1) :
    (∃ x : ℤ, (Int.gcd (A * x ^ 2 + B * x + C) (p * M) : ℤ) = 1) := by
  -- 1. axi:excluded-middle P := p divides A·y² + B·y + C
  have s1 : p ∣ A * y ^ 2 + B * y + C ∨ ¬ p ∣ A * y ^ 2 + B * y + C := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := p ∣ A * y ^ 2 + B * y + C))
  -- 2. cases, from 1
  rcases s1 with hC1 | hC4
  · skip
    -- 2.1. contradiction
    have s2_1 : ¬ p ∣ M := by
      intro hS
      -- 2.1.1. thm:divides-gcd, from C1, S
      have s2_1_1 : p ∣ (Int.gcd (A * y ^ 2 + B * y + C) M : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.thm_divides_gcd (d := p) (a := A * y ^ 2 + B * y + C) (b := M) hC1 hS)
      -- 2.1.2. substitute gcd(A·y² + B·y + C, M) = 1 (H10) into line 2.1.1
      have s2_1_2 : p ∣ (1 : ℤ) := by (have hyp := Eq.subst (motive := (fun t : ℤ => p ∣ t)) hH10 s2_1_1; push_cast at hyp ⊢; exact_mod_cast hyp)
      -- 2.1.3. mun:divides-one, from 2.1.2
      have s2_1_3 : p = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_one (d := p) hH1 s2_1_2)
      -- 2.1.4. def:prime, from H2
      have s2_1_4 : p > 1 := by exact (((Parley.Items.Stdlib.Divisibility.def_prime (p := p) hH1)).mp hH2).1
      -- 2.1.5. inequalities
      have s2_1_5 : p ≠ 1 := ne_of_gt (by linarith only [s2_1_4])
      exact s2_1_5 s2_1_3
    -- 2.2. axi:excluded-middle P := p divides A·(y + M)² + B·(y + M) + C
    have s2_2 : p ∣ A * (y + M) ^ 2 + B * (y + M) + C ∨ ¬ p ∣ A * (y + M) ^ 2 + B * (y + M) + C := by exact (Parley.Items.Stdlib.Reasoning.axi_excluded_middle (P := p ∣ A * (y + M) ^ 2 + B * (y + M) + C))
    -- 2.3. cases, from 2.2
    rcases s2_2 with hC2 | hC3
    · skip
      -- 2.3.1. contradiction
      have s2_3_1 : ¬ p ∣ A * (y - M) ^ 2 + B * (y - M) + C := by
        intro hS1
        -- 2.3.1.1. lem:prime-divides-three-values, from C1, C2, H2, H3, S1, 2.1
        have s2_3_1_1 : (p ∣ A ∧ p ∣ B) ∧ p ∣ C := ⟨⟨by exact ((Parley.Proofs.Annals.QuadraticAvoids.PrimeDividesThreeValues.prime_divides_three_values (p := p) hH1 hH2 hH3 (M := M) hH8 s2_1 (A := A) (B := B) (C := C) (y := y) hC1 hC2 hS1)).1.1, by exact ((Parley.Proofs.Annals.QuadraticAvoids.PrimeDividesThreeValues.prime_divides_three_values (p := p) hH1 hH2 hH3 (M := M) hH8 s2_1 (A := A) (B := B) (C := C) (y := y) hC1 hC2 hS1)).1.2⟩, by exact ((Parley.Proofs.Annals.QuadraticAvoids.PrimeDividesThreeValues.prime_divides_three_values (p := p) hH1 hH2 hH3 (M := M) hH8 s2_1 (A := A) (B := B) (C := C) (y := y) hC1 hC2 hS1)).2⟩
        exact hH7 s2_3_1_1
      -- 2.3.2. lem:quadratic-shifted, from H10
      have s2_3_2 : (Int.gcd (A * (y + -1 * M) ^ 2 + B * (y + -1 * M) + C) M : ℤ) = 1 := by exact (Parley.Proofs.Annals.QuadraticAvoids.QuadraticShifted.quadratic_shifted (M := M) hH8 (A := A) (B := B) (C := C) (y := y) hH10 (k := (-1 : ℤ)))
      -- 2.3.3. substitute
      have s2_3_3 : (Int.gcd (A * (y - M) ^ 2 + B * (y - M) + C) M : ℤ) = 1 := by
        have c1 : y + -1 * M = y - M := by ring1
        have row1 : (Int.gcd (A * (y - M) ^ 2 + B * (y - M) + C) M : ℤ) = 1 := Eq.subst (motive := (fun t : ℤ => (Int.gcd (A * t ^ 2 + B * t + C) M : ℤ) = 1)) c1 s2_3_2
        exact row1
      -- 2.3.4. lem:coprime-one-prime-more, from H2, 2.3.1, 2.3.3
      have s2_3_4 : (Int.gcd (A * (y - M) ^ 2 + B * (y - M) + C) (p * M) : ℤ) = 1 := by exact (Parley.Proofs.Annals.QuadraticAvoids.CoprimeOnePrimeMore.coprime_one_prime_more (p := p) hH1 hH2 (M := M) hH8 (a := A * (y - M) ^ 2 + B * (y - M) + C) s2_3_1 s2_3_3)
      -- 2.3.5. exhibit, from 2.3.4
      exact ⟨y - M, s2_3_4⟩
    · skip
      -- 2.3.6. lem:quadratic-shifted k := 1, from H10
      have s2_3_6 : (Int.gcd (A * (y + M) ^ 2 + B * (y + M) + C) M : ℤ) = 1 := by simpa only [one_mul] using (Parley.Proofs.Annals.QuadraticAvoids.QuadraticShifted.quadratic_shifted (M := M) hH8 (A := A) (B := B) (C := C) (y := y) hH10 (k := (1 : ℤ)))
      -- 2.3.7. lem:coprime-one-prime-more, from C3, H2, 2.3.6
      have s2_3_7 : (Int.gcd (A * (y + M) ^ 2 + B * (y + M) + C) (p * M) : ℤ) = 1 := by exact (Parley.Proofs.Annals.QuadraticAvoids.CoprimeOnePrimeMore.coprime_one_prime_more (p := p) hH1 hH2 (M := M) hH8 (a := A * (y + M) ^ 2 + B * (y + M) + C) hC3 s2_3_6)
      -- 2.3.8. exhibit, from 2.3.7
      exact ⟨y + M, s2_3_7⟩
  · skip
    -- 2.4. lem:coprime-one-prime-more, from C4, H2, H10
    have s2_4 : (Int.gcd (A * y ^ 2 + B * y + C) (p * M) : ℤ) = 1 := by exact (Parley.Proofs.Annals.QuadraticAvoids.CoprimeOnePrimeMore.coprime_one_prime_more (p := p) hH1 hH2 (M := M) hH8 (a := A * y ^ 2 + B * y + C) hC4 hH10)
    -- 2.5. exhibit, from 2.4
    exact ⟨y, s2_4⟩

end Parley.Proofs.Annals.QuadraticAvoids.QuadraticOnePrimeMore
