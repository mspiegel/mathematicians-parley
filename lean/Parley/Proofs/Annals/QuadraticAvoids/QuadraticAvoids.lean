module

public import Functions
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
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
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Annals.QuadraticAvoids.OddPrimeDivisor
public import Parley.Proofs.Annals.QuadraticAvoids.QuadraticOnePrimeMore
public import Parley.Proofs.Wiedijk.PrimeFactorisation.PrimeTakenOut

/-! Written from proofs/annals/quadratic-avoids.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.QuadraticAvoids.QuadraticAvoids

theorem quadratic_avoids (N : ℤ) (hH1 : 0 < N) (hH2 : True ∧ ¬ (2 : ℤ) ∣ N) (A : ℤ) (B : ℤ) (C : ℤ) (hH6 : ∀ p : ℤ, 0 < p → Nat.Prime p.toNat ∧ p ∣ N → ¬ ((p ∣ A ∧ p ∣ B) ∧ p ∣ C)) :
    (∃ x : ℤ, (Int.gcd (A * x ^ 2 + B * x + C) N : ℤ) = 1) := by
  -- 1. mun:gcd-one
  have s1 : (Int.gcd (A * 0 ^ 2 + B * 0 + C) (1 : ℤ) : ℤ) = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_one (a := A * 0 ^ 2 + B * 0 + C))
  -- 2. exhibit, from 1
  have s2 : ∃ x : ℤ, (Int.gcd (A * x ^ 2 + B * x + C) (1 : ℤ) : ℤ) = 1 := ⟨(0 : ℤ), s1⟩
  -- 3. induction on K starting at 1
  have s3 : ∀ K : ℤ, 0 < K → (∀ m : ℤ, m ∈ Finset.Icc 1 K → m ∣ N → (∃ x : ℤ, (Int.gcd (A * x ^ 2 + B * x + C) m : ℤ) = 1)) := by
    intro K h_K
    replace h_K : 1 ≤ K := by omega
    induction K, h_K using LeanBridges.Functions.le_induction with
    | base =>
      intro m hK1
      have hK1_bounds := Finset.mem_Icc.mp hK1
      intro hA1
      -- 3.1. inequalities, from K1
      have s3_1 : m = 1 := by linarith only [(Finset.mem_Icc.mp hK1).1, (Finset.mem_Icc.mp hK1).2]
      -- 3.2. substitute m = 1 (line 3.1) into line 2
      exact Eq.subst (motive := (fun t : ℤ => ∃ x : ℤ, (Int.gcd (A * x ^ 2 + B * x + C) t : ℤ) = 1)) s3_1.symm s2
    | succ K hK2 hIH =>
      intro m hK3
      have hK3_bounds := Finset.mem_Icc.mp hK3
      intro hA2
      -- 3.3. mun:le-cases, from K3
      have s3_3 : 1 < m ∨ 1 = m := by exact ((Parley.Items.Stdlib.Numbers.mun_le_cases (x := (1 : ℤ)) (y := m))).mp (Finset.mem_Icc.mp hK3).1
      -- 3.4. cases, from 3.3
      rcases s3_3 with hC1 | hC2
      · skip
        -- 3.4.1. obtain p: lem:prime-taken-out, from C1, K3
        obtain ⟨p, s3_4_1a, ⟨⟨s3_4_1b, s3_4_1c⟩, s3_4_1d⟩⟩ := (Parley.Proofs.Wiedijk.PrimeFactorisation.PrimeTakenOut.prime_taken_out (K := K) (lt_of_lt_of_le zero_lt_one hK2) (m := m) hK3 hC1)
        -- 3.4.2. obtain r from line 3.4.1
        obtain ⟨r, s3_4_2a, ⟨s3_4_2b, s3_4_2c⟩⟩ := s3_4_1d
        -- 3.4.3. mun:divides-transitive, from A2, 3.4.2
        have s3_4_3 : r ∣ N := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_transitive (d := r) (e := m) (n := N) s3_4_2b hA2)
        -- 3.4.4. instantiate m := r in IH, from 3.4.2, 3.4.3
        have s3_4_4 : ∃ x : ℤ, (Int.gcd (A * x ^ 2 + B * x + C) r : ℤ) = 1 := by exact (hIH r s3_4_2a s3_4_3)
        -- 3.4.5. obtain y from line 3.4.4
        obtain ⟨y, s3_4_5⟩ := s3_4_4
        -- 3.4.6. mun:divides-transitive, from A2, 3.4.1
        have s3_4_6 : p ∣ N := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_transitive (d := p) (e := m) (n := N) s3_4_1c hA2)
        -- 3.4.7. instantiate p := p in H6, from 3.4.1, 3.4.6
        have s3_4_7 : ¬ ((p ∣ A ∧ p ∣ B) ∧ p ∣ C) := by exact (hH6 p s3_4_1a ⟨s3_4_1b, s3_4_6⟩)
        -- 3.4.8. lem:odd-prime-divisor, from H2, 3.4.1, 3.4.6
        have s3_4_8 : ¬ p ∣ (2 : ℤ) := by exact (Parley.Proofs.Annals.QuadraticAvoids.OddPrimeDivisor.odd_prime_divisor (N := N) hH1 hH2 (p := p) s3_4_1a s3_4_1b s3_4_6)
        -- 3.4.9. lem:quadratic-one-prime-more, from 3.4.1, 3.4.5, 3.4.7, 3.4.8
        have s3_4_9 : ∃ x : ℤ, (Int.gcd (A * x ^ 2 + B * x + C) (p * r) : ℤ) = 1 := by exact (Parley.Proofs.Annals.QuadraticAvoids.QuadraticOnePrimeMore.quadratic_one_prime_more (p := p) s3_4_1a s3_4_1b s3_4_8 (A := A) (B := B) (C := C) s3_4_7 (M := r) (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp s3_4_2a).1) (y := y) s3_4_5)
        -- 3.4.10. substitute m = p·r (line 3.4.2) into line 3.4.9
        exact Eq.subst (motive := (fun t : ℤ => ∃ x : ℤ, (Int.gcd (A * x ^ 2 + B * x + C) t : ℤ) = 1)) s3_4_2c.symm s3_4_9
      · skip
        -- 3.4.11. substitute 1 = m (C2) into line 2
        exact Eq.subst (motive := (fun t : ℤ => ∃ x : ℤ, (Int.gcd (A * x ^ 2 + B * x + C) t : ℤ) = 1)) hC2 s2
  -- 4. instantiate K := N in line 3
  have s4 : ∀ m : ℤ, m ∈ Finset.Icc 1 N → m ∣ N → (∃ x : ℤ, (Int.gcd (A * x ^ 2 + B * x + C) m : ℤ) = 1) := by intro m h_m; exact (s3 N hH1 m h_m)
  -- 5. def:range-between k := N, a := 1, b := N
  have r422_1 : 1 ≤ N := by linarith only [hH1]
  have r422_2 : N ≤ N := by linarith
  have s5 : N ∈ Finset.Icc (1 : ℤ) N := ((Parley.Items.Stdlib.Sums.def_range_between (k := N) (a := (1 : ℤ)) (b := N))).mpr ⟨r422_1, r422_2⟩
  -- 6. instantiate m := N in line 4, from 5
  have r427_1 : N ∣ N := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_self (n := N))
  exact (s4 N s5 r427_1)

end Parley.Proofs.Annals.QuadraticAvoids.QuadraticAvoids
