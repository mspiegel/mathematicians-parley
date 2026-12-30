module

public import Functions
public import Batteries.Util.ExtendedBinder
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Parley.Items.Proofs.Wiedijk.PrimeFactorisation
public import Parley.Items.Stdlib.Functions
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums
public import Parley.Proofs.Wiedijk.PrimeFactorisation.PrimeTakenOut
public import Parley.Proofs.Wiedijk.PrimeFactorisation.PrimeTimesProduct

/-! Written from proofs/wiedijk/prime-factorisation.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.PrimeFactorisation.PrimeFactorisation

theorem prime_factorisation (n : ℤ) (hH1 : 0 < n) (hH2 : n ≥ 2) :
    (∃ k : ℤ, 0 < k ∧ (∃ f : ℤ → ℤ, Set.MapsTo f (Set.Icc (1 : ℤ) k : Set ℤ) {n : ℤ | 0 < n} ∧ (n = (∏ i ∈ Finset.Icc (1 : ℤ) k, (f i : ℤ)) ∧ (∀ i : ℤ, i ∈ Finset.Icc 1 k → Nat.Prime (f i).toNat)))) := by
  -- 1. induction on N starting at 1
  have s1 : ∀ N : ℤ, 0 < N → (∀ m : ℤ, m ∈ Finset.Icc 2 N → (∃ k : ℤ, 0 < k ∧ (∃ f : ℤ → ℤ, Set.MapsTo f (Set.Icc (1 : ℤ) k : Set ℤ) {n : ℤ | 0 < n} ∧ (m = (∏ i ∈ Finset.Icc (1 : ℤ) k, (f i : ℤ)) ∧ (∀ i : ℤ, i ∈ Finset.Icc 1 k → Nat.Prime (f i).toNat))))) := by
    intro N h_N
    replace h_N : 1 ≤ N := by omega
    induction N, h_N using LeanBridges.Functions.le_induction with
    | base =>
      intro m hK1
      have hK1_bounds := Finset.mem_Icc.mp hK1
      -- 1.1. mun:range-bounds a := 2, b := 1, k := m, from K1
      have s1_1 : 2 ≤ m := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_1 (a := (2 : ℤ)) (b := (1 : ℤ)) (k := m) hK1)
      -- 1.2. mun:range-bounds a := 2, b := 1, k := m, from K1
      have s1_2 : m ≤ 1 := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (2 : ℤ)) (b := (1 : ℤ)) (k := m) hK1)
      -- 1.3. inequalities, from 1.1
      have s1_3 : ¬ m ≤ 1 := by linarith only [s1_1]
      exact absurd s1_2 s1_3
    | succ N hK2 hIH =>
      intro m hK3
      have hK3_bounds := Finset.mem_Icc.mp hK3
      -- 1.4. mun:range-bounds a := 2, b := N + 1, k := m, from K3
      have s1_4 : m ≤ N + 1 := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_2 (a := (2 : ℤ)) (b := N + 1) (k := m) hK3)
      -- 1.5. mun:range-bounds a := 2, b := N + 1, k := m, from K3
      have s1_5 : 2 ≤ m := by exact (Parley.Items.Stdlib.Sums.mun_range_bounds_1 (a := (2 : ℤ)) (b := N + 1) (k := m) hK3)
      -- 1.6. def:range-between k := m, a := 1, b := N + 1, from 1.4
      have r273_1 : 1 ≤ m := by linarith only [s1_5]
      have s1_6 : m ∈ Finset.Icc (1 : ℤ) (N + 1) := ((Parley.Items.Stdlib.Sums.def_range_between (k := m) (a := (1 : ℤ)) (b := N + 1))).mpr ⟨r273_1, s1_4⟩
      -- 1.7. obtain p: lem:prime-taken-out, from 1.6
      have r277_1 : 1 < m := by linarith only [s1_5]
      obtain ⟨p, s1_7a, ⟨⟨s1_7b, s1_7c⟩, s1_7d⟩⟩ := (Parley.Proofs.Wiedijk.PrimeFactorisation.PrimeTakenOut.prime_taken_out (K := N) (lt_of_lt_of_le zero_lt_one hK2) (m := m) s1_6 r277_1)
      -- 1.8. obtain r from line 1.7
      obtain ⟨r, s1_8a, ⟨s1_8b, s1_8c⟩⟩ := s1_7d
      -- 1.9. mun:le-cases x := 1, y := r, from 1.8
      have s1_9 : 1 < r ∨ 1 = r := by exact ((Parley.Items.Stdlib.Numbers.mun_le_cases (x := (1 : ℤ)) (y := r))).mp (Finset.mem_Icc.mp s1_8a).1
      -- 1.10. cases, from 1.9
      rcases s1_9 with hC1 | hC2
      · skip
        -- 1.10.1. mun:integer-step m := 1, n := r, from C1
        have s1_10_1 : 1 + 1 ≤ r := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := (1 : ℤ)) (n := r) hC1)
        -- 1.10.2. def:range-between k := r, a := 2, b := N, from 1.8
        have r297_1 : 2 ≤ r := by linarith only [s1_10_1]
        have s1_10_2 : r ∈ Finset.Icc (2 : ℤ) N := ((Parley.Items.Stdlib.Sums.def_range_between (k := r) (a := (2 : ℤ)) (b := N))).mpr ⟨r297_1, (Finset.mem_Icc.mp s1_8a).2⟩
        -- 1.10.3. instantiate m := r in IH, from 1.10.2
        have s1_10_3 : ∃ k : ℤ, 0 < k ∧ (∃ f : ℤ → ℤ, Set.MapsTo f (Set.Icc (1 : ℤ) k : Set ℤ) {n : ℤ | 0 < n} ∧ (r = (∏ i ∈ Finset.Icc (1 : ℤ) k, (f i : ℤ)) ∧ (∀ i : ℤ, i ∈ Finset.Icc 1 k → Nat.Prime (f i).toNat))) := by exact (hIH r s1_10_2)
        -- 1.10.4. lem:prime-times-product, from 1.7, 1.10.3
        have s1_10_4 : ∃ k : ℤ, 0 < k ∧ (∃ f : ℤ → ℤ, Set.MapsTo f (Set.Icc (1 : ℤ) k : Set ℤ) {n : ℤ | 0 < n} ∧ (p * r = (∏ i ∈ Finset.Icc (1 : ℤ) k, (f i : ℤ)) ∧ (∀ i : ℤ, i ∈ Finset.Icc 1 k → Nat.Prime (f i).toNat))) := by exact (Parley.Proofs.Wiedijk.PrimeFactorisation.PrimeTimesProduct.prime_times_product (p := p) s1_7a s1_7b (r := r) (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp s1_8a).1) s1_10_3)
        -- 1.10.5. substitute m = p·r (line 1.8) into line 1.10.4
        exact Eq.subst (motive := (fun t : ℤ => ∃ k : ℤ, 0 < k ∧ (∃ f : ℤ → ℤ, Set.MapsTo f (Set.Icc (1 : ℤ) k : Set ℤ) {n : ℤ | 0 < n} ∧ (t = (∏ i ∈ Finset.Icc (1 : ℤ) k, (f i : ℤ)) ∧ (∀ i : ℤ, i ∈ Finset.Icc 1 k → Nat.Prime (f i).toNat))))) s1_8c.symm s1_10_4
      · skip
        set! e : ℤ → ℤ := fun i : ℤ => p with hD2
        -- 1.10.6. proof
        have s1_10_6 : ∀ i : ℤ, i ∈ Finset.Icc 1 1 → Nat.Prime (e i).toNat := by
          intro i hK4
          have hK4_bounds := Finset.mem_Icc.mp hK4
          -- 1.10.6.1. D2, from K4
          have s1_10_6_1 : e i = p := by simp (disch := omega) only [hD2]
          -- 1.10.6.2. substitute e(i) = p (line 1.10.6.1) into line 1.7
          exact Eq.subst (motive := (fun t : ℤ => Nat.Prime t.toNat)) s1_10_6_1.symm s1_7b
        -- 1.10.7. membership, from D2
        have s1_10_7 : ∀ i : ℤ, i ∈ Finset.Icc 1 1 → 0 < e i := by intro i h_i; exact by rw [hD2]; exact s1_7a
        -- 1.10.8. mun:function-into, from 1.10.7
        have s1_10_8 : Set.MapsTo e (Set.Icc (1 : ℤ) (1 : ℤ) : Set ℤ) {n : ℤ | 0 < n} := by exact (Parley.Items.Stdlib.Functions.mun_function_into (E := e) (X := (Set.Icc (1 : ℤ) (1 : ℤ) : Set ℤ)) (Y := {n : ℤ | 0 < n}) (by simpa only [Finset.mem_Icc, Set.mem_Icc, Set.mem_ofPred_eq] using s1_10_7))
        -- 1.10.9. D2
        have r334_1 : (1 : ℤ) ∈ Finset.Icc (1 : ℤ) (1 : ℤ) := by simp
        have s1_10_9 : e 1 = p := by simp (disch := omega) only [hD2]
        -- 1.10.10. substitute r = 1 (C2) into line 1.8
        have s1_10_10 : m = p := by (have hyp := Eq.subst (motive := (fun t : ℤ => m = p * t)) hC2.symm s1_8c; push_cast [mul_one] at hyp ⊢; exact_mod_cast hyp)
        -- 1.10.11. calculation
        have s1_10_11 : m = (∏ i ∈ Finset.Icc (1 : ℤ) (1 : ℤ), (e i : ℤ)) := by
          calc m = p := s1_10_10
            _ = e 1 := s1_10_9.symm
            _ = (∏ i ∈ Finset.Icc (1 : ℤ) (1 : ℤ), (e i : ℤ)) := by exact (Parley.Items.Stdlib.Sums.mun_product_single (t := e) (a := (1 : ℤ))).symm
        -- 1.10.12. exhibit, from 1.10.6, 1.10.8, 1.10.11
        have s1_10_12 : ∃ k : ℤ, 0 < k ∧ (∃ f : ℤ → ℤ, Set.MapsTo f (Set.Icc (1 : ℤ) k : Set ℤ) {n : ℤ | 0 < n} ∧ (m = (∏ i ∈ Finset.Icc (1 : ℤ) k, (f i : ℤ)) ∧ (∀ i : ℤ, i ∈ Finset.Icc 1 k → Nat.Prime (f i).toNat))) := ⟨(1 : ℤ), by norm_num, e, s1_10_8, ⟨s1_10_11, s1_10_6⟩⟩
        -- 1.10.13. D1, from 1.10.12
        exact s1_10_12
  -- 2. instantiate N := n in line 1
  have s2 : ∀ m : ℤ, m ∈ Finset.Icc 2 n → (∃ k : ℤ, 0 < k ∧ (∃ f : ℤ → ℤ, Set.MapsTo f (Set.Icc (1 : ℤ) k : Set ℤ) {n : ℤ | 0 < n} ∧ (m = (∏ i ∈ Finset.Icc (1 : ℤ) k, (f i : ℤ)) ∧ (∀ i : ℤ, i ∈ Finset.Icc 1 k → Nat.Prime (f i).toNat)))) := by intro m h_m; exact (s1 n hH1 m h_m)
  -- 3. def:range-between k := n, a := 2, b := n, from H2
  have r356_1 : n ≤ n := by linarith
  have s3 : n ∈ Finset.Icc (2 : ℤ) n := ((Parley.Items.Stdlib.Sums.def_range_between (k := n) (a := (2 : ℤ)) (b := n))).mpr ⟨hH2, r356_1⟩
  -- 4. instantiate m := n in line 2, from 3
  exact (s2 n s3)

end Parley.Proofs.Wiedijk.PrimeFactorisation.PrimeFactorisation
