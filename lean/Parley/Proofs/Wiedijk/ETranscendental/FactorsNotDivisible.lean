module

public import Functions
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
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
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Reasoning
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/wiedijk/e-transcendental.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.ETranscendental.FactorsNotDivisible

lemma factors_not_divisible (p : ℤ) (hH1 : 0 < p) (hH2 : Nat.Prime p.toNat) :
    (∀ m : ℤ, 0 ≤ m → m < p → True ∧ ¬ p ∣ (∏ i ∈ Finset.Icc (1 : ℤ) m, ((0 - i) ^ p.toNat : ℤ))) := by
  -- the theorem. induction on m starting at 0
  intro m h_m
  replace h_m : 0 ≤ m := by omega
  induction m, h_m using LeanBridges.Functions.le_induction with
  | base =>
    -- 1. proof
    intro hA1
    -- 1.1. mun:product-empty-range a := 1, b := 0
    have s1_1 : (∏ i ∈ Finset.Icc (1 : ℤ) (0 : ℤ), ((0 - i) ^ p.toNat : ℤ)) = 1 := by exact (Parley.Items.Stdlib.Sums.mun_product_empty_range (t := (fun i : ℤ => (0 - i) ^ p.toNat)) (a := (1 : ℤ)) (b := (0 : ℤ)) (by norm_num))
    -- 1.2. membership, from 1.1
    -- 1.3. def:prime, from H2
    have s1_3 : p > 1 := by exact (((Parley.Items.Stdlib.Divisibility.def_prime (p := p) hH1)).mp hH2).1
    -- 1.4. mun:below-not-divisible n := p, x := 1, from 1.3
    have s1_4 : ¬ p ∣ (1 : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_below_not_divisible (n := p) hH1 (x := (1 : ℤ)) (by norm_num) s1_3)
    -- 1.5. substitute ∏(i = 1 to 0) (0 − i)^p = 1 (line 1.1) into line 1.4
    have s1_5 : ¬ p ∣ (∏ i ∈ Finset.Icc (1 : ℤ) (0 : ℤ), ((0 - i) ^ p.toNat : ℤ)) := Eq.subst (motive := (fun t : ℤ => ¬ p ∣ t)) s1_1.symm s1_4
    -- 1.6. join 1.2, 1.5
    exact ⟨trivial, s1_5⟩
  | succ m hK hIH =>
    intro hA2
    -- 2. inequalities
    have s2 : m < m + 1 := by linarith
    -- 3. transitivity, from 2, A2
    have s3 : m < p := by exact lt_trans s2 hA2
    -- 4. mun:modus-ponens P := m < p, from IH, 3
    have s4 : True ∧ ¬ p ∣ (∏ i ∈ Finset.Icc (1 : ℤ) m, ((0 - i) ^ p.toNat : ℤ)) := by exact (Parley.Items.Stdlib.Reasoning.mun_modus_ponens (P := m < p) (Q := True ∧ ¬ p ∣ (∏ i ∈ Finset.Icc (1 : ℤ) m, ((0 - i) ^ p.toNat : ℤ))) hIH s3)
    -- 5. mun:product-extended a := 1, n := m
    have r1735_1 : 1 ≤ m + 1 := by linarith only [hK]
    have s5 : (∏ i ∈ Finset.Icc (1 : ℤ) (m + 1), ((0 - i) ^ p.toNat : ℤ)) = (∏ i ∈ Finset.Icc (1 : ℤ) m, ((0 - i) ^ p.toNat : ℤ)) * (0 - (m + 1)) ^ p.toNat := by exact (Parley.Items.Stdlib.Sums.mun_product_extended (t := (fun i : ℤ => (0 - i) ^ p.toNat)) (a := (1 : ℤ)) (n := m) r1735_1)
    set! Q : ℤ := ∏ i ∈ Finset.Icc (1 : ℤ) m, ((0 - i) ^ p.toNat : ℤ) with hD3
    -- 6. substitute ∏(i = 1 to m) (0 − i)^p = Q (D3) into line 5
    have s6 : (∏ i ∈ Finset.Icc (1 : ℤ) (m + 1), ((0 - i) ^ p.toNat : ℤ)) = Q * (0 - (m + 1)) ^ p.toNat := Eq.subst (motive := (fun t : ℤ => (∏ i ∈ Finset.Icc (1 : ℤ) (m + 1), ((0 - i) ^ p.toNat : ℤ)) = t * (0 - (m + 1)) ^ p.toNat)) hD3.symm s5
    -- 7. membership, from 6
    -- 8. mun:below-not-divisible n := p, x := m + 1, from A2
    have r1749_1 : 0 < m + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := m) hK)
    have s8 : ¬ p ∣ m + 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_below_not_divisible (n := p) hH1 (x := m + 1) r1749_1 hA2)
    -- 9. contradiction
    have s9 : ¬ p ∣ 0 - (m + 1) := by
      intro hS1
      -- 9.1. mun:divides-multiple e := p, a := 0 − (m + 1), x := −1, from S1
      have s9_1 : p ∣ (0 - (m + 1)) * -1 := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_multiple (e := p) (a := 0 - (m + 1)) (x := (-1 : ℤ)) hS1)
      -- 9.2. algebra
      have s9_2 : (0 - (m + 1)) * -1 = m + 1 := by ring1
      -- 9.3. substitute (0 − (m + 1))·(−1) = m + 1 (line 9.2) into line 9.1
      have s9_3 : p ∣ m + 1 := Eq.subst (motive := (fun t : ℤ => p ∣ t)) s9_2 s9_1
      exact s8 s9_3
    -- 10. contradiction
    have s10 : ¬ p ∣ Q * (0 - (m + 1)) ^ p.toNat := by
      intro hS2
      -- 10.1. thm:prime-divides-product m := Q, n := (0 − (m + 1))^p, from H2, S2
      have s10_1 : p ∣ Q ∨ p ∣ (0 - (m + 1)) ^ p.toNat := by exact ((Parley.Items.Stdlib.Divisibility.thm_prime_divides_product (p := p) hH1 hH2 (m := Q) (n := (0 - (m + 1)) ^ p.toNat))).mp hS2
      -- 10.2. restate D3, 4
      have s10_2 : ¬ p ∣ Q := by exact s4.2
      -- 10.3. mun:disjunctive-syllogism-left P := p divides Q, from 10.1, 10.2
      have s10_3 : p ∣ (0 - (m + 1)) ^ p.toNat := by exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism_left (P := p ∣ Q) (Q := p ∣ (0 - (m + 1)) ^ p.toNat) s10_1 s10_2)
      -- 10.4. thm:prime-divides-power a := 0 − (m + 1), n := p, from H2, 10.3
      have s10_4 : p ∣ 0 - (m + 1) := by exact ((Parley.Items.Stdlib.Divisibility.thm_prime_divides_power (p := p) hH1 hH2 (a := 0 - (m + 1)) (n := p) hH1)).mp s10_3
      exact s9 s10_4
    -- 11. substitute ∏(i = 1 to m + 1) (0 − i)^p = Q·(0 − (m + 1))^p (line 6) into line 10
    have s11 : ¬ p ∣ (∏ i ∈ Finset.Icc (1 : ℤ) (m + 1), ((0 - i) ^ p.toNat : ℤ)) := Eq.subst (motive := (fun t : ℤ => ¬ p ∣ t)) s6.symm s10
    -- 12. join 7, 11
    exact ⟨trivial, s11⟩

end Parley.Proofs.Wiedijk.ETranscendental.FactorsNotDivisible
