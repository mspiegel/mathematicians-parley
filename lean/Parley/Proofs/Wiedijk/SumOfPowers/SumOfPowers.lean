module

public import PowerTactics
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Polynomials
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/wiedijk/sum-of-powers.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.SumOfPowers.SumOfPowers

theorem sum_of_powers (k : ℤ) (hH1 : 0 ≤ k) (m : ℤ) (hH2 : 0 ≤ m) :
    (∑ n ∈ Finset.Icc (0 : ℤ) m, ((n : ℂ) ^ k.toNat : ℂ)) = (Polynomial.aeval ((m : ℂ) + 1) (Polynomial.bernoulli (k + 1).toNat) - Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli (k + 1).toNat)) / ((k : ℂ) + 1) := by
  -- 1. proof
  have s1 : ∀ n : ℤ, n ∈ Finset.Icc 0 m → Polynomial.aeval ((n : ℂ) + 1) (Polynomial.bernoulli (k + 1).toNat) - Polynomial.aeval (n : ℂ) (Polynomial.bernoulli (k + 1).toNat) = ((k : ℂ) + 1) * (n : ℂ) ^ k.toNat := by
    intro n hK1
    have hK1_bounds := Finset.mem_Icc.mp hK1
    -- 1.1. mun:nat0-successor
    have s1_1 : 0 < k + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := k) hH1)
    -- 1.2. thm:bernoulli-difference n := k + 1, x := n
    have r24_1 : 0 < k + 1 := by exact s1_1
    have r24_2 : 0 ≤ k + 1 - 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat_minus_one (n := k + 1) s1_1)
    have s1_2 : Polynomial.aeval ((n : ℂ) + 1) (Polynomial.bernoulli (k + 1).toNat) - Polynomial.aeval (n : ℂ) (Polynomial.bernoulli (k + 1).toNat) = ((k : ℂ) + 1) * (n : ℂ) ^ (k + 1 - 1) := by
      have hI : Polynomial.aeval ((n : ℂ) + 1) (Polynomial.bernoulli (k + 1).toNat) - Polynomial.aeval (n : ℂ) (Polynomial.bernoulli (k + 1).toNat) = ((k : ℂ) + 1) * (n : ℂ) ^ (k + 1 - 1) := by (have hyp := ((Parley.Items.Stdlib.Polynomials.thm_bernoulli_difference (n := k + 1) r24_1 (x := (n : ℂ)))); push_cast at hyp ⊢; exact hyp)
      exact hI
    -- 1.3. substitute
    have c1 : k + 1 - 1 = k := by ring1
    have row1 : Polynomial.aeval ((n : ℂ) + 1) (Polynomial.bernoulli (k + 1).toNat) - Polynomial.aeval (n : ℂ) (Polynomial.bernoulli (k + 1).toNat) = ((k : ℂ) + 1) * (n : ℂ) ^ k.toNat := by (have hyp := Eq.subst (motive := (fun t : ℤ => Polynomial.aeval ((n : ℂ) + 1) (Polynomial.bernoulli (k + 1).toNat) - Polynomial.aeval (n : ℂ) (Polynomial.bernoulli (k + 1).toNat) = ((k : ℂ) + 1) * (n : ℂ) ^ t)) c1 s1_2; simp only [parley_zpow_toNat (n := k) (h := hH1)] at hyp ⊢; exact_mod_cast hyp)
    exact row1
  -- 2. proof
  -- what this block shows, Lean's types give
  -- 3. proof
  -- what this block shows, Lean's types give
  -- 4. calculation
  have r50_1 : m + 1 ≥ 0 := by linarith only [hH2]
  have s4 : ((k : ℂ) + 1) * (∑ n ∈ Finset.Icc (0 : ℤ) m, ((n : ℂ) ^ k.toNat : ℂ)) = Polynomial.aeval ((m : ℂ) + 1) (Polynomial.bernoulli (k + 1).toNat) - Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli (k + 1).toNat) := by
    calc ((k : ℂ) + 1) * (∑ n ∈ Finset.Icc (0 : ℤ) m, ((n : ℂ) ^ k.toNat : ℂ)) = (∑ n ∈ Finset.Icc (0 : ℤ) m, (((k : ℂ) + 1) * (n : ℂ) ^ k.toNat : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_scaled (t := (fun n : ℤ => (n : ℂ) ^ k.toNat)) (a := (0 : ℤ)) (b := m) (c := (k : ℂ) + 1))
      _ = (∑ n ∈ Finset.Icc (0 : ℤ) m, (Polynomial.aeval ((n : ℂ) + 1) (Polynomial.bernoulli (k + 1).toNat) - Polynomial.aeval (n : ℂ) (Polynomial.bernoulli (k + 1).toNat) : ℂ)) := by exact (Parley.Items.Stdlib.Sums.mun_sum_termwise_complex (t := (fun n : ℤ => ((k : ℂ) + 1) * (n : ℂ) ^ k.toNat)) (u := (fun n : ℤ => Polynomial.aeval ((n : ℂ) + 1) (Polynomial.bernoulli (k + 1).toNat) - Polynomial.aeval (n : ℂ) (Polynomial.bernoulli (k + 1).toNat))) (a := (0 : ℤ)) (b := m) (fun n h_n => (s1 n h_n).symm))
      _ = Polynomial.aeval ((m : ℂ) + 1) (Polynomial.bernoulli (k + 1).toNat) - Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli (k + 1).toNat) := by
          have hI : (∑ c ∈ Finset.Icc (0 : ℤ) m, (Polynomial.aeval ((c : ℂ) + 1) (Polynomial.bernoulli (k + 1).toNat) - Polynomial.aeval (c : ℂ) (Polynomial.bernoulli (k + 1).toNat) : ℂ)) = Polynomial.aeval ((m : ℂ) + 1) (Polynomial.bernoulli (k + 1).toNat) - Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli (k + 1).toNat) := by (have hyp := ((Parley.Items.Stdlib.Sums.thm_sum_telescopes_up (t := (fun n : ℤ => Polynomial.aeval (n : ℂ) (Polynomial.bernoulli (k + 1).toNat))) (a := (0 : ℤ)) (b := m) r50_1)); push_cast at hyp ⊢; exact hyp)
          exact hI
  -- 5. algebra, from 4
  have r57_1 : 0 < k + 1 := by exact (Parley.Items.Stdlib.Numbers.mun_nat0_successor (k := k) hH1)
  have hz1 : (k : ℂ) + 1 ≠ 0 := (by exact_mod_cast r57_1.ne'); linear_combination (norm := (field)) ((1) / (((k : ℂ) + 1))) * s4

end Parley.Proofs.Wiedijk.SumOfPowers.SumOfPowers
