module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Reasoning

/-! Written from proofs/wiedijk/quadratic-reciprocity.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.QuadraticReciprocity.PrimeNotDividingAnother

lemma prime_not_dividing_another (p : ℤ) (hH1 : 0 < p) (hH2 : Nat.Prime p.toNat) (q : ℤ) (hH3 : 0 < q) (hH4 : Nat.Prime q.toNat) (hH5 : p ≠ q) :
    ¬ p ∣ q := by
  -- 1. def:prime, from H2
  have s1 : p > 1 := by exact (((Parley.Items.Stdlib.Divisibility.def_prime (p := p) hH1)).mp hH2).1
  -- 2. def:prime, from H4
  have s2 : ∀ d : ℤ, 0 < d → d ∣ q → d = 1 ∨ d = q := by exact (((Parley.Items.Stdlib.Divisibility.def_prime (p := q) hH3)).mp hH4).2
  -- 3. contradiction
  intro hS1
  -- 3.1. instantiate d := p in line 2, from S1
  have s3_1 : p = 1 ∨ p = q := by exact (s2 p hH1 hS1)
  -- 3.2. mun:disjunctive-syllogism, from H5, 3.1
  have s3_2 : p = 1 := by exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism (P := p = 1) (Q := p = q) s3_1 hH5)
  -- 3.3. substitute p = 1 (line 3.2) into line 1
  have s3_3 : (1 : ℤ) > 1 := by (have hyp := Eq.subst (motive := (fun t : ℤ => t > 1)) s3_2 s1; revert hyp; norm_num)
  exact absurd s3_3 (by norm_num)

end Parley.Proofs.Wiedijk.QuadraticReciprocity.PrimeNotDividingAnother
