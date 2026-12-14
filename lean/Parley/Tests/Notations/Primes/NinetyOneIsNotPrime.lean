module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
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

/-! Written from tests/notations/primes.proof by parley build lean. -/

public section

namespace Parley.Tests.Notations.Primes.NinetyOneIsNotPrime

theorem ninety_one_is_not_prime :
    ¬ Nat.Prime (91 : ℤ).toNat := by
  -- 1. arithmetic
  have s1 : (7 : ℤ) ∣ (91 : ℤ) := by norm_num
  -- 2. arithmetic
  have s2 : (7 : ℤ) ≠ 1 := by norm_num
  -- 3. contradiction
  intro hS
  -- 3.1. def:prime p := 91, from S
  have s3_1 : ∀ d : ℤ, 0 < d → d ∣ (91 : ℤ) → d = 1 ∨ d = 91 := by exact (((Parley.Items.Stdlib.Divisibility.def_prime (p := (91 : ℤ)) (by norm_num))).mp hS).2
  -- 3.2. instantiate d := 7 in line 3.1
  have s3_2 : (7 : ℤ) ∣ (91 : ℤ) → (7 : ℤ) = 1 ∨ (7 : ℤ) = 91 := by exact (s3_1 (7 : ℤ) (by norm_num))
  -- 3.3. mun:modus-ponens, from 1, 3.2
  have s3_3 : (7 : ℤ) = 1 ∨ (7 : ℤ) = 91 := by exact (Parley.Items.Stdlib.Reasoning.mun_modus_ponens (P := (7 : ℤ) ∣ (91 : ℤ)) (Q := (7 : ℤ) = 1 ∨ (7 : ℤ) = 91) s3_2 s1)
  -- 3.4. mun:disjunctive-syllogism, from 3.3
  have s3_4 : (7 : ℤ) = 1 := by exact (Parley.Items.Stdlib.Reasoning.mun_disjunctive_syllogism (P := (7 : ℤ) = 1) (Q := (7 : ℤ) = 91) s3_3 (by norm_num))
  exact s2 s3_4

end Parley.Tests.Notations.Primes.NinetyOneIsNotPrime
