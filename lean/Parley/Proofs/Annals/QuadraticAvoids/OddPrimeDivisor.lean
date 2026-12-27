module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Defs.PartialOrder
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
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/annals/quadratic-avoids.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.QuadraticAvoids.OddPrimeDivisor

lemma odd_prime_divisor (N : ℤ) (hH1 : 0 < N) (hH2 : True ∧ ¬ (2 : ℤ) ∣ N) (p : ℤ) (hH3 : 0 < p) (hH4 : Nat.Prime p.toNat) (hH5 : p ∣ N) :
    ¬ p ∣ (2 : ℤ) := by
  -- the theorem. contradiction
  intro hS
  -- 1. mun:divides-le, from S
  have s1 : p ≤ 2 := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_le (e := p) hH3 (m := (2 : ℤ)) (by norm_num) hS)
  -- 2. def:prime, from H4
  have s2 : p > 1 := by exact (((Parley.Items.Stdlib.Divisibility.def_prime (p := p) hH3)).mp hH4).1
  -- 3. mun:integer-step m := 1, n := p, from 2
  have s3 : 1 + 1 ≤ p := by exact (Parley.Items.Stdlib.Numbers.mun_integer_step (m := (1 : ℤ)) (n := p) s2)
  -- 4. substitute
  have s4 : 2 ≤ p := by
    have c1 : (1 + 1 : ℤ) = 2 := by norm_num
    have row1 : 2 ≤ p := Eq.subst (motive := (fun t : ℤ => t ≤ p)) c1 s3
    exact row1
  -- 5. antisymmetry, from 1, 4
  have s5 : p = 2 := le_antisymm s1 s4
  -- 6. substitute p = 2 (line 5) into H5
  have s6 : (2 : ℤ) ∣ N := by (have hyp := Eq.subst (motive := (fun t : ℤ => t ∣ N)) s5 hH5; push_cast at hyp ⊢; exact_mod_cast hyp)
  -- 7. mun:odd-not-divisible, from H2
  have s7 : ¬ (2 : ℤ) ∣ N := by exact (Parley.Items.Stdlib.Divisibility.mun_odd_not_divisible (n := N) hH2)
  exact s7 s6

end Parley.Proofs.Annals.QuadraticAvoids.OddPrimeDivisor
