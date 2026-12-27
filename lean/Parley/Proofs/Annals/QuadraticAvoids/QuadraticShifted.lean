module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Divisibility
public import Parley.Proofs.Setmm.GcdAddMultiple.GcdAddMultiple

/-! Written from proofs/annals/quadratic-avoids.proof by parley build lean. -/

public section

namespace Parley.Proofs.Annals.QuadraticAvoids.QuadraticShifted

lemma quadratic_shifted (M : ℤ) (hH1 : 0 < M) (A : ℤ) (B : ℤ) (C : ℤ) (y : ℤ) (hH6 : (Int.gcd (A * y ^ 2 + B * y + C) M : ℤ) = 1) (k : ℤ) :
    (Int.gcd (A * (y + k * M) ^ 2 + B * (y + k * M) + C) M : ℤ) = 1 := by
  -- 1. algebra
  have s1 : A * (y + k * M) ^ 2 + B * (y + k * M) + C = A * y ^ 2 + B * y + C + (A * (2 * y * k + k ^ 2 * M) + B * k) * M := by ring1
  -- 2. calculation
  calc (Int.gcd (A * (y + k * M) ^ 2 + B * (y + k * M) + C) M : ℤ) = (Int.gcd M (A * (y + k * M) ^ 2 + B * (y + k * M) + C) : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_commutes (a := A * (y + k * M) ^ 2 + B * (y + k * M) + C) (b := M))
    _ = (Int.gcd M (A * y ^ 2 + B * y + C + (A * (2 * y * k + k ^ 2 * M) + B * k) * M) : ℤ) := congrArg (fun t : ℤ => (Int.gcd M t : ℤ)) s1
    _ = (Int.gcd M (A * y ^ 2 + B * y + C) : ℤ) := by exact (Parley.Proofs.Setmm.GcdAddMultiple.GcdAddMultiple.gcd_add_multiple (K := A * (2 * y * k + k ^ 2 * M) + B * k) (M := M) hH1 (N := A * y ^ 2 + B * y + C)).symm
    _ = (Int.gcd (A * y ^ 2 + B * y + C) M : ℤ) := by exact (Parley.Items.Stdlib.Divisibility.mun_gcd_commutes (a := M) (b := A * y ^ 2 + B * y + C))
    _ = 1 := hH6

end Parley.Proofs.Annals.QuadraticAvoids.QuadraticShifted
