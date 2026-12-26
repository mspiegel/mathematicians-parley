module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/wiedijk/e-transcendental.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.ETranscendental.PowersRearranged

lemma powers_rearranged (n : ℤ) (hH1 : 0 < n) (j : ℤ) (hH2 : 0 ≤ j) :
    n ^ j.toNat * (n ^ (j + 1).toNat) ^ n.toNat = n ^ n.toNat * (n ^ (n + 1).toNat) ^ j.toNat := by
  -- 1. algebra
  have s1 : j * n = n * j := by ring1
  -- 2. calculation
  have s2 : (n ^ j.toNat) ^ n.toNat = (n ^ n.toNat) ^ j.toNat := by
    calc (n ^ j.toNat) ^ n.toNat = n ^ (j * n).toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_of_power (a := n) (m := j) hH2 (n := n) (le_of_lt hH1)).symm
      _ = n ^ (n * j).toNat := congrArg (fun t : ℤ => n ^ t.toNat) s1
      _ = (n ^ n.toNat) ^ j.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_of_power (a := n) (m := n) (le_of_lt hH1) (n := j) hH2)
  -- 3. mun:exponent-step a := n, m := j
  have s3 : n ^ (j + 1).toNat = n ^ j.toNat * n := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := n) (m := j) hH2)
  -- 4. mun:exponent-step a := n, m := n
  have s4 : n ^ (n + 1).toNat = n ^ n.toNat * n := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := n) (m := n) (le_of_lt hH1))
  -- 5. calculation
  have s5 : (n ^ (j + 1).toNat) ^ n.toNat = (n ^ j.toNat) ^ n.toNat * n ^ n.toNat := by
    calc (n ^ (j + 1).toNat) ^ n.toNat = (n ^ j.toNat * n) ^ n.toNat := congrArg (fun t : ℤ => t ^ n.toNat) s3
      _ = (n ^ j.toNat) ^ n.toNat * n ^ n.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_of_product (a := n ^ j.toNat) (b := n) (n := n) (le_of_lt hH1))
  -- 6. calculation
  have s6 : (n ^ (n + 1).toNat) ^ j.toNat = (n ^ n.toNat) ^ j.toNat * n ^ j.toNat := by
    calc (n ^ (n + 1).toNat) ^ j.toNat = (n ^ n.toNat * n) ^ j.toNat := congrArg (fun t : ℤ => t ^ j.toNat) s4
      _ = (n ^ n.toNat) ^ j.toNat * n ^ j.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_of_product (a := n ^ n.toNat) (b := n) (n := j) hH2)
  -- 7. calculation
  calc n ^ j.toNat * (n ^ (j + 1).toNat) ^ n.toNat = n ^ j.toNat * ((n ^ j.toNat) ^ n.toNat * n ^ n.toNat) := congrArg (fun t : ℤ => n ^ j.toNat * t) s5
    _ = n ^ j.toNat * ((n ^ n.toNat) ^ j.toNat * n ^ n.toNat) := congrArg (fun t : ℤ => n ^ j.toNat * (t * n ^ n.toNat)) s2
    _ = n ^ n.toNat * ((n ^ n.toNat) ^ j.toNat * n ^ j.toNat) := by ring1
    _ = n ^ n.toNat * (n ^ (n + 1).toNat) ^ j.toNat := congrArg (fun t : ℤ => n ^ n.toNat * t) s6.symm

end Parley.Proofs.Wiedijk.ETranscendental.PowersRearranged
