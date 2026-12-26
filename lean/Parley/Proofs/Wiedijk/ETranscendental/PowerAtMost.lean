module

public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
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
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/wiedijk/e-transcendental.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.ETranscendental.PowerAtMost

lemma power_at_most (x : ℝ) (y : ℝ) (n : ℤ) (hH3 : 0 < n) (hH4 : 0 ≤ x) (hH5 : x ≤ y) :
    x ^ n.toNat ≤ y ^ n.toNat := by
  -- 1. mun:le-cases, from H5
  have s1 : x < y ∨ x = y := by exact ((Parley.Items.Stdlib.Numbers.mun_le_cases (x := x) (y := y))).mp hH5
  -- 2. cases, from 1
  rcases s1 with hC1 | hC2
  · skip
    -- 2.1. mun:power-less, from C1, H4
    have s2_1 : x ^ n.toNat < y ^ n.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_less (x := x) (y := y) (n := n) hH3 hH4 hC1)
    -- 2.2. inequalities
    linarith only [s2_1]
  · skip
    -- 2.3. substitute x = y (C2)
    have s2_3 : x ^ n.toNat = y ^ n.toNat := congrArg (fun t : ℝ => t ^ n.toNat) hC2
    -- 2.4. inequalities
    linarith only [s2_3]

end Parley.Proofs.Wiedijk.ETranscendental.PowerAtMost
