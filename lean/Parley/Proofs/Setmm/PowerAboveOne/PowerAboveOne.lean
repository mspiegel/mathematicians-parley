module

public import Functions
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/setmm/power-above-one.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.PowerAboveOne.PowerAboveOne

theorem power_above_one (A : ℝ) (hH2 : 1 < A) (n : ℤ) (hH3 : 0 < n) :
    1 < A ^ n.toNat := by
  -- the theorem. induction on k starting at 1
  have hG : ∀ k : ℤ, 0 < k → 1 < A ^ k.toNat := by
    intro k h_k
    replace h_k : 1 ≤ k := by omega
    induction k, h_k using LeanBridges.Functions.le_induction with
    | base =>
      -- 1. restate H2
      have s1 : 1 < A ^ 1 := by
        refine (show 1 < A ^ 1 ↔ 1 < A by simp only [pow_one]).mpr ?_
        simpa only [pow_one] using hH2
      simpa only [Int.reduceToNat, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using s1
    | succ k hK hIH =>
      -- 2. inequalities
      have s2 : 1 ≤ A ^ k.toNat := by linarith only [hIH]
      -- 3. inequalities, from H2
      have s3 : 0 < A := by linarith only [hH2]
      -- 4. mun:multiply-le x := 1, y := A^k, c := A, from 2, 3
      have s4 : A * 1 ≤ A * A ^ k.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le (x := (1 : ℝ)) (y := A ^ k.toNat) (c := A) s2 s3)
      -- 5. inequalities
      have s5 : A ≤ A * A ^ k.toNat := by linarith only [(show A ≤ A * A ^ k.toNat by simpa only [mul_one] using s4)]
      -- 6. transitivity, from H2, 5
      have s6 : 1 < A * A ^ k.toNat := by exact lt_of_lt_of_le hH2 s5
      -- 7. calculation
      calc (1 : ℝ) < A * A ^ k.toNat := s6
        _ = A ^ k.toNat * A := by ring1
        _ = A ^ (k + 1).toNat := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := A) (m := k) (le_of_lt (lt_of_lt_of_le zero_lt_one hK))).symm
  -- the suffices line. instantiate k := n in G
  exact (hG n hH3)

end Parley.Proofs.Setmm.PowerAboveOne.PowerAboveOne
