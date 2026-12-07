module

public import Functions
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/setmm/power-nonnegative.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.PowerNonnegative.PowerNonnegative

theorem power_nonnegative (a : ℝ) (n : ℤ) (hH2 : 0 ≤ n) (hH3 : 0 ≤ a) :
    0 ≤ a ^ n.toNat := by
  -- the theorem. induction on m starting at 0
  have hG : ∀ m : ℤ, 0 ≤ m → 0 ≤ a ^ m.toNat := by
    intro m h_m
    replace h_m : 0 ≤ m := by omega
    induction m, h_m using LeanBridges.Functions.le_induction with
    | base =>
      -- 1. algebra
      have s1 : a ^ 0 = 1 := by ring1
      -- 2. arithmetic
      have s2 : (0 : ℤ) ≤ 1 := by norm_num
      -- 3. transitivity, from 2, 1
      have s3 : 0 ≤ a ^ 0 := by exact LE.le.trans_eq (show (0 : ℝ) ≤ 1 by exact_mod_cast s2) s1.symm
      simpa only [Int.reduceToNat, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using s3
    | succ m hK hIH =>
      -- 4. mun:exponent-step
      have s4 : a ^ (m + 1).toNat = a ^ m.toNat * a := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := a) (m := m) hK)
      -- 5. axi:trichotomy x := a
      have s5 : (a < 0 ∨ a = 0) ∨ 0 < a := by exact (Parley.Items.Stdlib.Numbers.axi_trichotomy (x := a))
      -- 6. cases, from 5
      rcases s5 with (hC1 | hC2) | hC3
      · skip
        -- 6.1. inequalities, from C1
        have s6_1 : ¬ 0 ≤ a := by linarith only [hC1]
        exact absurd hH3 s6_1
      · skip
        -- 6.2. algebra, from C2
        have s6_2 : a ^ m.toNat * a = 0 := by linear_combination (a ^ m.toNat) * hC2
        -- 6.3. transitivity, from 6.2, 4
        have s6_3 : 0 = a ^ (m + 1).toNat := by exact Eq.trans s6_2.symm s4.symm
        -- 6.4. inequalities
        linarith only [s6_3]
      · skip
        -- 6.5. mun:multiply-le x := 0, y := a^m, c := a, from C3, IH
        have s6_5 : a * 0 ≤ a * a ^ m.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le (x := (0 : ℝ)) (y := a ^ m.toNat) (c := a) hIH hC3)
        -- 6.6. inequalities
        have s6_6 : 0 ≤ a ^ m.toNat * a := by linarith only [s6_5]
        -- 6.7. transitivity, from 6.6, 4
        exact LE.le.trans_eq s6_6 s4.symm
  -- the suffices line. instantiate m := n in G
  exact (hG n hH2)

end Parley.Proofs.Setmm.PowerNonnegative.PowerNonnegative
