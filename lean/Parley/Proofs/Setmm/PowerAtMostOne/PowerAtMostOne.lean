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
public import Mathlib.Order.Defs.PartialOrder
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

/-! Written from proofs/setmm/power-at-most-one.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.PowerAtMostOne.PowerAtMostOne

theorem power_at_most_one (a : ℝ) (n : ℤ) (hH2 : 0 ≤ n) (hH3 : 0 ≤ a) (hH4 : a ≤ 1) :
    a ^ n.toNat ≤ 1 := by
  -- the theorem. induction on m starting at 0
  have hG : ∀ m : ℤ, 0 ≤ m → a ^ m.toNat ≤ 1 := by
    intro m h_m
    replace h_m : 0 ≤ m := by omega
    induction m, h_m using LeanBridges.Functions.le_induction with
    | base =>
      -- 1. algebra
      have s1 : a ^ 0 = 1 := by ring1
      -- 2. inequalities
      have s2 : a ^ 0 ≤ 1 := by linarith only [s1]
      simpa only [Int.reduceToNat, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using s2
    | succ m hK hIH =>
      -- 3. mun:exponent-step
      have s3 : a ^ (m + 1).toNat = a ^ m.toNat * a := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := a) (m := m) hK)
      -- 4. algebra
      have s4 : a ^ m.toNat * a = a * a ^ m.toNat := by ring1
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
        have s6_2 : a * a ^ m.toNat = 0 := by linear_combination (a ^ m.toNat) * hC2
        -- 6.3. arithmetic
        have s6_3 : (0 : ℤ) ≤ 1 := by norm_num
        -- 6.4. transitivity, from 3, 4, 6.2, 6.3
        exact Eq.trans_le (Eq.trans (Eq.trans s3 s4) s6_2) (show (0 : ℝ) ≤ 1 by exact_mod_cast s6_3)
      · skip
        -- 6.5. mun:multiply-le x := a^m, y := 1, c := a, from C3, IH
        have s6_5 : a * a ^ m.toNat ≤ a * 1 := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_le (x := a ^ m.toNat) (y := (1 : ℝ)) (c := a) hIH hC3)
        -- 6.6. inequalities
        have s6_6 : a * a ^ m.toNat ≤ a := by linarith only [(show a * a ^ m.toNat ≤ a by simpa only [mul_one] using s6_5)]
        -- 6.7. transitivity, from 3, 4, 6.6, H4
        exact le_trans (Eq.trans_le (Eq.trans s3 s4) s6_6) hH4
  -- the suffices line. instantiate m := n in G
  exact (hG n hH2)

end Parley.Proofs.Setmm.PowerAtMostOne.PowerAtMostOne
