module

public import Functions
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Cast.Defs
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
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
public import Mathlib.Tactic.Ring.RingNF
public import Parley.Items.Stdlib.Logarithms
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/wiedijk/e-transcendental.proof by parley build lean. -/

public section

namespace Parley.Proofs.Wiedijk.ETranscendental.ExpPower

lemma exp_power (x : ℝ) :
    (∀ m : ℤ, 0 ≤ m → Real.exp x ^ m.toNat = Real.exp ((m : ℝ) * x)) := by
  -- the theorem. induction on m starting at 0
  intro m h_m
  replace h_m : 0 ≤ m := by omega
  induction m, h_m using LeanBridges.Functions.le_induction with
  | base =>
    -- 1. calculation
    have s1 : Real.exp x ^ 0 = Real.exp (0 * x) := by
      calc Real.exp x ^ 0 = 1 := by ring1
        _ = Real.exp (0 : ℝ) := by
            have hv1 : Real.exp (0 : ℝ) = 1 := by rw [Real.exp_zero]
            linear_combination (-1) * hv1
        _ = Real.exp (0 * x) := by rw [show Real.exp (0 * x) = Real.exp (0 : ℝ) by ring_nf]
    simpa only [Int.reduceToNat, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using s1
  | succ m hK hIH =>
    -- 2. calculation
    have s2 : Real.exp x ^ (m + 1).toNat = Real.exp (((m : ℝ) + 1) * x) := by
      calc Real.exp x ^ (m + 1).toNat = Real.exp x ^ m.toNat * Real.exp x := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := Real.exp x) (m := m) hK)
        _ = Real.exp ((m : ℝ) * x) * Real.exp x := congrArg (fun t : ℝ => t * Real.exp x) hIH
        _ = Real.exp ((m : ℝ) * x + x) := by
            have hI : Real.exp ((m : ℝ) * x + x) = Real.exp ((m : ℝ) * x) * Real.exp x := by (have hyp := ((Parley.Items.Stdlib.Logarithms.mun_exp_sum (a := (m : ℂ) * (x : ℂ)) (b := (x : ℂ)))); simp only [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_intCast] at hyp; exact_mod_cast hyp)
            exact hI.symm
        _ = Real.exp (((m : ℝ) + 1) * x) := by rw [show Real.exp (((m : ℝ) + 1) * x) = Real.exp ((m : ℝ) * x + x) by ring_nf]
    (have hyp := s2; push_cast at hyp ⊢; exact hyp)

end Parley.Proofs.Wiedijk.ETranscendental.ExpPower
