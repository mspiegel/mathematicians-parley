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
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Setmm.BernoulliInequality.NonnegativeProduct

/-! Written from proofs/setmm/bernoulli-inequality.proof by parley build lean. -/

public section

namespace Parley.Proofs.Setmm.BernoulliInequality.BernoulliInequality

theorem bernoulli_inequality (A : ℝ) (hH2 : 0 ≤ A) (n : ℤ) (hH3 : 0 ≤ n) :
    (A - 1) * (n : ℝ) + 1 ≤ A ^ n.toNat := by
  -- the theorem. induction on k starting at 0
  have hG : ∀ k : ℤ, 0 ≤ k → (A - 1) * (k : ℝ) + 1 ≤ A ^ k.toNat := by
    intro k h_k
    replace h_k : 0 ≤ k := by omega
    induction k, h_k using LeanBridges.Functions.le_induction with
    | base =>
      -- 1. algebra
      have s1 : A ^ 0 = 1 := by ring1
      -- 2. inequalities
      have s2 : (A - 1) * 0 + 1 ≤ A ^ 0 := by linarith only [s1]
      simpa only [Int.reduceToNat, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.cast_ofNat, Int.cast_zero, Int.cast_one] using s2
    | succ k hK hIH =>
      -- 3. mun:exponent-step a := A, m := k
      have s3 : A ^ (k + 1).toNat = A ^ k.toNat * A := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := A) (m := k) hK)
      -- 4. inequalities
      have s4 : 0 ≤ A ^ k.toNat - ((A - 1) * (k : ℝ) + 1) := by linarith only [hIH]
      set! X : ℝ := A ^ k.toNat - ((A - 1) * (k : ℝ) + 1) with hD1
      -- 5. lem:nonnegative-product x := A, y := X, from D1, H2, 4
      have s5 : 0 ≤ A * X := by exact (Parley.Proofs.Setmm.BernoulliInequality.NonnegativeProduct.nonnegative_product (x := A) (y := X) hH2 s4)
      -- 6. mun:square-nonneg x := A − 1
      have s6 : 0 ≤ (A - 1) ^ 2 := by exact (Parley.Items.Stdlib.Numbers.mun_square_nonneg (x := A - 1))
      -- 7. lem:nonnegative-product x := (A − 1)², y := k, from K, 6
      have s7 : 0 ≤ (A - 1) ^ 2 * (k : ℝ) := by exact (Parley.Proofs.Setmm.BernoulliInequality.NonnegativeProduct.nonnegative_product (x := (A - 1) ^ 2) (y := (k : ℝ)) s6 (by exact_mod_cast ge_iff_le.mp hK))
      -- 8. algebra, from D1
      have s8 : A ^ k.toNat * A - ((A - 1) * ((k : ℝ) + 1) + 1) = A * X + (A - 1) ^ 2 * (k : ℝ) := by
        simp only [hD1] at ⊢
        push_cast at ⊢
        ring1
      -- 9. inequalities, from 5, 7
      have s9 : 0 ≤ A * X + (A - 1) ^ 2 * (k : ℝ) := by linarith only [s5, s7]
      -- 10. transitivity, from 9, 8
      have s10 : 0 ≤ A ^ k.toNat * A - ((A - 1) * ((k : ℝ) + 1) + 1) := by exact LE.le.trans_eq s9 s8.symm
      -- 11. inequalities
      have s11 : (A - 1) * ((k : ℝ) + 1) + 1 ≤ A ^ k.toNat * A := by linarith only [s10]
      -- 12. transitivity, from 11, 3
      have s12 : (A - 1) * ((k : ℝ) + 1) + 1 ≤ A ^ (k + 1).toNat := by exact LE.le.trans_eq s11 s3.symm
      exact_mod_cast s12
  -- the suffices line. instantiate k := n in G
  exact (hG n hH3)

end Parley.Proofs.Setmm.BernoulliInequality.BernoulliInequality
