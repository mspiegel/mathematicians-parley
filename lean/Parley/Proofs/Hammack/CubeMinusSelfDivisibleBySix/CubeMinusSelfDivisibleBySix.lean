module

public import Functions
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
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
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Divisibility
public import Parley.Proofs.Hammack.CubeMinusSelfDivisibleBySix.SixDividesThreeConsecutive

/-! Written from proofs/hammack/cube-minus-self-divisible-by-six.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.CubeMinusSelfDivisibleBySix.CubeMinusSelfDivisibleBySix

theorem cube_minus_self_divisible_by_six (n : ℤ) (hH1 : 0 ≤ n) :
    (6 : ℤ) ∣ n ^ 3 - n := by
  -- the theorem. induction on k starting at 0
  have hG : ∀ k : ℤ, 0 ≤ k → (6 : ℤ) ∣ k ^ 3 - k := by
    intro k h_k
    replace h_k : 0 ≤ k := by omega
    induction k, h_k using LeanBridges.Functions.le_induction with
    | base =>
      -- 1. arithmetic
      have s1 : (6 : ℤ) ∣ (0 ^ 3 : ℤ) := by norm_num
      simpa only [sub_zero] using s1
    | succ k hK hIH =>
      -- 2. lem:six-divides-three-consecutive
      have s2 : (6 : ℤ) ∣ 3 * k * (k + 1) := by exact (Parley.Proofs.Hammack.CubeMinusSelfDivisibleBySix.SixDividesThreeConsecutive.six_divides_three_consecutive (k := k) hK)
      -- 3. mun:divides-sum d := 6, a := k³ − k, b := 3·k·(k + 1), from IH, 2
      have s3 : (6 : ℤ) ∣ k ^ 3 - k + 3 * k * (k + 1) := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_sum (d := (6 : ℤ)) (a := k ^ 3 - k) (b := 3 * k * (k + 1)) hIH s2)
      -- 4. substitute
      have c1 : k ^ 3 - k + 3 * k * (k + 1) = (k + 1) ^ 3 - (k + 1) := by ring1
      have row1 : (6 : ℤ) ∣ (k + 1) ^ 3 - (k + 1) := Eq.subst (motive := (fun t : ℤ => (6 : ℤ) ∣ t)) c1 s3
      exact row1
  -- the suffices line. instantiate k := n in G
  exact (hG n hH1)

end Parley.Proofs.Hammack.CubeMinusSelfDivisibleBySix.CubeMinusSelfDivisibleBySix
