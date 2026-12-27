module

public import Counting
public import Functions
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Counting
public import Parley.Proofs.Hammack.BinomialOfOne.BinomialOfOne

/-! Written from proofs/hammack/binomial-of-two.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.BinomialOfTwo.BinomialOfTwo

theorem binomial_of_two (m : ℤ) (hH1 : 0 ≤ m) :
    2 * (LeanBridges.Counting.choose m (2 : ℤ) : ℤ) = m * (m - 1) := by
  -- the theorem. induction on j starting at 0
  have hG : ∀ j : ℤ, 0 ≤ j → 2 * (LeanBridges.Counting.choose j (2 : ℤ) : ℤ) = j * (j - 1) := by
    intro j h_j
    replace h_j : 0 ≤ j := by omega
    induction j, h_j using LeanBridges.Functions.le_induction with
    | base =>
      -- 1. def:C n := 0, k := 2
      have s1 : (LeanBridges.Counting.choose (0 : ℤ) (2 : ℤ) : ℤ) = 0 := by exact (Parley.Items.Stdlib.Counting.def_C_3 (n := (0 : ℤ)) (by norm_num) (k := (2 : ℤ))) (by norm_num)
      -- 2. calculation
      calc 2 * (LeanBridges.Counting.choose (0 : ℤ) (2 : ℤ) : ℤ) = 2 * 0 := congrArg (fun t : ℤ => 2 * t) s1
        _ = 0 * (0 - 1) := by norm_num
    | succ j hK hIH =>
      -- 3. thm:pascal n := j, k := 2
      have s3 : (LeanBridges.Counting.choose j (2 : ℤ) : ℤ) + (LeanBridges.Counting.choose j (2 - 1 : ℤ) : ℤ) = (LeanBridges.Counting.choose (j + 1) (2 : ℤ) : ℤ) := by exact (Parley.Items.Stdlib.Counting.thm_pascal (n := j) hK (k := (2 : ℤ)))
      -- 4. substitute 2 − 1 = 1 (arithmetic) into line 3
      have s4 : (LeanBridges.Counting.choose j (2 : ℤ) : ℤ) + (LeanBridges.Counting.choose j (1 : ℤ) : ℤ) = (LeanBridges.Counting.choose (j + 1) (2 : ℤ) : ℤ) := by
        have e_arith : (2 - 1 : ℤ) = 1 := by norm_num
        (have hyp := Eq.subst (motive := (fun t : ℤ => (LeanBridges.Counting.choose j (2 : ℤ) : ℤ) + (LeanBridges.Counting.choose j t : ℤ) = (LeanBridges.Counting.choose (j + 1) (2 : ℤ) : ℤ))) e_arith s3; push_cast at hyp ⊢; exact_mod_cast hyp)
      -- 5. thm:binomial-of-one m := j
      have s5 : (LeanBridges.Counting.choose j (1 : ℤ) : ℤ) = j := by exact (Parley.Proofs.Hammack.BinomialOfOne.BinomialOfOne.binomial_of_one (m := j) hK)
      -- 6. algebra, from IH, 4, 5
      linear_combination hIH + (-2) * s4 + (2) * s5
  -- the suffices line. instantiate j := m in G
  exact (hG m hH1)

end Parley.Proofs.Hammack.BinomialOfTwo.BinomialOfTwo
