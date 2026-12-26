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

/-! Written from proofs/hammack/binomial-of-one.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.BinomialOfOne.BinomialOfOne

theorem binomial_of_one (m : ℤ) (hH1 : 0 ≤ m) :
    (LeanBridges.Counting.choose m (1 : ℤ) : ℤ) = m := by
  -- the theorem. induction on j starting at 0
  have hG : ∀ j : ℤ, 0 ≤ j → (LeanBridges.Counting.choose j (1 : ℤ) : ℤ) = j := by
    intro j h_j
    replace h_j : 0 ≤ j := by omega
    induction j, h_j using LeanBridges.Functions.le_induction with
    | base =>
      -- 1. def:C n := 0, k := 1
      exact (Parley.Items.Stdlib.Counting.def_C_3 (n := (0 : ℤ)) (by norm_num) (k := (1 : ℤ))) (by norm_num)
    | succ j hK hIH =>
      -- 2. thm:pascal n := j, k := 1
      have s2 : (LeanBridges.Counting.choose j (1 : ℤ) : ℤ) + (LeanBridges.Counting.choose j (1 - 1 : ℤ) : ℤ) = (LeanBridges.Counting.choose (j + 1) (1 : ℤ) : ℤ) := by exact (Parley.Items.Stdlib.Counting.thm_pascal (n := j) hK (k := (1 : ℤ)))
      -- 3. mun:binomial-zero-index n := j
      have s3 : (LeanBridges.Counting.choose j (0 : ℤ) : ℤ) = 1 := by exact (Parley.Items.Stdlib.Counting.mun_binomial_zero_index (n := j) hK)
      -- 4. substitute 1 − 1 = 0 (arithmetic) into line 2
      have s4 : (LeanBridges.Counting.choose j (1 : ℤ) : ℤ) + (LeanBridges.Counting.choose j (0 : ℤ) : ℤ) = (LeanBridges.Counting.choose (j + 1) (1 : ℤ) : ℤ) := by
        have e_arith : (1 - 1 : ℤ) = 0 := by norm_num
        (have hyp := Eq.subst (motive := (fun t : ℤ => (LeanBridges.Counting.choose j (1 : ℤ) : ℤ) + (LeanBridges.Counting.choose j t : ℤ) = (LeanBridges.Counting.choose (j + 1) (1 : ℤ) : ℤ))) e_arith s2; push_cast at hyp ⊢; exact_mod_cast hyp)
      -- 5. calculation
      calc (LeanBridges.Counting.choose (j + 1) (1 : ℤ) : ℤ) = (LeanBridges.Counting.choose j (1 : ℤ) : ℤ) + (LeanBridges.Counting.choose j (0 : ℤ) : ℤ) := s4.symm
        _ = j + (LeanBridges.Counting.choose j (0 : ℤ) : ℤ) := congrArg (fun t : ℤ => t + (LeanBridges.Counting.choose j (0 : ℤ) : ℤ)) hIH
        _ = j + 1 := congrArg (fun t : ℤ => j + t) s3
  -- the suffices line. instantiate j := m in G
  exact (hG m hH1)

end Parley.Proofs.Hammack.BinomialOfOne.BinomialOfOne
