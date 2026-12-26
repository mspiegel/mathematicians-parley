module

public import Counting
public import Functions
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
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
public import Parley.Items.Stdlib.Counting
public import Parley.Proofs.Hammack.SquareFromChoose.ChooseOne

/-! Written from proofs/hammack/square-from-choose.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.SquareFromChoose.SquareFromChoose

theorem square_from_choose (n : ℤ) (hH1 : 0 < n) :
    n ^ 2 = 2 * (LeanBridges.Counting.choose n (2 : ℤ) : ℤ) + (LeanBridges.Counting.choose n (1 : ℤ) : ℤ) := by
  -- the theorem. induction on m starting at 1
  have hG : ∀ m : ℤ, 0 < m → m ^ 2 = 2 * (LeanBridges.Counting.choose m (2 : ℤ) : ℤ) + (LeanBridges.Counting.choose m (1 : ℤ) : ℤ) := by
    intro m h_m
    replace h_m : 1 ≤ m := by omega
    induction m, h_m using LeanBridges.Functions.le_induction with
    | base =>
      -- 1. def:C n := 1, k := 2
      have s1 : (LeanBridges.Counting.choose (1 : ℤ) (2 : ℤ) : ℤ) = 0 := by exact (Parley.Items.Stdlib.Counting.def_C_3 (n := (1 : ℤ)) (by norm_num) (k := (2 : ℤ))) (by norm_num)
      -- 2. lem:choose-one n := 1
      have s2 : (LeanBridges.Counting.choose (1 : ℤ) (1 : ℤ) : ℤ) = 1 := by exact (Parley.Proofs.Hammack.SquareFromChoose.ChooseOne.choose_one (n := (1 : ℤ)) (by norm_num))
      -- 3. algebra, from 1, 2
      linear_combination (-2) * s1 + (-1) * s2
    | succ m hK hIH =>
      -- 4. thm:pascal n := m, k := 2
      have s4 : (LeanBridges.Counting.choose m (2 : ℤ) : ℤ) + (LeanBridges.Counting.choose m (2 - 1 : ℤ) : ℤ) = (LeanBridges.Counting.choose (m + 1) (2 : ℤ) : ℤ) := by exact (Parley.Items.Stdlib.Counting.thm_pascal (n := m) (le_of_lt (lt_of_lt_of_le zero_lt_one hK)) (k := (2 : ℤ)))
      -- 5. substitute 2 − 1 = 1 (arithmetic) into line 4
      have s5 : (LeanBridges.Counting.choose m (2 : ℤ) : ℤ) + (LeanBridges.Counting.choose m (1 : ℤ) : ℤ) = (LeanBridges.Counting.choose (m + 1) (2 : ℤ) : ℤ) := by
        have e_arith : (2 - 1 : ℤ) = 1 := by norm_num
        (have hyp := Eq.subst (motive := (fun t : ℤ => (LeanBridges.Counting.choose m (2 : ℤ) : ℤ) + (LeanBridges.Counting.choose m t : ℤ) = (LeanBridges.Counting.choose (m + 1) (2 : ℤ) : ℤ))) e_arith s4; push_cast at hyp ⊢; exact_mod_cast hyp)
      -- 6. lem:choose-one n := m
      have s6 : (LeanBridges.Counting.choose m (1 : ℤ) : ℤ) = m := by exact (Parley.Proofs.Hammack.SquareFromChoose.ChooseOne.choose_one (n := m) (lt_of_lt_of_le zero_lt_one hK))
      -- 7. lem:choose-one n := m + 1
      have s7 : (LeanBridges.Counting.choose (m + 1) (1 : ℤ) : ℤ) = m + 1 := by exact (Parley.Proofs.Hammack.SquareFromChoose.ChooseOne.choose_one (n := m + 1) (add_pos (lt_of_lt_of_le zero_lt_one hK) (by norm_num)))
      -- 8. algebra, from IH, 5, 6, 7
      linear_combination hIH + (2) * s5 + (-1) * s6 + (-1) * s7
  -- the suffices line. instantiate m := n in G
  exact (hG n hH1)

end Parley.Proofs.Hammack.SquareFromChoose.SquareFromChoose
