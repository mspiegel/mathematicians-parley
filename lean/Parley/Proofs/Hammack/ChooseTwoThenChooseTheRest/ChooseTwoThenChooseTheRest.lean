module

public import Counting
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Field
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
public import Mathlib.Tactic.Qify
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/hammack/choose-two-then-choose-the-rest.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.ChooseTwoThenChooseTheRest.ChooseTwoThenChooseTheRest

theorem choose_two_then_choose_the_rest (n : ℤ) (hH1 : 0 < n) (k : ℤ) (hH2 : 0 < k) (hH3 : 2 ≤ k) (hH4 : k ≤ n) :
    (LeanBridges.Counting.choose n (2 : ℤ) : ℤ) * (LeanBridges.Counting.choose (n - 2) (k - 2) : ℤ) = (LeanBridges.Counting.choose n k : ℤ) * (LeanBridges.Counting.choose k (2 : ℤ) : ℤ) := by
  -- 1. transitivity, from H3, H4
  have s1 : 2 ≤ n := by exact le_trans hH3 hH4
  -- 2. inequalities, from 1
  have s2a : (0 : ℤ) ≤ 2 := by linarith
  have s2b : 2 ≤ n := by linarith only [s1]
  -- 3. inequalities, from H3
  have s3a : (0 : ℤ) ≤ 2 := by linarith
  have s3b : 2 ≤ k := by linarith only [hH3]
  -- 4. inequalities, from H2, H4
  have s4a : 0 ≤ k := by linarith only [hH2]
  have s4b : k ≤ n := by linarith only [hH4]
  -- 5. inequalities
  have s5 : 0 ≤ k - 2 := by linarith only [hH3]
  -- 6. inequalities
  have s6 : k - 2 ≤ n - 2 := by linarith only [hH4]
  -- 7. def:range-between k := 2, a := 0, b := n, from 2
  have s7 : (2 : ℤ) ∈ Finset.Icc (0 : ℤ) n := ((Parley.Items.Stdlib.Sums.def_range_between (k := (2 : ℤ)) (a := (0 : ℤ)) (b := n))).mpr ⟨by norm_num, s2b⟩
  -- 8. def:range-between k := 2, a := 0, b := k, from 3
  have s8 : (2 : ℤ) ∈ Finset.Icc (0 : ℤ) k := ((Parley.Items.Stdlib.Sums.def_range_between (k := (2 : ℤ)) (a := (0 : ℤ)) (b := k))).mpr ⟨by norm_num, s3b⟩
  -- 9. def:range-between a := 0, b := n, from 4
  have s9 : k ∈ Finset.Icc (0 : ℤ) n := ((Parley.Items.Stdlib.Sums.def_range_between (k := k) (a := (0 : ℤ)) (b := n))).mpr ⟨s4a, s4b⟩
  -- 10. def:range-between k := k − 2, a := 0, b := n − 2, from 5, 6
  have s10 : k - 2 ∈ Finset.Icc (0 : ℤ) (n - 2) := ((Parley.Items.Stdlib.Sums.def_range_between (k := k - 2) (a := (0 : ℤ)) (b := n - 2))).mpr ⟨s5, s6⟩
  -- 11. mun:range-difference a := 0, k := 2, from 7
  have s11 : 0 ≤ n - 2 := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := n) (k := (2 : ℤ)) s7)
  -- 12. mun:range-difference a := 0, n := k, k := 2, from 8
  have s12 : 0 ≤ k - 2 := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := k) (k := (2 : ℤ)) s8)
  -- 13. mun:range-difference a := 0, from 9
  have s13 : 0 ≤ n - k := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := n) (k := k) s9)
  -- 14. def:C k := 2, from 7
  have r58_1 : 0 ≤ n - 2 := by exact s11
  have s14 : (LeanBridges.Counting.choose n (2 : ℤ) : ℚ) = (LeanBridges.Counting.factorial n : ℚ) / ((LeanBridges.Counting.factorial (n - 2) : ℚ) * (LeanBridges.Counting.factorial (2 : ℤ) : ℚ)) := by exact (Parley.Items.Stdlib.Counting.def_C_2 (n := n) (le_of_lt hH1) (k := (2 : ℤ))) s7
  -- 15. def:C n := n − 2, k := k − 2, from 10, 11
  have r62_1 : 0 ≤ n - 2 - (k - 2) := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := n - 2) (k := k - 2) s10)
  have s15 : (LeanBridges.Counting.choose (n - 2) (k - 2) : ℚ) = (LeanBridges.Counting.factorial (n - 2) : ℚ) / ((LeanBridges.Counting.factorial (n - 2 - (k - 2)) : ℚ) * (LeanBridges.Counting.factorial (k - 2) : ℚ)) := by exact (Parley.Items.Stdlib.Counting.def_C_2 (n := n - 2) s11 (k := k - 2)) s10
  -- 16. def:C, from 9
  have r66_1 : 0 ≤ n - k := by exact s13
  have s16 : (LeanBridges.Counting.choose n k : ℚ) = (LeanBridges.Counting.factorial n : ℚ) / ((LeanBridges.Counting.factorial (n - k) : ℚ) * (LeanBridges.Counting.factorial k : ℚ)) := by exact (Parley.Items.Stdlib.Counting.def_C_2 (n := n) (le_of_lt hH1) (k := k)) s9
  -- 17. def:C n := k, k := 2, from 8
  have r70_1 : k - 2 ∈ Finset.Icc (0 : ℤ) (n - 2) := by exact s10
  have s17 : (LeanBridges.Counting.choose k (2 : ℤ) : ℚ) = (LeanBridges.Counting.factorial k : ℚ) / ((LeanBridges.Counting.factorial (k - 2) : ℚ) * (LeanBridges.Counting.factorial (2 : ℤ) : ℚ)) := by exact (Parley.Items.Stdlib.Counting.def_C_2 (n := k) (le_of_lt hH2) (k := (2 : ℤ))) s8
  -- 18. algebra
  have s18 : n - 2 - (k - 2) = n - k := by ring1
  -- 19. substitute
  have r77_1 : k - 2 ∈ Finset.Icc (0 : ℤ) (n - 2) := by exact s10
  have r77_2 : 0 ≤ n - k := by exact s13
  have s19 : (LeanBridges.Counting.choose (n - 2) (k - 2) : ℚ) = (LeanBridges.Counting.factorial (n - 2) : ℚ) / ((LeanBridges.Counting.factorial (n - k) : ℚ) * (LeanBridges.Counting.factorial (k - 2) : ℚ)) := by
    have c1 : n - 2 - (k - 2) = n - k := congrArg (fun t : ℤ => t) s18
    have row1 : (LeanBridges.Counting.choose (n - 2) (k - 2) : ℚ) = (LeanBridges.Counting.factorial (n - 2) : ℚ) / ((LeanBridges.Counting.factorial (n - k) : ℚ) * (LeanBridges.Counting.factorial (k - 2) : ℚ)) := Eq.subst (motive := (fun t : ℤ => (LeanBridges.Counting.choose (n - 2) (k - 2) : ℚ) = (LeanBridges.Counting.factorial (n - 2) : ℚ) / ((LeanBridges.Counting.factorial t : ℚ) * (LeanBridges.Counting.factorial (k - 2) : ℚ)))) c1 s15
    exact row1
  -- 20. calculation
  have r84_1 : 0 < (LeanBridges.Counting.factorial (n - 2) : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_factorial_nat (n := n - 2) s11)
  have r84_2 : 0 < (LeanBridges.Counting.factorial (n - k) : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_factorial_nat (n := n - k) s13)
  have r84_3 : 0 < (LeanBridges.Counting.factorial (k - 2) : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_factorial_nat (n := k - 2) s12)
  qify
  calc (LeanBridges.Counting.choose n (2 : ℤ) : ℚ) * (LeanBridges.Counting.choose (n - 2) (k - 2) : ℚ) = (LeanBridges.Counting.factorial n : ℚ) / ((LeanBridges.Counting.factorial (n - 2) : ℚ) * (LeanBridges.Counting.factorial (2 : ℤ) : ℚ)) * (LeanBridges.Counting.choose (n - 2) (k - 2) : ℚ) := congrArg (fun t : ℚ => t * (LeanBridges.Counting.choose (n - 2) (k - 2) : ℚ)) s14
    _ = (LeanBridges.Counting.factorial n : ℚ) / ((LeanBridges.Counting.factorial (n - 2) : ℚ) * (LeanBridges.Counting.factorial (2 : ℤ) : ℚ)) * ((LeanBridges.Counting.factorial (n - 2) : ℚ) / ((LeanBridges.Counting.factorial (n - k) : ℚ) * (LeanBridges.Counting.factorial (k - 2) : ℚ))) := congrArg (fun t : ℚ => (LeanBridges.Counting.factorial n : ℚ) / ((LeanBridges.Counting.factorial (n - 2) : ℚ) * (LeanBridges.Counting.factorial (2 : ℤ) : ℚ)) * t) s19
    _ = (LeanBridges.Counting.factorial n : ℚ) / ((LeanBridges.Counting.factorial (n - k) : ℚ) * (LeanBridges.Counting.factorial k : ℚ)) * ((LeanBridges.Counting.factorial k : ℚ) / ((LeanBridges.Counting.factorial (k - 2) : ℚ) * (LeanBridges.Counting.factorial (2 : ℤ) : ℚ))) := by have hz1 : (LeanBridges.Counting.factorial (n - 2) : ℚ) ≠ 0 := (by exact_mod_cast r84_1.ne'); have hz2 : (LeanBridges.Counting.factorial (n - k) : ℚ) ≠ 0 := (by exact_mod_cast r84_2.ne'); have hz3 : (LeanBridges.Counting.factorial (k - 2) : ℚ) ≠ 0 := (by exact_mod_cast r84_3.ne'); have hz4 : (LeanBridges.Counting.factorial k : ℚ) ≠ 0 := (by exact_mod_cast (LeanBridges.Counting.factorial_nat (k) (le_of_lt hH2)).ne'); field
    _ = (LeanBridges.Counting.factorial n : ℚ) / ((LeanBridges.Counting.factorial (n - k) : ℚ) * (LeanBridges.Counting.factorial k : ℚ)) * (LeanBridges.Counting.choose k (2 : ℤ) : ℚ) := congrArg (fun t : ℚ => (LeanBridges.Counting.factorial n : ℚ) / ((LeanBridges.Counting.factorial (n - k) : ℚ) * (LeanBridges.Counting.factorial k : ℚ)) * t) s17.symm
    _ = (LeanBridges.Counting.choose n k : ℚ) * (LeanBridges.Counting.choose k (2 : ℤ) : ℚ) := congrArg (fun t : ℚ => t * (LeanBridges.Counting.choose k (2 : ℤ) : ℚ)) s16.symm

end Parley.Proofs.Hammack.ChooseTwoThenChooseTheRest.ChooseTwoThenChooseTheRest
