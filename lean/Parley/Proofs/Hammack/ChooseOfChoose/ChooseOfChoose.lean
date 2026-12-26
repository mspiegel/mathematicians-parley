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
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Qify
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Ring.Basic
public import Parley.Items.Stdlib.Counting
public import Parley.Items.Stdlib.Numbers
public import Parley.Items.Stdlib.Sums

/-! Written from proofs/hammack/choose-of-choose.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.ChooseOfChoose.ChooseOfChoose

theorem choose_of_choose (a : ℤ) (hH1 : 0 < a) (b : ℤ) (hH2 : 0 < b) (c : ℤ) (hH3 : 0 < c) (hH4 : c ≤ b) (hH5 : b ≤ a) :
    (LeanBridges.Counting.choose a b : ℤ) * (LeanBridges.Counting.choose b c : ℤ) = (LeanBridges.Counting.choose a (b - c) : ℤ) * (LeanBridges.Counting.choose (a - b + c) c : ℤ) := by
  -- 1. inequalities, from H2
  have s1 : 0 ≤ b := by linarith only [hH2]
  -- 2. def:range-between k := b, a := 0, b := a, from H5, 1
  have s2 : b ∈ Finset.Icc (0 : ℤ) a := ((Parley.Items.Stdlib.Sums.def_range_between (k := b) (a := (0 : ℤ)) (b := a))).mpr ⟨s1, hH5⟩
  -- 3. def:C n := a, k := b, from 2
  have r25_1 : 0 ≤ a - b := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := a) (k := b) s2)
  have s3 : (LeanBridges.Counting.choose a b : ℚ) = (LeanBridges.Counting.factorial a : ℚ) / ((LeanBridges.Counting.factorial (a - b) : ℚ) * (LeanBridges.Counting.factorial b : ℚ)) := by exact (Parley.Items.Stdlib.Counting.def_C_2 (n := a) (le_of_lt hH1) (k := b)) s2
  -- 4. inequalities, from H3
  have s4 : 0 ≤ c := by linarith only [hH3]
  -- 5. def:range-between k := c, a := 0, from H4, 4
  have s5 : c ∈ Finset.Icc (0 : ℤ) b := ((Parley.Items.Stdlib.Sums.def_range_between (k := c) (a := (0 : ℤ)) (b := b))).mpr ⟨s4, hH4⟩
  -- 6. def:C n := b, k := c, from 5
  have r35_1 : 0 ≤ b - c := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := b) (k := c) s5)
  have s6 : (LeanBridges.Counting.choose b c : ℚ) = (LeanBridges.Counting.factorial b : ℚ) / ((LeanBridges.Counting.factorial (b - c) : ℚ) * (LeanBridges.Counting.factorial c : ℚ)) := by exact (Parley.Items.Stdlib.Counting.def_C_2 (n := b) (le_of_lt hH2) (k := c)) s5
  -- 7. inequalities
  have s7 : 0 ≤ b - c := by linarith only [hH4]
  -- 8. inequalities
  have s8 : -c ≤ 0 := by linarith only [s4]
  -- 9. inequalities, from H5, 8
  have s9 : b - c ≤ a := by linarith only [hH5, s8]
  -- 10. def:range-between k := b − c, a := 0, b := a, from 7, 9
  have s10 : b - c ∈ Finset.Icc (0 : ℤ) a := ((Parley.Items.Stdlib.Sums.def_range_between (k := b - c) (a := (0 : ℤ)) (b := a))).mpr ⟨s7, s9⟩
  -- 11. def:C n := a, k := b − c, from 10
  have r56_1 : 0 ≤ a - (b - c) := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := a) (k := b - c) s10)
  have s11 : (LeanBridges.Counting.choose a (b - c) : ℚ) = (LeanBridges.Counting.factorial a : ℚ) / ((LeanBridges.Counting.factorial (a - (b - c)) : ℚ) * (LeanBridges.Counting.factorial (b - c) : ℚ)) := by exact (Parley.Items.Stdlib.Counting.def_C_2 (n := a) (le_of_lt hH1) (k := b - c)) s10
  -- 12. inequalities
  have s12 : 0 ≤ a - b := by linarith only [hH5]
  -- 13. inequalities, from 4, 12
  have s13 : 0 ≤ a - b + c := by linarith only [s4, s12]
  -- 14. inequalities
  have s14 : c ≤ a - b + c := by linarith only [s12]
  -- 15. def:range-between k := c, a := 0, b := a − b + c, from 4, 14
  have s15 : c ∈ Finset.Icc (0 : ℤ) (a - b + c) := ((Parley.Items.Stdlib.Sums.def_range_between (k := c) (a := (0 : ℤ)) (b := a - b + c))).mpr ⟨s4, s14⟩
  -- 16. mun:nat0-as-int
  have r76_1 : 0 ≤ a - b + c := by exact s13
  have s16 : 0 ≤ a - b + c := by
    have hI : 0 ≤ a - b + c := by (have hyp := (((Parley.Items.Stdlib.Numbers.mun_nat0_as_int (n := a - b + c))).mpr ⟨⟨_, rfl⟩, r76_1⟩); simp only [Int.cast_id, exists_eq_right] at hyp; exact hyp)
    exact hI
  -- 17. substitute
  have r80_1 : 0 ≤ b - c := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := b) (k := c) s5)
  have r80_2 : 0 ≤ a - b + c := by exact s16
  have s17 : (LeanBridges.Counting.choose a (b - c) : ℚ) = (LeanBridges.Counting.factorial a : ℚ) / ((LeanBridges.Counting.factorial (a - b + c) : ℚ) * (LeanBridges.Counting.factorial (b - c) : ℚ)) := by
    have c1 : a - (b - c) = a - b + c := by ring1
    have row1 : (LeanBridges.Counting.choose a (b - c) : ℚ) = (LeanBridges.Counting.factorial a : ℚ) / ((LeanBridges.Counting.factorial (a - b + c) : ℚ) * (LeanBridges.Counting.factorial (b - c) : ℚ)) := Eq.subst (motive := (fun t : ℤ => (LeanBridges.Counting.choose a (b - c) : ℚ) = (LeanBridges.Counting.factorial a : ℚ) / ((LeanBridges.Counting.factorial t : ℚ) * (LeanBridges.Counting.factorial (b - c) : ℚ)))) c1 s11
    exact row1
  -- 18. def:C n := a − b + c, k := c, from 15
  have r87_1 : 0 ≤ a - b + c := by exact s16
  have r87_2 : 0 ≤ a - b + c - c := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := a - b + c) (k := c) s15)
  have s18 : (LeanBridges.Counting.choose (a - b + c) c : ℚ) = (LeanBridges.Counting.factorial (a - b + c) : ℚ) / ((LeanBridges.Counting.factorial (a - b + c - c) : ℚ) * (LeanBridges.Counting.factorial c : ℚ)) := by exact (Parley.Items.Stdlib.Counting.def_C_2 (n := a - b + c) r87_1 (k := c)) s15
  -- 19. substitute
  have r92_1 : 0 ≤ a - b := by exact (Parley.Items.Stdlib.Sums.mun_range_difference (a := (0 : ℤ)) (n := a) (k := b) s2)
  have s19 : (LeanBridges.Counting.choose (a - b + c) c : ℚ) = (LeanBridges.Counting.factorial (a - b + c) : ℚ) / ((LeanBridges.Counting.factorial (a - b) : ℚ) * (LeanBridges.Counting.factorial c : ℚ)) := by
    have c1 : a - b + c - c = a - b := by ring1
    have row1 : (LeanBridges.Counting.choose (a - b + c) c : ℚ) = (LeanBridges.Counting.factorial (a - b + c) : ℚ) / ((LeanBridges.Counting.factorial (a - b) : ℚ) * (LeanBridges.Counting.factorial c : ℚ)) := Eq.subst (motive := (fun t : ℤ => (LeanBridges.Counting.choose (a - b + c) c : ℚ) = (LeanBridges.Counting.factorial (a - b + c) : ℚ) / ((LeanBridges.Counting.factorial t : ℚ) * (LeanBridges.Counting.factorial c : ℚ)))) c1 s18
    exact row1
  -- 20. mun:nat0-as-int
  have r98_1 : 0 ≤ a - b := by exact s12
  have s20 : 0 ≤ a - b := by
    have hI : 0 ≤ a - b := by (have hyp := (((Parley.Items.Stdlib.Numbers.mun_nat0_as_int (n := a - b))).mpr ⟨⟨_, rfl⟩, r98_1⟩); simp only [Int.cast_id, exists_eq_right] at hyp; exact hyp)
    exact hI
  -- 21. mun:nat0-as-int
  have r102_1 : 0 ≤ b - c := by exact s7
  have s21 : 0 ≤ b - c := by
    have hI : 0 ≤ b - c := by (have hyp := (((Parley.Items.Stdlib.Numbers.mun_nat0_as_int (n := b - c))).mpr ⟨⟨_, rfl⟩, r102_1⟩); simp only [Int.cast_id, exists_eq_right] at hyp; exact hyp)
    exact hI
  -- 22. mun:factorial-nat n := a − b, from 20
  have s22 : 0 < (LeanBridges.Counting.factorial (a - b) : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_factorial_nat (n := a - b) s20)
  -- 23. mun:factorial-nat n := b − c, from 21
  have s23 : 0 < (LeanBridges.Counting.factorial (b - c) : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_factorial_nat (n := b - c) s21)
  -- 24. mun:factorial-nat n := a − b + c, from 16
  have s24 : 0 < (LeanBridges.Counting.factorial (a - b + c) : ℤ) := by exact (Parley.Items.Stdlib.Counting.mun_factorial_nat (n := a - b + c) s16)
  -- 25. calculation
  have r115_1 : 0 < (LeanBridges.Counting.factorial (a - b) : ℤ) := by exact s22
  have r115_2 : 0 < (LeanBridges.Counting.factorial (b - c) : ℤ) := by exact s23
  have r115_3 : 0 < (LeanBridges.Counting.factorial (a - b + c) : ℤ) := by exact s24
  qify
  calc (LeanBridges.Counting.choose a b : ℚ) * (LeanBridges.Counting.choose b c : ℚ) = (LeanBridges.Counting.factorial a : ℚ) / ((LeanBridges.Counting.factorial (a - b) : ℚ) * (LeanBridges.Counting.factorial b : ℚ)) * (LeanBridges.Counting.choose b c : ℚ) := congrArg (fun t : ℚ => t * (LeanBridges.Counting.choose b c : ℚ)) s3
    _ = (LeanBridges.Counting.factorial a : ℚ) / ((LeanBridges.Counting.factorial (a - b) : ℚ) * (LeanBridges.Counting.factorial b : ℚ)) * ((LeanBridges.Counting.factorial b : ℚ) / ((LeanBridges.Counting.factorial (b - c) : ℚ) * (LeanBridges.Counting.factorial c : ℚ))) := congrArg (fun t : ℚ => (LeanBridges.Counting.factorial a : ℚ) / ((LeanBridges.Counting.factorial (a - b) : ℚ) * (LeanBridges.Counting.factorial b : ℚ)) * t) s6
    _ = (LeanBridges.Counting.factorial a : ℚ) / ((LeanBridges.Counting.factorial (a - b + c) : ℚ) * (LeanBridges.Counting.factorial (b - c) : ℚ)) * ((LeanBridges.Counting.factorial (a - b + c) : ℚ) / ((LeanBridges.Counting.factorial (a - b) : ℚ) * (LeanBridges.Counting.factorial c : ℚ))) := by have hz1 : (LeanBridges.Counting.factorial (a - b) : ℚ) ≠ 0 := (by exact_mod_cast r115_1.ne'); have hz2 : (LeanBridges.Counting.factorial b : ℚ) ≠ 0 := (by exact_mod_cast (LeanBridges.Counting.factorial_nat (b) (le_of_lt hH2)).ne'); have hz3 : (LeanBridges.Counting.factorial (b - c) : ℚ) ≠ 0 := (by exact_mod_cast r115_2.ne'); have hz4 : (LeanBridges.Counting.factorial c : ℚ) ≠ 0 := (by exact_mod_cast (LeanBridges.Counting.factorial_nat (c) (le_of_lt hH3)).ne'); have hz5 : (LeanBridges.Counting.factorial (a - b + c) : ℚ) ≠ 0 := (by exact_mod_cast r115_3.ne'); field
    _ = (LeanBridges.Counting.factorial a : ℚ) / ((LeanBridges.Counting.factorial (a - b + c) : ℚ) * (LeanBridges.Counting.factorial (b - c) : ℚ)) * (LeanBridges.Counting.choose (a - b + c) c : ℚ) := congrArg (fun t : ℚ => (LeanBridges.Counting.factorial a : ℚ) / ((LeanBridges.Counting.factorial (a - b + c) : ℚ) * (LeanBridges.Counting.factorial (b - c) : ℚ)) * t) s19.symm
    _ = (LeanBridges.Counting.choose a (b - c) : ℚ) * (LeanBridges.Counting.choose (a - b + c) c : ℚ) := congrArg (fun t : ℚ => t * (LeanBridges.Counting.choose (a - b + c) c : ℚ)) s17.symm

end Parley.Proofs.Hammack.ChooseOfChoose.ChooseOfChoose
