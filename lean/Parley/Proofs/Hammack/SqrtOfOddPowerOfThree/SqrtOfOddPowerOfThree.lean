module

public import Batteries.Classes.RatCast
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.Core
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers
public import Parley.Proofs.Hammack.Sqrt3Irrational.Sqrt3Irrational
public import Parley.Proofs.Setmm.RationalClosure.IrrationalProduct

/-! Written from proofs/hammack/sqrt-of-odd-power-of-three.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.SqrtOfOddPowerOfThree.SqrtOfOddPowerOfThree

theorem sqrt_of_odd_power_of_three (k : ℤ) (hH1 : 0 < k) (hH2 : True ∧ ¬ (2 : ℤ) ∣ k) :
    (True ∧ ¬ (∃ m : ℚ, (m : ℝ) = Real.sqrt (3 ^ k.toNat : ℝ))) := by
  -- 1. obtain m: mun:odd-form n := k, from H2
  obtain ⟨m, s1⟩ := ((Parley.Items.Stdlib.Divisibility.mun_odd_form (n := k))).mp hH2
  -- 2. inequalities, from H1
  have s2 : 1 ≤ k := by linarith only [hH1]
  -- 3. substitute k = 2m + 1 (line 1) into line 2
  have s3 : 1 ≤ 2 * m + 1 := Eq.subst (motive := (fun t : ℤ => 1 ≤ t)) s1 s2
  -- 4. inequalities
  have s4 : 0 ≤ m := by linarith only [s3]
  -- 5. mun:nat0-as-int n := m, from 4
  have s5 : 0 ≤ m := by
    have hI : 0 ≤ m := by (have h := (((Parley.Items.Stdlib.Numbers.mun_nat0_as_int (n := m))).mpr ⟨⟨_, rfl⟩, s4⟩); simp only [Int.cast_id, exists_eq_right] at h; exact h)
    exact hI
  -- 6. mun:power-nat a := 3, from 5
  have s6 : (0 : ℤ) < 3 ^ m.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_nat (a := (3 : ℤ)) (by norm_num) (m := m) s5)
  -- 7. mun:power-nat a := 3, m := k
  have s7 : (0 : ℤ) < 3 ^ k.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_power_nat (a := (3 : ℤ)) (by norm_num) (m := k) (le_of_lt hH1))
  -- 8. algebra, from 1
  have s8 : k = m + m + 1 := by linear_combination s1
  -- 9. mun:exponent-sum a := 3, n := m, from 5
  have s9 : (3 ^ (m + m).toNat : ℤ) = 3 ^ m.toNat * 3 ^ m.toNat := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_sum (a := (3 : ℤ)) (m := m) s5 (n := m) s5)
  -- 10. calculation
  have r52_1 : 0 ≤ m + m := add_nonneg (le_trans (by norm_num) s4) (le_trans (by norm_num) s4)
  have s10 : (3 ^ k.toNat : ℤ) = 3 ^ m.toNat * 3 ^ m.toNat * 3 := by
    calc (3 ^ k.toNat : ℤ) = 3 ^ (m + m + 1).toNat := by (have h := congrArg (fun t : ℤ => 3 ^ t.toNat) s8; push_cast at h ⊢; exact_mod_cast h)
      _ = 3 ^ (m + m).toNat * 3 := by exact (Parley.Items.Stdlib.Numbers.mun_exponent_step (a := (3 : ℤ)) (m := m + m) r52_1)
      _ = 3 ^ m.toNat * 3 ^ m.toNat * 3 := congrArg (fun t : ℤ => t * 3) s9
  -- 11. def:sqrt x := 3
  have s11a : Real.sqrt (3 : ℝ) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_2 (x := (3 : ℝ)) (by norm_num))
  have s11b : Real.sqrt (3 : ℝ) ^ 2 = 3 := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_3 (x := (3 : ℝ)) (by norm_num))
  -- 12. def:sqrt x := 3ᵏ
  have r62_1 : (0 : ℤ) ≤ 3 ^ k.toNat := by linarith only [s7]
  have s12a : Real.sqrt (3 ^ k.toNat : ℝ) ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_2 (x := (3 ^ k.toNat : ℝ)) (by exact_mod_cast ge_iff_le.mpr r62_1))
  have s12b : Real.sqrt (3 ^ k.toNat : ℝ) ^ 2 = 3 ^ k.toNat := by exact (Parley.Items.Stdlib.Numbers.def_sqrt_3 (x := (3 ^ k.toNat : ℝ)) (by exact_mod_cast ge_iff_le.mpr r62_1))
  -- 13. mun:product-nonneg x := √3, y := 3ᵐ, from 6, 11
  have r66_1 : (0 : ℤ) ≤ 3 ^ m.toNat := by linarith only [s6]
  have s13 : Real.sqrt (3 : ℝ) * 3 ^ m.toNat ≥ 0 := by exact (Parley.Items.Stdlib.Numbers.mun_product_nonneg (x := Real.sqrt (3 : ℝ)) (y := (3 ^ m.toNat : ℝ)) s11a (by exact_mod_cast ge_iff_le.mpr r66_1))
  -- 14. calculation
  have s14 : Real.sqrt (3 ^ k.toNat : ℝ) ^ 2 = (Real.sqrt (3 : ℝ) * 3 ^ m.toNat) ^ 2 := by
    calc Real.sqrt (3 ^ k.toNat : ℝ) ^ 2 = 3 ^ k.toNat := s12b
      _ = 3 ^ m.toNat * 3 ^ m.toNat * 3 := by exact_mod_cast s10
      _ = (Real.sqrt (3 : ℝ) * 3 ^ m.toNat) ^ 2 := by linear_combination (-((3 ^ m.toNat) ^ 2)) * s11b
  -- 15. thm:sqrt3-irrational
  have s15 : True ∧ ¬ (∃ m : ℚ, (m : ℝ) = Real.sqrt (3 : ℝ)) := by exact Parley.Proofs.Hammack.Sqrt3Irrational.Sqrt3Irrational.sqrt3_irrational
  -- 16. thm:irrational-product A := √3, B := 3ᵐ, from 6, 15
  have s16 : True ∧ ¬ (∃ m₀ : ℚ, (m₀ : ℝ) = Real.sqrt (3 : ℝ) * 3 ^ m.toNat) := by exact_mod_cast (Parley.Proofs.Setmm.RationalClosure.IrrationalProduct.irrational_product (A := Real.sqrt (3 : ℝ)) (B := (3 ^ m.toNat : ℚ)) (by exact_mod_cast s6.ne') s15)
  -- 17. substitute
  have c1 : Real.sqrt (3 : ℝ) * 3 ^ m.toNat = Real.sqrt (3 ^ k.toNat : ℝ) := by exact (((Parley.Items.Stdlib.Numbers.mun_square_equal (x := Real.sqrt (3 ^ k.toNat : ℝ)) (y := Real.sqrt (3 : ℝ) * 3 ^ m.toNat) s12a s13)).mp s14).symm
  have row1 : True ∧ ¬ (∃ m : ℚ, (m : ℝ) = Real.sqrt (3 ^ k.toNat : ℝ)) := Eq.subst (motive := (fun t : ℝ => True ∧ ¬ (∃ m : ℚ, (m : ℝ) = t))) c1 s16
  exact row1

end Parley.Proofs.Hammack.SqrtOfOddPowerOfThree.SqrtOfOddPowerOfThree
