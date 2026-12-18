module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Parley.Items.Stdlib.Divisibility
public import Parley.Items.Stdlib.Numbers

/-! Written from proofs/hammack/square-divides-itself.proof by parley build lean. -/

public section

namespace Parley.Proofs.Hammack.SquareDividesItself.SquareDividesItself

theorem square_divides_itself (a : ℤ) (hH2 : a ^ 2 ∣ a) :
    a ∈ ({(-1 : ℤ), (0 : ℤ), (1 : ℤ)} : Set ℤ) := by
  -- 1. obtain k: def:divides d := a², n := a, from H2
  obtain ⟨k, s1⟩ := ((Parley.Items.Stdlib.Divisibility.def_divides (d := a ^ 2) (n := a))).mp hH2
  -- 2. axi:trichotomy x := a
  have s2 : (a < 0 ∨ a = 0) ∨ 0 < a := by exact (Parley.Items.Stdlib.Numbers.axi_trichotomy (x := a))
  -- 3. cases, from 2
  rcases s2 with (hC1 | hC2) | hC3
  · skip
    -- 3.1. inequalities
    have s3_1 : a ≠ 0 := ne_of_lt (by linarith only [hC1])
    -- 3.2. algebra, from 1
    have s3_2 : a * k * a = 1 * a := by
      refine (show a * k * a = 1 * a ↔ a * k * a = a by simp only [one_mul]).mpr ?_
      linear_combination (-1) * s1
    -- 3.3. mun:multiply-cancel a := a·k, b := 1, c := a, from 3.1, 3.2
    have s3_3 : a * k = 1 := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_cancel (a := a * k) (b := (1 : ℤ)) (c := a) s3_2 s3_1)
    -- 3.4. inequalities
    have s3_4 : -a > 0 := by linarith only [hC1]
    -- 3.5. mun:pos-int-nat m := −a, from 3.4
    have s3_5 : 0 < -a := by exact (Parley.Items.Stdlib.Numbers.mun_pos_int_nat (m := -a) s3_4)
    -- 3.6. algebra, from 3.3
    have s3_6 : 1 = -a * -k := by linear_combination (-1) * s3_3
    -- 3.7. def:divides d := −a, n := 1, from 3.6
    have s3_7 : -a ∣ (1 : ℤ) := ((Parley.Items.Stdlib.Divisibility.def_divides (d := -a) (n := (1 : ℤ)))).mpr ⟨-k, s3_6⟩
    -- 3.8. mun:divides-one d := −a, from 3.5, 3.7
    have s3_8 : -a = 1 := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_one (d := -a) s3_5 s3_7)
    -- 3.9. inspection
    have s3_9 : (-1 : ℤ) ∈ ({(-1 : ℤ), (0 : ℤ), (1 : ℤ)} : Set ℤ) := by simp
    -- 3.10. substitute
    have c1 : -1 = a := by linear_combination s3_8
    have row1 : a ∈ ({(-1 : ℤ), (0 : ℤ), (1 : ℤ)} : Set ℤ) := Eq.subst (motive := (fun t : ℤ => t ∈ ({(-1 : ℤ), (0 : ℤ), (1 : ℤ)} : Set ℤ))) c1 s3_9
    exact row1
  · skip
    -- 3.11. inspection
    have s3_11 : (0 : ℤ) ∈ ({(-1 : ℤ), (0 : ℤ), (1 : ℤ)} : Set ℤ) := by simp
    -- 3.12. substitute a = 0 (C2) into line 3.11
    exact Eq.subst (motive := (fun t : ℤ => t ∈ ({(-1 : ℤ), (0 : ℤ), (1 : ℤ)} : Set ℤ))) hC2.symm s3_11
  · skip
    -- 3.13. inequalities
    have s3_13 : a ≠ 0 := by linarith only [hC3]
    -- 3.14. algebra, from 1
    have s3_14 : a * k * a = 1 * a := by
      refine (show a * k * a = 1 * a ↔ a * k * a = a by simp only [one_mul]).mpr ?_
      linear_combination (-1) * s1
    -- 3.15. mun:multiply-cancel a := a·k, b := 1, c := a, from 3.13, 3.14
    have s3_15 : a * k = 1 := by exact (Parley.Items.Stdlib.Numbers.mun_multiply_cancel (a := a * k) (b := (1 : ℤ)) (c := a) s3_14 s3_13)
    -- 3.16. mun:pos-int-nat m := a, from C3
    have s3_16 : 0 < a := by exact (Parley.Items.Stdlib.Numbers.mun_pos_int_nat (m := a) hC3)
    -- 3.17. restate 3.15
    have s3_17 : 1 = a * k := by exact s3_15.symm
    -- 3.18. def:divides d := a, n := 1, from 3.17
    have s3_18 : a ∣ (1 : ℤ) := ((Parley.Items.Stdlib.Divisibility.def_divides (d := a) (n := (1 : ℤ)))).mpr ⟨k, s3_17⟩
    -- 3.19. inspection
    have s3_19 : (1 : ℤ) ∈ ({(-1 : ℤ), (0 : ℤ), (1 : ℤ)} : Set ℤ) := by simp
    -- 3.20. substitute
    have c1 : 1 = a := by exact (Parley.Items.Stdlib.Divisibility.mun_divides_one (d := a) s3_16 s3_18).symm
    have row1 : a ∈ ({(-1 : ℤ), (0 : ℤ), (1 : ℤ)} : Set ℤ) := Eq.subst (motive := (fun t : ℤ => t ∈ ({(-1 : ℤ), (0 : ℤ), (1 : ℤ)} : Set ℤ))) c1 s3_19
    exact row1

end Parley.Proofs.Hammack.SquareDividesItself.SquareDividesItself
