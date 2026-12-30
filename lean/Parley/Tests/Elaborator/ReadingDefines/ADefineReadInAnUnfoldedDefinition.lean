module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.Eq
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Parley.Items.Stdlib.Divisibility

/-! Written from tests/elaborator/reading-defines.proof by parley build lean. -/

public section

namespace Parley.Tests.Elaborator.ReadingDefines.ADefineReadInAnUnfoldedDefinition

theorem a_define_read_in_an_unfolded_definition (a : ℤ) (b : ℤ) (hH3 : a + 1 = 2 * b) :
    (2 : ℤ) ∣ a + 1 := by
  set! e : ℝ := (a : ℝ) + 1 with hD1
  -- 1. substitute e = a + 1 (D1) into H3
  have s1 : e = 2 * (b : ℝ) := by
    have hH3_w : (a : ℝ) + 1 = 2 * (b : ℝ) := by have hyp := congrArg (fun x : ℤ => (x : ℝ)) hH3; push_cast at hyp; linear_combination hyp
    exact Eq.subst (motive := (fun t : ℝ => t = 2 * (b : ℝ))) hD1.symm hH3_w
  -- 2. mun:even-form n := a + 1, from D1, 1
  exact ((Parley.Items.Stdlib.Divisibility.mun_even_form (n := a + 1))).mpr ⟨b, by (have hyp := s1; simp only [hD1] at hyp; exact_mod_cast hyp)⟩

end Parley.Tests.Elaborator.ReadingDefines.ADefineReadInAnUnfoldedDefinition
